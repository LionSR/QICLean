/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Compile.PortCode
public import QICLean.Circuit.Compile.UnblockPortGate
public import QICLean.Circuit.Compile.UnblockPortRouting
public import QICLean.Circuit.Model.QCcc
import QICLean.Circuit.Compile.QCccPort
import QICLean.Circuit.Core.Coarsen

/-!
# Direct physical-port unblocking of blocked layers and bounded protocols

Direct compilation of full `q`-blocked layers and multi-layer `B`-bounded depth-`T` protocols on
`Geometry.ring M` onto `Geometry.portRing (M * q) (2 * q + 1)` with fixed port dimension `d`:

* full one-block layer (`exists_unblock_portRing_oneBlock_layer`): depth `≤ q * (q - 1)` and port
  gate count `≤ M * q * (q - 1)`;
* full two-block layer (`Layer.exists_unblock_portRing`): depth `≤ q * (q - 1) + 2 * q * L.depth`
  and port gate count `≤ M * q * (q - 1) + 2 * q * L.cells.card`;
* `B`-bounded depth-`T` protocol (`IsBoundedProtocol.unblock_portRing_direct`,
  `IsBoundedProtocol.unblock_portRing_direct_isQCccBlock`): unitary dilation and single `QCcc`
  block of depth `≤ max (q * (q - 1)) ((q ^ 2 + q) * T)` (`< 2 * q ^ 2 * T` for `q ≥ 2, T ≥ 1`).

Source: Piroli, Styliaris and Cirac, arXiv:2103.13367v3, Supplemental Material, `main.tex`,
lines 287–289 and proof of Proposition 2, p. 8.
-/

@[expose] public section

open Matrix ManyBody
open scoped Kronecker

namespace QuantumCircuit

open UnblockPort

/-! ### Full one-block and two-block layers -/

section FullLayer
variable {M q d : ℕ} [NeZero d]

/-- The site hosting a block of a layer `L` on the ring of blocks: a cell `{b, b + 1}` is hosted
by the leftmost site of `b + 1`, a free block `j` by its anchor site. -/
private def blockHost (hq : 1 ≤ q) (dir : Fin M → Bool)
    (L : Layer (Geometry.ring M) KrausGate (BlkQ M q d) (BlkQ M q d)) : L.Block → Fin (M * q)
  | .inl b => leftSite M q hq (finRotate M b.val)
  | .inr j => anchor M q hq dir j.val

omit [NeZero d] in
/-- Distinct blocks have distinct host sites. -/
private theorem blockHost_injective (hq : 1 ≤ q) (dir : Fin M → Bool)
    (L : Layer (Geometry.ring M) KrausGate (BlkQ M q d) (BlkQ M q d)) :
    Function.Injective (blockHost hq dir L) := fun β₁ β₂ h ↦ by
  have hd := congrArg Fin.divNat h
  match β₁, β₂ with
  | .inl b₁, .inl b₂ =>
    simp only [blockHost, divNat_blockSite] at hd
    exact congrArg Sum.inl (Subtype.ext ((finRotate M).injective hd))
  | .inl b₁, .inr j₂ =>
    simp only [blockHost, divNat_blockSite, divNat_anchor] at hd
    exact (j₂.property (Finset.mem_biUnion.mpr ⟨b₁.val, b₁.property,
      hd ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)).elim
  | .inr j₁, .inl b₂ =>
    simp only [blockHost, divNat_blockSite, divNat_anchor] at hd
    exact (j₁.property (Finset.mem_biUnion.mpr ⟨b₂.val, b₂.property,
      hd.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)).elim
  | .inr j₁, .inr j₂ =>
    simp only [blockHost, divNat_anchor] at hd; exact congrArg Sum.inr (Subtype.ext hd)

/-- A permutation of the wires, realised in depth `q (q - 1) / 2 + q · depth L`, carries the port
wires of every block of `L` to the wires of the host site of the block. -/
private theorem exists_permCirc_blockHost (hq : 1 ≤ q)
    (L : Layer (Geometry.ring M) KrausGate (BlkQ M q d) (BlkQ M q d)) (dir : Fin M → Bool)
    (hM_of : L.cells.Nonempty → 2 ≤ M)
    (hC_dir : ∀ b ∈ L.cells, dir b = true ∧ dir (finRotate M b) = false) :
    ∃ τ : Equiv.Perm (Fin (M * q) × Fin (2 * q + 1)),
      Nonempty (PermCirc (M * q) q d (q * (q - 1) / 2 + q * L.depth)
        (M * (q * (q - 1) / 2) + q * L.cells.card) τ) ∧
      ∀ (β : L.Block) (s : Fin (M * q)),
        (τ (s, 0)).1 = blockHost hq dir L β ↔ Fin.divNat s ∈ L.region β := by
  classical
  have hLdep : L.depth = if L.cells.Nonempty then 1 else 0 := by
    rw [Layer.depth, Finset.filter_true_of_mem fun b _ ↦ Geometry.ring_cost_pos b]
  let gR := gatherRec hq d Finset.univ dir
  let rBnd : Σ' π : Equiv.Perm (Fin (M * q) × Fin (2 * q + 1)),
      PermCirc (M * q) q d (q * L.depth) (q * L.cells.card) π ×'
      (∀ (s : Fin (M * q)) (r : Fin q), π (s, dataWire r) =
        if s ∈ L.cells.image (rightSite M q hq) then
          (leftSite M q hq (finRotate M (Fin.divNat s)), scratchWire r) else (s, dataWire r)) :=
    if hne : L.cells.Nonempty then
      let bR := boundaryPrefixRec (hM_of hne) hq d L.cells L.pairwiseDisjoint q le_rfl
      ⟨bR.1, bR.2.1.weaken (by rw [hLdep]) le_rfl rfl, fun s r ↦ by simpa [r.isLt] using bR.2.2 s r⟩
    else ⟨1, (PermCirc.nil _ _ _).weaken (Nat.zero_le _) (Nat.zero_le _) rfl, fun s r ↦ by
      simp [Finset.not_nonempty_iff_eq_empty.mp hne]⟩
  set τ := rBnd.1 * (gR.1 * sitePermOf (recodeSigma (M := M) hq))
  have hτ_site (s : Fin (M * q)) :
      (τ (s, 0)).1 = blockHost hq dir L (L.blockOf (Fin.divNat s)) := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    conv_lhs => rw [← blockSite_divNat_mod hq s, recodePerm_port, gR.2.2,
      ite_eq_left (Finset.mem_univ _), rBnd.2.2]
    set j := Fin.divNat s
    cases hbo : L.blockOf j with
    | inl b =>
      have hm := L.mem_region_blockOf j; rw [hbo] at hm
      rcases Finset.mem_insert.mp hm with h1 | h1
      · rw [h1, anchor_eq_ite, (hC_dir b.val b.property).1, ite_eq_left rfl,
          ite_eq_left (Finset.mem_image_of_mem _ b.property), divNat_blockSite]
        rfl
      · have hj := Finset.mem_singleton.mp h1
        have hnot : anchor M q hq dir j ∉ L.cells.image (rightSite M q hq) := fun hm ↦ by
          obtain ⟨b', hb', hEq⟩ := Finset.mem_image.mp hm
          exact ring_finRotate_notMem (hM_of ⟨b.val, b.prop⟩) L.pairwiseDisjoint b.val b.prop
            ((by simpa [divNat_blockSite, divNat_anchor, hj] using congrArg Fin.divNat hEq :
              b' = finRotate M b.val) ▸ hb')
        rw [ite_eq_right hnot, hj, anchor_eq_ite, (hC_dir b.val b.property).2]; rfl
    | inr k =>
      have hm := L.mem_region_blockOf j; rw [hbo] at hm
      have hjk : j = k.val := Finset.mem_singleton.mp hm
      have hnot : anchor M q hq dir j ∉ L.cells.image (rightSite M q hq) := fun hm ↦ by
        obtain ⟨b', hb', hEq⟩ := Finset.mem_image.mp hm
        exact k.property (Finset.mem_biUnion.mpr ⟨b', hb',
          (by simpa [divNat_blockSite, divNat_anchor, hjk] using congrArg Fin.divNat hEq :
            b' = k.val) ▸ Finset.mem_insert_self _ _⟩)
      rw [ite_eq_right hnot, hjk]
      rfl
  refine ⟨τ, ⟨(((PermCirc.site d (recodeSigma (M := M) hq)).comp gR.2.1).comp rBnd.2.1).weaken
    (by omega) (by simp only [Finset.card_univ, Fintype.card_fin, zero_add]; omega) rfl⟩,
    fun β s ↦ ?_⟩
  rw [hτ_site, (blockHost_injective hq dir L).eq_iff]
  exact ⟨fun h ↦ h ▸ L.mem_region_blockOf _, fun h ↦ L.blockOf_eq_of_mem h⟩

/-- The entry of the channel of the block `β` of a layer, restricted from the configurations
`x, x'` of its inputs and `y, y'` of its outputs. -/
private noncomputable def blockEntry {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}
    {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] (L : Layer Γ KrausGate X X)
    (x x' y y' : Config X) (β : L.Block) : ℂ :=
  (⟨L.BlockIndex β, L.blockKraus KrausGate.ev β⟩ :
    KrausFamily (RegionConfig X (L.region β)) (RegionConfig X (L.region β))).map
      (Matrix.single (fun v ↦ x v) (fun v ↦ x' v) 1) (fun v ↦ y v) (fun v ↦ y' v)

/-- An entry of the channel of a layer is the product of the entries of its blocks. -/
private theorem map_matrixUnit_eq_prod_blockEntry {S : Type} [Fintype S] [DecidableEq S]
    {Γ : Geometry S} {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (L : Layer Γ KrausGate X X) (x x' y y' : Config X) :
    (L.krausFamily KrausGate.ev).map (Matrix.single x x' 1) y y' =
      ∏ β, blockEntry L x x' y y' β := by
  rw [Layer.map_matrixUnit_apply, Fintype.prod_sum_type]
  refine congrArg₂ _ rfl (Fintype.prod_congr _ _ fun s ↦ ?_)
  simp only [blockEntry, KrausFamily.map_matrixUnit_apply, Layer.blockKraus]
  exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl

section HostedLayer
variable {L : Layer (Geometry.ring M) KrausGate (BlkQ M q d) (BlkQ M q d)}
  {host : L.Block → Fin (M * q)} {τ : Equiv.Perm (Fin (M * q) × Fin (2 * q + 1))}
  (hτ : ∀ (β : L.Block) (s : Fin (M * q)), (τ (s, 0)).1 = host β ↔ Fin.divNat s ∈ L.region β)

open Classical in
/-- The gate at the site `p` acting as the channel of the block hosted by `p` on the wires that
`τ` brings from the ports of the block, and as the identity on the other wires; the identity if
`p` hosts no block. -/
private noncomputable def hostedGate (p : Fin (M * q)) :
    KrausGate ((Geometry.portRing (M * q) (2 * q + 1)).cell (inlCell p))
      (QWire M q d) (QWire M q d) :=
  if h : ∃ β : L.Block, host β = p then
    liftSpectatorGate (⟨L.BlockIndex h.choose, L.blockKraus KrausGate.ev h.choose⟩ :
      KrausFamily (RegionConfig (BlkQ M q d) (L.region h.choose))
        (RegionConfig (BlkQ M q d) (L.region h.choose)))
      (siteCellSplit τ p (L.region h.choose) fun s ↦ by rw [← hτ h.choose s, h.choose_spec])
  else KrausFamily.single 1

/-- The layer of the gates of the hosted blocks, one on the wires of every site. -/
private noncomputable def hostedLayer : Layer (Geometry.portRing (M * q) (2 * q + 1)) KrausGate
    (QWire M q d) (QWire M q d) :=
  Layer.ofCells ((Finset.univ : Finset (Fin (M * q))).map inlCell)
    (pairwiseDisjoint_inl Finset.univ)
    fun b ↦ (show b.val = inlCell (Sum.elim id id b.val) by
      obtain ⟨p, -, hp⟩ := Finset.mem_map.mp b.prop; rw [← hp]; rfl) ▸
        hostedGate hτ (Sum.elim id id b.val)

omit [NeZero d] in
/-- The layer of the hosted blocks of a trace-preserving layer is trace-preserving. -/
private theorem isTP_hostedLayer (hL : L.Forall KrausGate.ev KrausFamily.IsTP) :
    (hostedLayer hτ).Forall KrausGate.ev KrausFamily.IsTP :=
  Layer.forall_ofCells _ (KrausFamily.isUnitary_single (one_mem _)).isTP _ _ _ fun ⟨b, hb⟩ ↦ by
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp hb; change (hostedGate hτ p).IsTP
    dsimp only [hostedGate]
    split_ifs with h
    · exact isTP_liftSpectatorGate (isTP_blockFamily hL h.choose) _
    · exact (KrausFamily.isUnitary_single (one_mem _)).isTP

omit [NeZero d] in
/-- The layer of the hosted blocks of a unitary layer is unitary. -/
private theorem isUnitary_hostedLayer (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary) :
    (hostedLayer hτ).Forall KrausGate.ev KrausFamily.IsUnitary :=
  Layer.forall_ofCells _ (KrausFamily.isUnitary_single (one_mem _)) _ _ _ fun ⟨b, hb⟩ ↦ by
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp hb; change (hostedGate hτ p).IsUnitary
    dsimp only [hostedGate]
    split_ifs with h
    · exact isUnitary_liftSpectatorGate (isUnitary_blockFamily hL h.choose) _
    · exact KrausFamily.isUnitary_single (one_mem _)

omit [NeZero d] in
/-- The cells of the layer of the hosted blocks cover every wire. -/
private theorem isEmpty_free_hostedLayer : IsEmpty (hostedLayer hτ).Free :=
  ⟨fun s ↦ s.property (Finset.mem_biUnion.mpr
    ⟨inlCell s.val.1, Finset.mem_map_of_mem _ (Finset.mem_univ _), mem_cell_inlCell.mpr rfl⟩)⟩

omit [NeZero d] in
/-- The layer of the hosted blocks is unitary off every set `D` of wires containing a wire of
every site: no gate acts outside `D`. -/
private theorem isUnitaryOff_hostedLayer {D : Finset (Fin (M * q) × Fin (2 * q + 1))}
    (hD : ∀ i, ∃ w, (i, w) ∈ D) : (hostedLayer hτ).IsUnitaryOff D :=
  ⟨fun ⟨b, hb⟩ _ hdis ↦ by
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp hb; obtain ⟨w, hw⟩ := hD p
    exact (Finset.disjoint_left.mp hdis (mem_cell_inlCell.mpr rfl : (p, w) ∈ _) hw).elim,
    fun s _ ↦ ((isEmpty_free_hostedLayer hτ).false s).elim⟩

omit [NeZero d] in
/-- The layer of the hosted blocks has depth `0`: its gates act within single sites. -/
private theorem depth_hostedLayer : (hostedLayer hτ).depth = 0 := by
  simp [Layer.depth, hostedLayer, Layer.ofCells, Finset.filter_map, cost_inlCell]

omit [NeZero d] in
/-- The layer of the hosted blocks has no gate between two sites. -/
private theorem gateCount_hostedLayer : (hostedLayer hτ).gateCount = 0 := by
  simp [Layer.gateCount_eq_sum, hostedLayer, Layer.ofCells, cost_inlCell]

open Classical in
/-- An entry of the gate at the site `p`, on inputs with every wire other than the ports in the
state `0`: it vanishes unless the wires at `p` other than ports are in the state `0`, and is then
the entry of the hosted block. -/
private theorem map_hostedGate_apply (p : Fin (M * q)) (x x' : Config (QSite M q d))
    (y y' : Config (QWire M q d)) :
    (hostedGate hτ p).map
        (Matrix.single (fun v ↦ (portZeroEmbedding (M * q) (2 * q + 1) d x ∘ τ.symm) v)
          (fun v ↦ (portZeroEmbedding (M * q) (2 * q + 1) d x' ∘ τ.symm) v) 1)
        (fun v ↦ (y ∘ τ.symm) v) (fun v ↦ (y' ∘ τ.symm) v) =
      (if ∀ w, w.1 = p → (τ.symm w).2 ≠ 0 → y (τ.symm w) = 0 ∧ y' (τ.symm w) = 0 then 1 else 0) *
      if h : ∃ β : L.Block, host β = p then
        blockEntry L ((blockConfigEquiv Fin.divNat (QSite M q d)).symm x)
          ((blockConfigEquiv Fin.divNat (QSite M q d)).symm x')
          ((blockConfigEquiv Fin.divNat (QSite M q d)).symm fun s ↦ y (s, 0))
          ((blockConfigEquiv Fin.divNat (QSite M q d)).symm fun s ↦ y' (s, 0)) h.choose
      else 1 := by
  dsimp only [hostedGate]
  by_cases h : ∃ β : L.Block, host β = p
  · rw [dite_eq_left h, dite_eq_left h]
    exact map_siteCell_lift τ p (L.region h.choose)
      (fun s ↦ by rw [← hτ h.choose s, h.choose_spec]) _ x x' y y'
  · rw [dite_eq_right h, dite_eq_right h]
    simp only [KrausFamily.map_single, Matrix.one_mul, conjTranspose_one,
      Matrix.single_apply, funext_iff, Subtype.forall, mul_one]
    have hno0 (w : Fin (M * q) × Fin (2 * q + 1)) (hw : w.1 = p) : (τ.symm w).2 ≠ 0 := fun h0 ↦
      h ⟨L.blockOf (Fin.divNat (τ.symm w).1), by
        rw [← (hτ _ _).mpr (L.mem_region_blockOf _),
          ← show τ.symm w = ((τ.symm w).1, 0) from Prod.ext rfl h0, Equiv.apply_symm_apply, hw]⟩
    have hz (u : Config (QSite M q d)) (w : Fin (M * q) × Fin (2 * q + 1)) (hw : w.1 = p) :
        (portZeroEmbedding (M * q) (2 * q + 1) d u ∘ τ.symm) w = 0 := by
      simp [portZeroEmbedding_apply, hno0 w hw]
    exact if_congr ⟨fun ⟨h1, h2⟩ w hw _ ↦
        ⟨(h1 w (mem_cell_inlCell.mpr hw)).symm.trans (hz x w hw),
          (h2 w (mem_cell_inlCell.mpr hw)).symm.trans (hz x' w hw)⟩,
      fun h' ↦ ⟨fun w hw ↦ by
          have hp : w.1 = p := mem_cell_inlCell.mp hw
          exact (hz x w hp).trans (h' w hp (hno0 w hp)).1.symm,
        fun w hw ↦ by
          have hp : w.1 = p := mem_cell_inlCell.mp hw
          exact (hz x' w hp).trans (h' w hp (hno0 w hp)).2.symm⟩⟩ rfl rfl

/-- On inputs with every wire other than the ports in the state `0`, the layer of the hosted
blocks acts between two permutations of the wires as the layer `L` on the ports, and leaves the
other wires in the state `0`. -/
private theorem map_hostedLayer_apply (hhost : Function.Injective host)
    (x x' : Config (QSite M q d)) (y y' : Config (QWire M q d)) :
    ((hostedLayer hτ).krausFamily KrausGate.ev).map
        (Matrix.single (portZeroEmbedding (M * q) (2 * q + 1) d x ∘ τ.symm)
          (portZeroEmbedding (M * q) (2 * q + 1) d x' ∘ τ.symm) 1)
        (y ∘ τ.symm) (y' ∘ τ.symm) =
      if ∀ v : Fin (M * q) × Fin (2 * q + 1), v.2 ≠ 0 → y v = 0 ∧ y' v = 0 then
        (L.krausFamily KrausGate.ev).map
          (Matrix.single ((blockConfigEquiv Fin.divNat (QSite M q d)).symm x)
            ((blockConfigEquiv Fin.divNat (QSite M q d)).symm x') 1)
          ((blockConfigEquiv Fin.divNat (QSite M q d)).symm fun s ↦ y (s, 0))
          ((blockConfigEquiv Fin.divNat (QSite M q d)).symm fun s ↦ y' (s, 0))
      else 0 := by
  classical
  let eCell : Fin (M * q) ≃ (hostedLayer hτ).cells :=
    ⟨fun p ↦ ⟨inlCell p, Finset.mem_map_of_mem _ (Finset.mem_univ p)⟩, fun b ↦ Sum.elim id id b.val,
     fun _ ↦ rfl, fun ⟨b, hb⟩ ↦ by obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp hb; rfl⟩
  rw [Layer.map_matrixUnit_apply,
    Fintype.prod_eq_one _ fun s ↦ ((isEmpty_free_hostedLayer hτ).false s).elim, mul_one,
    ← eCell.prod_comp]
  refine (Fintype.prod_congr _ _ fun p ↦ map_hostedGate_apply hτ p x x' y y').trans ?_
  by_cases hall : ∀ v : Fin (M * q) × Fin (2 * q + 1), v.2 ≠ 0 → y v = 0 ∧ y' v = 0
  · rw [ite_eq_left hall, map_matrixUnit_eq_prod_blockEntry]
    refine (Fintype.prod_of_injective host hhost _ _ (fun p hp ↦ ?_) fun β ↦ ?_).symm
    · rw [ite_eq_left fun _ _ ↦ hall _, one_mul]
      exact dite_eq_right hp
    · rw [ite_eq_left fun _ _ ↦ hall _, one_mul, dite_eq_left ⟨β, rfl⟩]
      exact congrArg _ (hhost (⟨β, rfl⟩ : ∃ β', host β' = host β).choose_spec).symm
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨v, hv0, hvne⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ (τ v).1) (mul_eq_zero_of_left (ite_eq_right ?_) _)
    intro h
    have hres := h (τ v) rfl
    rw [Equiv.symm_apply_apply] at hres
    exact hvne (hres hv0).1 (hres hv0).2

end HostedLayer

private theorem exists_unblock_full_layer_aux (hq : 1 ≤ q)
    (L : Layer (Geometry.ring M) KrausGate (BlkQ M q d) (BlkQ M q d))
    (hL : L.Forall KrausGate.ev KrausFamily.IsTP) (dir : Fin M → Bool)
    (hM_of : L.cells.Nonempty → 2 ≤ M)
    (hC_dir : ∀ b ∈ L.cells, dir b = true ∧ dir (finRotate M b) = false)
    (D : Finset (Fin (M * q) × Fin (2 * q + 1))) (hD : ∀ i, ∃ w, (i, w) ∈ D) :
    ∃ c : Circuit (Geometry.portRing (M * q) (2 * q + 1)) KrausGate (QWire M q d) (QWire M q d),
      c.IsUnbranched ∧ c.Forall KrausGate.ev KrausFamily.IsTP ∧
      (L.Forall KrausGate.ev KrausFamily.IsUnitary → c.Forall KrausGate.ev KrausFamily.IsUnitary) ∧
      c.IsUnitaryOff D ∧ c.IsDimBounded Finset.univ d ∧
      c.depth ≤ q * (q - 1) + 2 * q * L.depth ∧
      c.gateCount ≤ M * q * (q - 1) + 2 * q * L.cells.card ∧
      c.map KrausGate.ev ∘ₗ portZeroEncode (M * q) (2 * q + 1) d =
        portZeroEncode (M * q) (2 * q + 1) d ∘ₗ
        ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat (QSite M q d))).toLinearMap ∘ₗ
          (Circuit.ofLayer L).map KrausGate.ev ∘ₗ
          (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat (QSite M q d)).symm).toLinearMap) := by
  obtain ⟨τ, ⟨r⟩, hτ⟩ := exists_permCirc_blockHost hq L dir hM_of hC_dir
  let mid := hostedLayer hτ
  refine ⟨r.fwd.comp ((Circuit.ofLayer mid).comp r.bwd),
    r.f_ub.comp ((Circuit.isUnbranched_ofLayer mid).comp r.b_ub),
    (r.f_U.mono fun _ h ↦ h.isTP).comp _ (Circuit.Forall.comp _
      ⟨isTP_hostedLayer hτ hL, fun _ ↦ trivial⟩ (r.b_U.mono fun _ h ↦ h.isTP)),
    fun hLU ↦ r.f_U.comp _ (Circuit.Forall.comp _
      ⟨isUnitary_hostedLayer hτ hLU, fun _ ↦ trivial⟩ r.b_U),
    circuit_isUnitaryOff_comp (Circuit.isUnitaryOff_of_forall_isUnitary D r.f_U)
      (circuit_isUnitaryOff_comp ⟨isUnitaryOff_hostedLayer hτ hD, fun _ ↦ trivial⟩
        (Circuit.isUnitaryOff_of_forall_isUnitary D r.b_U)),
    r.f_dim.comp ((Circuit.isDimBounded_ofLayer mid (fun s _ ↦ card_qudits_port s)
      (fun s _ ↦ card_qudits_port s)).comp r.b_dim),
    (Circuit.depth_comp _ _).trans <| by
      have h1 := Circuit.depth_comp (Circuit.ofLayer mid) r.bwd
      rw [Circuit.depth_ofLayer, depth_hostedLayer, zero_add] at h1
      have h2q : 2 * q * L.depth = q * L.depth + q * L.depth := by ring
      have := two_mul_half_mul_pred q; have := r.f_dep; have := r.b_dep; omega,
    (Circuit.gateCount_comp _ _).trans <| by
      have h1 := Circuit.gateCount_comp (Circuit.ofLayer mid) r.bwd
      rw [gateCount_ofLayer, gateCount_hostedLayer, zero_add] at h1
      have htwo : M * (q * (q - 1) / 2) + M * (q * (q - 1) / 2) = M * q * (q - 1) := by
        rw [← Nat.mul_add, ← two_mul, two_mul_half_mul_pred, mul_assoc]
      have h2c : 2 * q * L.cells.card = q * L.cells.card + q * L.cells.card := by ring
      have := r.f_gc; have := r.b_gc; omega, ?_⟩
  apply Matrix.ext_linearMap; intro x x'; apply LinearMap.ext_ring; ext y y'
  simp only [LinearMap.comp_apply, Matrix.singleLinearMap_apply, Circuit.map_comp,
    portZeroEncode_single, r.f_map, r.b_map, sitePermOp_conj_single, sitePermOp_conj_entry,
    Circuit.map_ofLayer, portZeroEncode_apply, AlgEquiv.toLinearMap_apply, reindexAlgEquiv_single]
  exact map_hostedLayer_apply hτ (blockHost_injective hq dir L) x x' y y'

/-- **Direct physical-port compilation of a full one-block layer**
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289; Prop. 2, p. 8). -/
theorem exists_unblock_portRing_oneBlock_layer (hq : 1 ≤ q)
    (o : ∀ j : Fin M, KrausFamily (blockSystem Fin.divNat (Qudits (Fin (M * q)) d) j)
      (blockSystem Fin.divNat (Qudits (Fin (M * q)) d) j)) (ho : ∀ j, (o j).IsTP)
    (D : Finset (Fin (M * q) × Fin (2 * q + 1))) (hD : ∀ i, ∃ w, (i, w) ∈ D) :
    ∃ c : Circuit (Geometry.portRing (M * q) (2 * q + 1)) KrausGate
        (Qudits (Fin (M * q) × Fin (2 * q + 1)) d) (Qudits (Fin (M * q) × Fin (2 * q + 1)) d),
      c.IsUnbranched ∧ c.Forall KrausGate.ev KrausFamily.IsTP ∧
      ((∀ j, (o j).IsUnitary) → c.Forall KrausGate.ev KrausFamily.IsUnitary) ∧
      c.IsUnitaryOff D ∧ c.IsDimBounded Finset.univ d ∧
      c.depth ≤ q * (q - 1) ∧ c.gateCount ≤ M * q * (q - 1) ∧
      c.map KrausGate.ev ∘ₗ
          ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst
            (Qudits (Fin (M * q) × Fin (2 * q + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring (M * q))
            (portWireEmbedding (M * q) q d)).map KrausGate.ev) =
        ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst
            (Qudits (Fin (M * q) × Fin (2 * q + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring (M * q))
            (portWireEmbedding (M * q) q d)).map KrausGate.ev) ∘ₗ
          ((reindexAlgEquiv ℂ ℂ
              (blockConfigEquiv Fin.divNat (Qudits (Fin (M * q)) d))).toLinearMap ∘ₗ
            (Circuit.ofLayer (Layer.ofOnsite (Γ := Geometry.ring M) (G := KrausGate) o)).map
              KrausGate.ev ∘ₗ
            (reindexAlgEquiv ℂ ℂ
              (blockConfigEquiv Fin.divNat (Qudits (Fin (M * q)) d)).symm).toLinearMap) := by
  let L : Layer (Geometry.ring M) KrausGate (BlkQ M q d) (BlkQ M q d) := Layer.ofOnsite o
  obtain ⟨c, hub, hTP, hU, hoff, hdim, hdep, hgc, hm⟩ :=
    exists_unblock_full_layer_aux hq L ⟨fun c ↦ absurd c.prop (Finset.notMem_empty _),
        fun s ↦ ho s.val⟩
      (fun _ ↦ false) (fun h ↦ absurd h Finset.not_nonempty_empty)
      (fun _ hc ↦ absurd hc (Finset.notMem_empty _)) D hD
  have hpe : portZeroEncode (M * q) (2 * q + 1) d =
      (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst (QWire M q d))).toLinearMap ∘ₗ
        (encodeCircuit (Geometry.ring (M * q))
          (portWireEmbedding (M * q) q d)).map KrausGate.ev :=
    LinearMap.ext (portZeroEncode_eq_portWireEmbedding (M * q) q d)
  rw [hpe] at hm
  exact ⟨c, hub, hTP, fun hoU ↦ hU ⟨fun c ↦ absurd c.prop (Finset.notMem_empty _),
        fun s ↦ hoU s.val⟩,
    hoff, hdim, by simpa [L, Layer.depth_ofOnsite] using hdep,
    by simpa [L, Layer.ofOnsite] using hgc, hm⟩

/-- **Direct physical-port compilation of a full blocked layer**
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289; Prop. 2, p. 8). -/
theorem Layer.exists_unblock_portRing (hM : 2 ≤ M) (hq : 1 ≤ q)
    (L : Layer (Geometry.ring M) KrausGate
      (blockSystem Fin.divNat (Qudits (Fin (M * q)) d))
      (blockSystem Fin.divNat (Qudits (Fin (M * q)) d)))
    (hL : L.Forall KrausGate.ev KrausFamily.IsTP)
    (D : Finset (Fin (M * q) × Fin (2 * q + 1))) (hD : ∀ i, ∃ w, (i, w) ∈ D) :
    ∃ c : Circuit (Geometry.portRing (M * q) (2 * q + 1)) KrausGate
        (Qudits (Fin (M * q) × Fin (2 * q + 1)) d) (Qudits (Fin (M * q) × Fin (2 * q + 1)) d),
      c.IsUnbranched ∧ c.Forall KrausGate.ev KrausFamily.IsTP ∧
      (L.Forall KrausGate.ev KrausFamily.IsUnitary →
        c.Forall KrausGate.ev KrausFamily.IsUnitary) ∧
      c.IsUnitaryOff D ∧ c.IsDimBounded Finset.univ d ∧
      c.depth ≤ q * (q - 1) + 2 * q * L.depth ∧
      c.gateCount ≤ M * q * (q - 1) + 2 * q * L.cells.card ∧
      c.map KrausGate.ev ∘ₗ
          ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst
            (Qudits (Fin (M * q) × Fin (2 * q + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring (M * q))
            (portWireEmbedding (M * q) q d)).map KrausGate.ev) =
        ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst
            (Qudits (Fin (M * q) × Fin (2 * q + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring (M * q))
            (portWireEmbedding (M * q) q d)).map KrausGate.ev) ∘ₗ
          ((reindexAlgEquiv ℂ ℂ
              (blockConfigEquiv Fin.divNat (Qudits (Fin (M * q)) d))).toLinearMap ∘ₗ
            (Circuit.ofLayer L).map KrausGate.ev ∘ₗ
            (reindexAlgEquiv ℂ ℂ
              (blockConfigEquiv Fin.divNat (Qudits (Fin (M * q)) d)).symm).toLinearMap) :=
by
  have hpe : portZeroEncode (M * q) (2 * q + 1) d =
      (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst (QWire M q d))).toLinearMap ∘ₗ
        (encodeCircuit (Geometry.ring (M * q))
          (portWireEmbedding (M * q) q d)).map KrausGate.ev :=
    LinearMap.ext (portZeroEncode_eq_portWireEmbedding (M * q) q d)
  have h := exists_unblock_full_layer_aux hq L hL (fun j ↦ decide (j ∈ L.cells)) (fun _ ↦ hM)
    (fun b hb ↦ ⟨decide_eq_true hb,
      decide_eq_false (ring_finRotate_notMem hM L.pairwiseDisjoint b hb)⟩) D hD
  simpa only [hpe] using h

end FullLayer

/-! ### Multi-layer blocked protocol compilation directly on the physical-port ring -/

section ProtocolCompilation
variable {M q d : ℕ} [NeZero d]

private noncomputable def parkedRegEmb (hq : 1 ≤ q) (dir : Fin M → Bool) {U : Fin M → Type}
    (e : ∀ j, U j ↪ Fin q → Fin d) (p : Fin (M * q)) : Anchored hq dir U p ↪ Fin q → Fin d := by
  classical
  exact if h : ∃ j : Fin M, anchor M q hq dir j = p then
    (blockFiberEquiv (anchor M q hq dir)
      (fun u ↦ ⟨fun hu ↦ anchor_injective hq dir (hu.trans h.choose_spec.symm),
        fun hu ↦ hu ▸ h.choose_spec⟩) U).toEmbedding.trans (e h.choose)
  else ⟨fun _ _ ↦ 0, fun _ _ _ ↦ funext fun ⟨u, hu⟩ ↦
    (h ⟨u, (mem_blockPreimage_singleton _).mp hu⟩).elim⟩

private noncomputable def parkedCodeMap (hq : 1 ≤ q) (dir : Fin M → Bool)
    {U : Fin M → Type} [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
    (e : ∀ j, U j ↪ Fin q → Fin d) :
    Matrix (Config U) (Config U) ℂ →ₗ[ℂ] Matrix (Config (QWire M q d)) (Config (QWire M q d)) ℂ :=
  (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst (QWire M q d))).toLinearMap ∘ₗ
    (encodeCircuit (Geometry.ring (M * q)) (portDataEmbedding (M * q) q d)).map KrausGate.ev ∘ₗ
    (encodeCircuit (Geometry.ring (M * q)) (parkedRegEmb (d := d) hq dir e)).map KrausGate.ev ∘ₗ
    (reindexAlgEquiv ℂ ℂ (blockConfigEquiv (anchor M q hq dir) U).symm).toLinearMap

private noncomputable def parkedWireEmb (hq : 1 ≤ q) (dir : Fin M → Bool) {U : Fin M → Type}
    (e : ∀ j, U j ↪ Fin q → Fin d) : Config U ↪ Config (QWire M q d) :=
  ((blockConfigEquiv (anchor M q hq dir) U).symm.toEmbedding.trans
    (Function.Embedding.piCongrRight fun p ↦
      (parkedRegEmb (d := d) hq dir e p).trans (portDataEmbedding (M * q) q d p))).trans
    (blockConfigEquiv Prod.fst (QWire M q d)).toEmbedding

private def unpackedWireEmb (hq : 1 ≤ q) {U : Fin M → Type} (e : ∀ j, U j ↪ Fin q → Fin d) :
    Config U ↪ Config (QWire M q d) :=
  ⟨fun z w ↦ if w.2 = dataWire ⟨w.1.val % q, Nat.mod_lt _ (by omega)⟩ then
      e (Fin.divNat w.1) (z (Fin.divNat w.1)) ⟨w.1.val % q, Nat.mod_lt _ (by omega)⟩ else 0,
   fun z₁ z₂ h ↦ funext fun j ↦ (e j).injective <| funext fun r ↦ by
     have h1 := congrFun h (blockSite M q j r, dataWire r)
     have hm : (⟨(blockSite M q j r).val % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = r :=
       Fin.ext (mod_blockSite j r)
     simp only [hm, ↓reduceIte] at h1
     generalize hdiv : Fin.divNat (blockSite M q j r) = j' at h1
     cases hdiv.symm.trans (divNat_blockSite j r)
     exact h1⟩

private theorem unpackedWireEmb_apply (hq : 1 ≤ q) {U : Fin M → Type}
    (e : ∀ j, U j ↪ Fin q → Fin d) (z : Config U) (w : Fin (M * q) × Fin (2 * q + 1)) :
    unpackedWireEmb (d := d) hq e z w =
      if w.2 = dataWire ⟨w.1.val % q, Nat.mod_lt _ (by omega)⟩ then
        e (Fin.divNat w.1) (z (Fin.divNat w.1)) ⟨w.1.val % q, Nat.mod_lt _ (by omega)⟩ else 0 := rfl

private theorem parkedCodeMap_apply (hq : 1 ≤ q) (dir : Fin M → Bool)
    {U : Fin M → Type} [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
    (e : ∀ j, U j ↪ Fin q → Fin d) (ρ : Matrix (Config U) (Config U) ℂ) :
    parkedCodeMap (d := d) hq dir e ρ =
      basisInclusion (parkedWireEmb (d := d) hq dir e) * ρ *
        (basisInclusion (parkedWireEmb (d := d) hq dir e))ᴴ := by
  simp only [parkedCodeMap, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  rw [← LinearMap.comp_apply (f := (encodeCircuit (Geometry.ring (M * q))
    (portDataEmbedding (M * q) q d)).map KrausGate.ev), ← map_encodeCircuit_trans,
    reindex_map_encodeCircuit, reindexAlgEquiv_eq_basisInclusion_mul]
  have htrans : basisInclusion ((Function.Embedding.piCongrRight fun s ↦
        (parkedRegEmb (d := d) hq dir e s).trans (portDataEmbedding (M * q) q d s)).trans
        (blockConfigEquiv Prod.fst (QWire M q d)).toEmbedding) *
      basisInclusion (blockConfigEquiv (anchor M q hq dir) U).symm.toEmbedding =
      basisInclusion (parkedWireEmb (d := d) hq dir e) := by
    rw [basisInclusion_mul_basisInclusion]; rfl
  calc _ = (basisInclusion ((Function.Embedding.piCongrRight fun s ↦
              (parkedRegEmb (d := d) hq dir e s).trans (portDataEmbedding (M * q) q d s)).trans
              (blockConfigEquiv Prod.fst (QWire M q d)).toEmbedding) *
            basisInclusion (blockConfigEquiv (anchor M q hq dir) U).symm.toEmbedding) * ρ *
          (basisInclusion ((Function.Embedding.piCongrRight fun s ↦
              (parkedRegEmb (d := d) hq dir e s).trans (portDataEmbedding (M * q) q d s)).trans
              (blockConfigEquiv Prod.fst (QWire M q d)).toEmbedding) *
            basisInclusion (blockConfigEquiv (anchor M q hq dir) U).symm.toEmbedding)ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [htrans]

private theorem parkedWireEmb_apply (hq : 1 ≤ q) (dir : Fin M → Bool) {U : Fin M → Type}
    (e : ∀ j, U j ↪ Fin q → Fin d) (z : Config U) (w : Fin (M * q) × Fin (2 * q + 1)) :
    parkedWireEmb (d := d) hq dir e z w =
      if h : ∃ j : Fin M, anchor M q hq dir j = w.1 then
        if hr : 1 ≤ w.2.val ∧ w.2.val < 1 + q then e h.choose (z h.choose)
            ⟨w.2.val - 1, by omega⟩ else 0
      else 0 := by
  classical
  simp only [parkedWireEmb, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    blockConfigEquiv_apply, Function.Embedding.piCongrRight_apply]
  by_cases h : ∃ j : Fin M, anchor M q hq dir j = w.1
  · rw [dite_eq_left h]
    simp only [parkedRegEmb, h, ↓reduceDIte, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, blockFiberEquiv_apply, blockConfigEquiv_symm_apply]
    change (if h' : 1 ≤ w.2.val ∧ w.2.val < 1 + q
        then some ⟨w.2.val - 1, by omega⟩ else none).elim 0
      (e h.choose (z h.choose)) = _
    split_ifs <;> rfl
  · rw [dite_eq_right h]; simp only [parkedRegEmb, h, ↓reduceDIte]
    change (if h' : 1 ≤ w.2.val ∧ w.2.val < 1 + q then
        some (⟨w.2.val - 1, by omega⟩ : Fin q) else none).elim 0 (fun _ ↦ 0) = 0
    split_ifs <;> rfl

private theorem gather_unpacked_eq_parked (hq : 1 ≤ q) (dir : Fin M → Bool)
    {U : Fin M → Type} (e : ∀ j, U j ↪ Fin q → Fin d) :
    sitePermOp (α := Fin d) (gatherRec hq d Finset.univ dir).1 *
        basisInclusion (unpackedWireEmb (d := d) hq e) =
      basisInclusion (parkedWireEmb (d := d) hq dir e) := by
  let g := gatherRec hq d Finset.univ dir
  refine sitePermOp_mul_basisInclusion_eq g.1 _ _ fun z w ↦ ?_
  by_cases h : ∃ j : Fin M, anchor M q hq dir j = w.1 ∧ ∃ r : Fin q, w.2 = dataWire r
  · obtain ⟨j, hj, r, hr⟩ := h
    have hw_eq : w = (anchor M q hq dir j, dataWire r) := Prod.ext hj.symm hr
    have hgw : w = g.1 (blockSite M q j r, dataWire r) := by
      rw [g.2.2, ite_eq_left (Finset.mem_univ j)]; exact hw_eq
    have hr1 : 1 ≤ (dataWire r).val ∧ (dataWire r).val < 1 + q := by simp [dataWire]
    rw [hgw, Equiv.symm_apply_apply, ← hgw, hw_eq, parkedWireEmb_apply,
      dite_eq_left ⟨j, rfl⟩, dite_eq_left hr1, unpackedWireEmb_apply]
    have hch : (⟨j, rfl⟩ : ∃ j', anchor M q hq dir j' = anchor M q hq dir j).choose = j :=
      anchor_injective hq dir
        (⟨j, rfl⟩ : ∃ j', anchor M q hq dir j' = anchor M q hq dir j).choose_spec
    have hr' : (⟨(dataWire r).val - 1, by omega⟩ : Fin q) = r := by ext; simp [dataWire]
    have hm : (⟨(blockSite M q j r).val % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = r :=
      Fin.ext (mod_blockSite j r)
    rw [hch, hr']; simp only [hm, ↓reduceIte]
    generalize hdiv : Fin.divNat (blockSite M q j r) = j'
    cases hdiv.symm.trans (divNat_blockSite j r)
    rfl
  · have hL : parkedWireEmb (d := d) hq dir e z w = 0 := by
      rw [parkedWireEmb_apply]; split_ifs with h1 h2
      · exact (h ⟨h1.choose, h1.choose_spec, ⟨w.2.val - 1, by omega⟩,
          by ext; dsimp only [dataWire]; omega⟩).elim
      · rfl
      · rfl
    have hR : unpackedWireEmb (d := d) hq e z (g.1.symm w) = 0 := by
      set u := g.1.symm w; rw [unpackedWireEmb_apply]
      split_ifs with hu
      · exfalso; let j := Fin.divNat u.1; let r : Fin q := ⟨u.1.val % q, Nat.mod_lt _ (by omega)⟩
        have hw := congrArg g.1
          (Prod.ext (blockSite_divNat_mod hq u.1).symm hu : u = (blockSite M q j r, dataWire r))
        rw [Equiv.apply_symm_apply, g.2.2, ite_eq_left (Finset.mem_univ j)] at hw
        exact h ⟨j, (congrArg Prod.fst hw).symm, r, congrArg Prod.snd hw⟩
      · rfl
    exact hL.trans hR.symm

private theorem exists_port_shuttle (hq : 1 ≤ q) (d₁ d₂ : Fin M → Bool)
    {U : Fin M → Type} [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
    (e : ∀ j, U j ↪ Fin q → Fin d) (D : Finset (Fin (M * q) × Fin (2 * q + 1))) :
    ∃ Ψ, IsUnitaryDilation (Geometry.portRing (M * q) (2 * q + 1)) D d
        (if d₁ = d₂ then 0 else q * (q - 1)) Ψ ∧
      Ψ ∘ₗ parkedCodeMap (d := d) hq d₁ e = parkedCodeMap (d := d) hq d₂ e := by
  by_cases heq : d₁ = d₂
  · subst heq; exact ⟨LinearMap.id, (isUnitaryDilation_id fun s _ ↦ card_qudits_port s).mono
      le_rfl (by simp), LinearMap.id_comp _⟩
  · let g₁ := gatherRec hq d Finset.univ d₁; let g₂ := gatherRec hq d Finset.univ d₂
    have hPP : (sitePermOp (α := Fin d) g₁.1)ᴴ * sitePermOp (α := Fin d) g₁.1 = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mul_self_of_mem (sitePermOp_mem_unitary _)
    have h1 : sitePermOp (α := Fin d) g₁.1 * basisInclusion (unpackedWireEmb (d := d) hq e) =
        basisInclusion (parkedWireEmb (d := d) hq d₁ e) := gather_unpacked_eq_parked hq d₁ e
    have h2 : sitePermOp (α := Fin d) g₂.1 * basisInclusion (unpackedWireEmb (d := d) hq e) =
        basisInclusion (parkedWireEmb (d := d) hq d₂ e) := gather_unpacked_eq_parked hq d₂ e
    refine ⟨g₂.2.1.fwd.map KrausGate.ev ∘ₗ g₁.2.1.bwd.map KrausGate.ev,
      ((g₁.2.1.dil_bwd D).comp (g₂.2.1.dil_fwd D)).mono le_rfl (by
        rw [ite_eq_right heq, ← two_mul, two_mul_half_mul_pred]), LinearMap.ext fun ρ ↦ ?_⟩
    simp only [LinearMap.comp_apply, g₁.2.1.b_map, g₂.2.1.f_map, parkedCodeMap_apply, ← h1, ← h2]
    let P₁ := sitePermOp (α := Fin d) g₁.1
    let P₂ := sitePermOp (α := Fin d) g₂.1
    let J := basisInclusion (unpackedWireEmb (d := d) hq e)
    have hL : P₁ᴴ * (P₁ * J) = J := by rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
    calc P₂ * (P₁ᴴ * ((P₁ * J) * ρ * (P₁ * J)ᴴ) * P₁) * P₂ᴴ
        = P₂ * ((P₁ᴴ * (P₁ * J)) * ρ * (P₁ᴴ * (P₁ * J))ᴴ) * P₂ᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = _ := by rw [hL]; simp only [conjTranspose_mul, Matrix.mul_assoc]; rfl

private theorem exists_port_parked_layer (hM : 2 ≤ M) (hq : 1 ≤ q)
    {U V : Fin M → Type} [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)] [∀ j, Nonempty (U j)]
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (L : Layer (Geometry.ring M) KrausGate U V) (hL : L.Forall KrausGate.ev KrausFamily.IsTP)
    (dL : Fin M → Bool) (hdL : ∀ b ∈ L.cells, dL b = true ∧ dL (finRotate M b) = false)
    (e : ∀ j, U j ↪ Fin q → Fin d) (f : ∀ j, V j ↪ Fin q → Fin d)
    (D : Finset (Fin (M * q) × Fin (2 * q + 1))) (hD : ∀ i, ∃ w, (i, w) ∈ D) :
    ∃ ΦL, IsUnitaryDilation (Geometry.portRing (M * q) (2 * q + 1)) D d (2 * q * L.depth) ΦL ∧
      ΦL ∘ₗ parkedCodeMap (d := d) hq dL e =
        parkedCodeMap (d := d) hq dL f ∘ₗ (Circuit.ofLayer L).map KrausGate.ev := by
  have : ∀ p : Fin (M * q), Nonempty (Anchored hq dL U p) :=
    fun _ ↦ ⟨fun ⟨j, _⟩ ↦ Classical.arbitrary (U j)⟩
  obtain ⟨L₁, hcells₁, hTP₁, hm₁⟩ := L.exists_coarsen (Γ' := Geometry.ring (M * q))
    (anchor M q hq dL) (rightSite M q hq)
    (fun b hb v hv ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      rw [cell_rightSite hM hq b, Finset.mem_insert, Finset.mem_singleton]
      exact (Finset.mem_insert.mp hu).imp (fun h ↦ by rw [h, anchor_eq_ite, (hdL b hb).1]; rfl)
        (fun h ↦ by rw [Finset.mem_singleton.mp h, anchor_eq_ite, (hdL b hb).2]; rfl))
    (fun b₁ hb₁ b₂ hb₂ hne ↦ by
      have hm (b) {v} (hv : v ∈ (Geometry.ring (M * q)).cell (rightSite M q hq b)) :
          Fin.divNat v ∈ (Geometry.ring M).cell b := by
        rw [cell_rightSite hM hq b, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [divNat_blockSite]
      exact Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ Finset.disjoint_left.mp
        (L.pairwiseDisjoint hb₁ hb₂ fun h ↦ hne (h ▸ rfl)) (hm b₁ h₁) (hm b₂ h₂))
  obtain ⟨L₂, hcells₂, hTP₂, hm₂⟩ := L₁.exists_encoded (hTP₁ hL)
    (parkedRegEmb (d := d) hq dL e) (parkedRegEmb (d := d) hq dL f)
  obtain ⟨ΦL, hΦL, hmL⟩ :=
    Layer.exists_portRing (N := M * q) (k := q) (d := d) (by nlinarith only [hM, hq]) L₂ hTP₂ D hD
  have hd_eq : L₂.depth = L.depth := by
    rw [Layer.depth, Layer.depth, Finset.filter_true_of_mem fun _ _ ↦ Geometry.ring_cost_pos _,
      Finset.filter_true_of_mem fun _ _ ↦ Geometry.ring_cost_pos _, hcells₂, hcells₁]
    exact if_congr Finset.image_nonempty rfl rfl
  refine ⟨ΦL, hΦL.mono le_rfl (by rw [hd_eq]), LinearMap.ext fun ρ ↦ ?_⟩
  have h1 := LinearMap.congr_fun hm₁ ρ
  have h2 := LinearMap.congr_fun hm₂
    ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv (anchor M q hq dL) U).symm) ρ)
  have h3 := LinearMap.congr_fun hmL ((encodeCircuit (Geometry.ring (M * q))
    (parkedRegEmb (d := d) hq dL e)).map KrausGate.ev
    ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv (anchor M q hq dL) U).symm) ρ))
  simp only [parkedCodeMap, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply] at h1 h2 h3 ⊢
  rw [h3, h2, h1]

private theorem exists_unblock_port_parked (hM : 2 ≤ M) (hq : 1 ≤ q) {B : ℕ} (hB : B ≤ d ^ q)
    (D : Finset (Fin (M * q) × Fin (2 * q + 1))) (hD : ∀ i, ∃ w, (i, w) ∈ D) :
    {U V : Fin M → Type} → [∀ j, Fintype (U j)] → [∀ j, DecidableEq (U j)] →
    [∀ j, Fintype (V j)] → [∀ j, DecidableEq (V j)] →
    (d₀ : Fin M → Bool) → (c : Circuit (Geometry.ring M) KrausGate U V) →
    c.IsUnbranched → c.Forall KrausGate.ev KrausFamily.IsTP → c.IsDimBounded Finset.univ B →
    (e : ∀ j, U j ↪ Fin q → Fin d) → (f : ∀ j, V j ↪ Fin q → Fin d) →
    ∃ (d₁ d₂ : Fin M → Bool) (Φc : _),
      (c.depth = 0 → d₁ = d₀ ∧ d₂ = d₀) ∧
      IsUnitaryDilation (Geometry.portRing (M * q) (2 * q + 1)) D d
        (if c.depth = 0 then 0 else (q ^ 2 + q) * c.depth - q * (q - 1)) Φc ∧
      Φc ∘ₗ parkedCodeMap (d := d) hq d₁ e = parkedCodeMap (d := d) hq d₂ f ∘ₗ c.map KrausGate.ev
  | U, _, i₁, i₂, i₃, i₄, d₀, Circuit.done _, _, _, hdim, e, f => by
    obtain rfl : i₁ = i₃ := Subsingleton.elim _ _; obtain rfl : i₂ = i₄ := Subsingleton.elim _ _
    have : ∀ j, Nonempty (U j) := fun j ↦ (Nat.card_pos_iff.mp (hdim j (Finset.mem_univ j)).1).1
    have : ∀ p, Nonempty (Anchored hq d₀ U p) :=
      fun _ ↦ ⟨fun ⟨j, _⟩ ↦ Classical.arbitrary (U j)⟩
    obtain ⟨Ψ, hΨ, hmΨ⟩ := exists_portRing_recode (N := M * q) (k := q) (d := d)
      (fun p ↦ (parkedRegEmb (d := d) hq d₀ e p).trans (portDataEmbedding (M * q) q d p))
      (fun p ↦ (parkedRegEmb (d := d) hq d₀ f p).trans (portDataEmbedding (M * q) q d p)) D hD
    refine ⟨d₀, d₀, Ψ, fun _ ↦ ⟨rfl, rfl⟩, hΨ.mono le_rfl (by simp), LinearMap.ext fun ρ ↦ ?_⟩
    rw [map_encodeCircuit_trans, map_encodeCircuit_trans] at hmΨ
    simpa only [parkedCodeMap, Circuit.map_done, LinearMap.comp_apply, LinearMap.id_apply,
      AlgEquiv.toLinearMap_apply] using LinearMap.congr_fun hmΨ
        ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv (anchor M q hq d₀) U).symm) ρ)
  | U, V, _, _, _, _, d₀, Circuit.step (Y := W) L next, hu, hTP, hdim, e, f => by
    have : ∀ j, Nonempty (U j) :=
      fun j ↦ (Nat.card_pos_iff.mp (hdim.1 j (Finset.mem_univ j)).1).1
    obtain ⟨i₀⟩ := L.nonempty_index_of_forall_isTP KrausGate.ev hTP.1
    let g : ∀ j, W j ↪ Fin q → Fin d := fun j ↦
      Classical.choice (nonempty_register_embedding hB ((hdim.2 i₀).input j (Finset.mem_univ j)).2)
    have hcdepth : (Circuit.step L next).depth = L.depth + (next i₀).depth := by
      rw [Circuit.depth_step]; simp only [hu.1 _ i₀]; rw [Finset.sup_const ⟨i₀, Finset.mem_univ _⟩]
    let d₀' : Fin M → Bool := if L.cells = ∅ then d₀ else fun j ↦ decide (j ∈ L.cells)
    obtain ⟨d₁, d₂, ΦR, h0R, hΦR, hmR⟩ :=
      exists_unblock_port_parked hM hq hB D hD d₀' (next i₀) (hu.2 i₀) (hTP.2 i₀) (hdim.2 i₀) g f
    let dL : Fin M → Bool := if L.cells = ∅ then d₁ else fun j ↦ decide (j ∈ L.cells)
    obtain ⟨ΦL, hΦL, hmL⟩ := exists_port_parked_layer hM hq L hTP.1 dL (fun b hb ↦ by
      simp only [dL, Finset.ne_empty_of_mem hb, ↓reduceIte, decide_eq_true_eq,
        decide_eq_false_iff_not]; exact ⟨hb, ring_finRotate_notMem hM L.pairwiseDisjoint b hb⟩)
      e g D hD
    obtain ⟨Ψ, hΨ, hmΨ⟩ := exists_port_shuttle (d := d) hq dL d₁ g D
    have hdL : L.depth = if L.cells = ∅ then 0 else 1 := by
      by_cases h : L.cells = ∅
      · simp [Layer.depth, h]
      · obtain ⟨b, hb⟩ := Finset.ne_empty_iff_nonempty.symm.mpr h
        rw [ite_eq_right h]
        exact ite_eq_left ⟨b, Finset.mem_filter.mpr ⟨hb, Geometry.ring_cost_pos b⟩⟩
    refine ⟨dL, d₂, ΦR ∘ₗ Ψ ∘ₗ ΦL, ?_, ((hΦL.comp hΨ).comp hΦR).mono le_rfl ?_,
      LinearMap.ext fun ρ ↦ ?_⟩
    · intro h0; by_cases h : L.cells = ∅
      · rw [hcdepth, hdL, ite_eq_left h, zero_add] at h0; simpa [dL, d₀', h] using h0R h0
      · rw [hcdepth, hdL, ite_eq_right h] at h0; omega
    · by_cases h : L.cells = ∅
      · have hdLeq : dL = d₁ := ite_eq_left h
        simp only [hdLeq, ↓reduceIte, hcdepth, hdL, h, zero_add, mul_zero]; omega
      · have hdLeq : dL = d₀' := by simp [dL, d₀', h]
        have hpos : (Circuit.step L next).depth ≠ 0 := by rw [hcdepth, hdL, ite_eq_right h]; omega
        rw [ite_eq_right hpos, hcdepth, hdL, ite_eq_right h, mul_one]
        have hqeq := mul_pred_add_two_mul_eq hq
        by_cases hN0 : (next i₀).depth = 0
        · rw [ite_eq_left (hdLeq.trans (h0R hN0).1.symm), ite_eq_left hN0]
          simp only [hN0, add_zero, mul_one]; omega
        · rw [ite_eq_right hN0]
          have := Nat.le_mul_of_pos_right (q ^ 2 + q) (Nat.pos_of_ne_zero hN0)
          have hmul : (q ^ 2 + q) * (1 + (next i₀).depth) =
              (q ^ 2 + q) + (q ^ 2 + q) * (next i₀).depth := by ring
          rw [hmul]; split_ifs <;> omega
    · rw [Circuit.step_eq_ofLayer_comp L hu.1 i₀, Circuit.map_comp]
      have h1 := LinearMap.congr_fun hmL ρ
      have h2 := LinearMap.congr_fun hmΨ ((Circuit.ofLayer L).map KrausGate.ev ρ)
      have h3 := LinearMap.congr_fun hmR ((Circuit.ofLayer L).map KrausGate.ev ρ)
      simp only [LinearMap.comp_apply] at h1 h2 h3 ⊢; rw [h1, h2, h3]

/-- **Direct physical-port compilation of a bounded blocked protocol.** For `2 ≤ M`, `1 ≤ q`,
`B ≤ d ^ q`, and input/output site bases of cardinality at most `d`, any `B`-bounded depth-`T`
protocol `Φ` on `Geometry.ring M` compiles directly between arbitrary sitewise wire codes `a, b`
on `Geometry.portRing (M * q) (2 * q + 1)` into a unitary dilation with environments in `D`,
port dimension `d` outside `D`, and exact intersite depth
`max (q * (q - 1)) ((q ^ 2 + q) * T)` (`< 2 * q ^ 2 * T` for `q ≥ 2, T ≥ 1`)
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289; Prop. 2, p. 8). -/
theorem IsBoundedProtocol.unblock_portRing_direct {B T : ℕ} (hM : 2 ≤ M) (hq : 1 ≤ q)
    (hB : B ≤ d ^ q) {X Z : Fin (M * q) → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    (hX : ∀ s, Nat.card (X s) ≤ d) (hZ : ∀ s, Nat.card (Z s) ≤ d)
    {Φ : Matrix (Config (blockSystem Fin.divNat X)) (Config (blockSystem Fin.divNat X)) ℂ →ₗ[ℂ]
      Matrix (Config (blockSystem Fin.divNat Z)) (Config (blockSystem Fin.divNat Z)) ℂ}
    (h : IsBoundedProtocol (Geometry.ring M) B T Φ)
    (a : ∀ s, X s ↪ blockSystem Prod.fst (Qudits (Fin (M * q) × Fin (2 * q + 1)) d) s)
    (b : ∀ s, Z s ↪ blockSystem Prod.fst (Qudits (Fin (M * q) × Fin (2 * q + 1)) d) s)
    (D : Finset (Fin (M * q) × Fin (2 * q + 1))) (hD : ∀ i, ∃ w, (i, w) ∈ D) :
    ∃ Φ', IsUnitaryDilation (Geometry.portRing (M * q) (2 * q + 1)) D d
        (max (q * (q - 1)) ((q ^ 2 + q) * T)) Φ' ∧
      Φ' ∘ₗ (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin (M * q) × Fin (2 * q + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring (M * q)) a).map KrausGate.ev =
        (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin (M * q) × Fin (2 * q + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring (M * q)) b).map KrausGate.ev ∘ₗ
          ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat Z)).toLinearMap ∘ₗ Φ ∘ₗ
            (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat X).symm).toLinearMap) := by
  obtain ⟨hXblk, hZblk⟩ := h.dimension_bounds
  have : ∀ s, Nonempty (X s) :=
    fun s ↦ ⟨(Nat.card_pos_iff.mp (hXblk (Fin.divNat s)).1).1.some ⟨s, by simp⟩⟩
  have : ∀ s, Nonempty (Z s) :=
    fun s ↦ ⟨(Nat.card_pos_iff.mp (hZblk (Fin.divNat s)).1).1.some ⟨s, by simp⟩⟩
  let eX : ∀ s, X s ↪ Fin d := fun s ↦ Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hX s))
  let eZ : ∀ s, Z s ↪ Fin d := fun s ↦ Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hZ s))
  let mkBlk {W : Fin (M * q) → Type} (eW : ∀ s, W s ↪ Fin d) :
      ∀ j : Fin M, blockSystem Fin.divNat W j ↪ Fin q → Fin d := fun j ↦
    ⟨fun z r ↦ eW (blockSite M q j r) (z ⟨blockSite M q j r, by simp [divNat_blockSite]⟩),
     fun z₁ z₂ heq ↦ funext fun ⟨s, hs⟩ ↦ by
       have hsr := (mem_blockPreimage_singleton _).mp hs ▸ blockSite_divNat_mod hq s
       have key : ∀ t (ht : t ∈ blockPreimage Fin.divNat {j}) (_ : t = s),
           eW t (z₁ ⟨t, ht⟩) = eW t (z₂ ⟨t, ht⟩) → z₁ ⟨s, hs⟩ = z₂ ⟨s, hs⟩ := by
         rintro _ _ rfl h'; exact (eW _).injective h'
       exact key _ _ hsr (congrFun heq ⟨s.val % q, Nat.mod_lt _ (by omega)⟩)⟩
  have hslot_eq {W : Fin (M * q) → Type} [∀ s, Fintype (W s)] [∀ s, DecidableEq (W s)]
      (eW : ∀ s, W s ↪ Fin d) :
      (Function.Embedding.piCongrRight fun s ↦ (eW s).trans (slotEmbedding hq d s)).trans
        (blockConfigEquiv Prod.fst (QWire M q d)).toEmbedding =
      (blockConfigEquiv Fin.divNat W).symm.toEmbedding.trans
        (unpackedWireEmb (d := d) hq (mkBlk eW)) :=
    Function.Embedding.ext fun x ↦ funext fun w ↦ by
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, blockConfigEquiv_apply,
        Function.Embedding.piCongrRight_apply, slotEmbedding_apply, unpackedWireEmb_apply]
      split_ifs with h0
      · change eW w.1 (x w.1) = eW (blockSite M q (Fin.divNat w.1) _) (x (blockSite M q _ _))
        exact congrArg (fun t ↦ eW t (x t)) (blockSite_divNat_mod hq w.1).symm
      · rfl
  obtain ⟨c, hTP, hcT, rfl, hu, hdim⟩ := h
  obtain ⟨d₁, d₂, ΦP, -, hΦP, hmP⟩ := exists_unblock_port_parked (d := d) hM hq hB D hD
    (fun _ ↦ false) c hu hTP hdim (mkBlk eX) (mkBlk eZ)
  obtain ⟨Ψ₁, hΨ₁, hmΨ₁⟩ := exists_portRing_recode (N := M * q) (k := q) (d := d)
    a (fun s ↦ (eX s).trans (slotEmbedding hq d s)) D hD
  obtain ⟨Ψ₂, hΨ₂, hmΨ₂⟩ := exists_portRing_recode (N := M * q) (k := q) (d := d)
    (fun s ↦ (eZ s).trans (slotEmbedding hq d s)) b D hD
  let g₁ := gatherRec hq d Finset.univ d₁; let g₂ := gatherRec hq d Finset.univ d₂
  have hG_inter : g₁.2.1.fwd.map KrausGate.ev ∘ₗ
      ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst (QWire M q d))).toLinearMap ∘ₗ
        (encodeCircuit (Geometry.ring (M * q))
          (fun s ↦ (eX s).trans (slotEmbedding hq d s))).map KrausGate.ev) =
      parkedCodeMap (d := d) hq d₁ (mkBlk eX) ∘ₗ
        (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat X).symm).toLinearMap :=
    LinearMap.ext fun ρ ↦ by
      have hJ : sitePermOp (α := Fin d) g₁.1 *
            basisInclusion (unpackedWireEmb (d := d) hq (mkBlk eX)) =
          basisInclusion (parkedWireEmb (d := d) hq d₁ (mkBlk eX)) :=
        gather_unpacked_eq_parked hq d₁ (mkBlk eX)
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, g₁.2.1.f_map,
        parkedCodeMap_apply]
      rw [reindex_map_encodeCircuit, hslot_eq eX, ← basisInclusion_mul_basisInclusion,
        reindexAlgEquiv_eq_basisInclusion_mul]
      let P₁ := sitePermOp (α := Fin d) g₁.1
      let JX := basisInclusion (unpackedWireEmb (d := d) hq (mkBlk eX))
      let EX := basisInclusion (blockConfigEquiv Fin.divNat X).symm.toEmbedding
      calc P₁ * ((JX * EX) * ρ * (JX * EX)ᴴ) * P₁ᴴ
          = (P₁ * JX) * (EX * ρ * EXᴴ) * (P₁ * JX)ᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hJ]
  have hS_inter : g₂.2.1.bwd.map KrausGate.ev ∘ₗ parkedCodeMap (d := d) hq d₂ (mkBlk eZ) =
      ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst (QWire M q d))).toLinearMap ∘ₗ
        (encodeCircuit (Geometry.ring (M * q))
          (fun s ↦ (eZ s).trans (slotEmbedding hq d s))).map KrausGate.ev) ∘ₗ
        (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat Z)).toLinearMap :=
    LinearMap.ext fun ρ ↦ by
      have hPP : (sitePermOp (α := Fin d) g₂.1)ᴴ * sitePermOp (α := Fin d) g₂.1 = 1 := by
        rw [← Matrix.star_eq_conjTranspose]
        exact Unitary.star_mul_self_of_mem (sitePermOp_mem_unitary _)
      have hJ : sitePermOp (α := Fin d) g₂.1 *
            basisInclusion (unpackedWireEmb (d := d) hq (mkBlk eZ)) =
          basisInclusion (parkedWireEmb (d := d) hq d₂ (mkBlk eZ)) :=
        gather_unpacked_eq_parked hq d₂ (mkBlk eZ)
      have hJ' : (sitePermOp (α := Fin d) g₂.1)ᴴ *
            basisInclusion (parkedWireEmb (d := d) hq d₂ (mkBlk eZ)) =
          basisInclusion (unpackedWireEmb (d := d) hq (mkBlk eZ)) := by
        rw [← hJ, ← Matrix.mul_assoc, hPP, Matrix.one_mul]
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, g₂.2.1.b_map,
        parkedCodeMap_apply]
      rw [reindex_map_encodeCircuit, hslot_eq eZ, reindexAlgEquiv_eq_basisInclusion_mul]
      have hbi : basisInclusion ((blockConfigEquiv Fin.divNat Z).symm.toEmbedding.trans
            (unpackedWireEmb (d := d) hq (mkBlk eZ))) *
          basisInclusion (blockConfigEquiv Fin.divNat Z).toEmbedding =
          basisInclusion (unpackedWireEmb (d := d) hq (mkBlk eZ)) := by
        rw [basisInclusion_mul_basisInclusion]; congr 1
        exact Function.Embedding.ext fun z ↦ by simp [Function.Embedding.trans_apply]
      let P₂ := sitePermOp (α := Fin d) g₂.1
      let JP := basisInclusion (parkedWireEmb (d := d) hq d₂ (mkBlk eZ))
      let JZ := basisInclusion (unpackedWireEmb (d := d) hq (mkBlk eZ))
      calc P₂ᴴ * (JP * ρ * JPᴴ) * P₂
          = (P₂ᴴ * JP) * ρ * (P₂ᴴ * JP)ᴴ := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = JZ * ρ * JZᴴ := by rw [hJ']
        _ = _ := by
            rw [show JZ = basisInclusion ((blockConfigEquiv Fin.divNat Z).symm.toEmbedding.trans
                (unpackedWireEmb (d := d) hq (mkBlk eZ))) *
              basisInclusion (blockConfigEquiv Fin.divNat Z).toEmbedding from hbi.symm]
            simp only [conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨Ψ₂ ∘ₗ g₂.2.1.bwd.map KrausGate.ev ∘ₗ ΦP ∘ₗ g₁.2.1.fwd.map KrausGate.ev ∘ₗ Ψ₁,
    ((((hΨ₁.comp (g₁.2.1.dil_fwd D)).comp hΦP).comp (g₂.2.1.dil_bwd D)).comp hΨ₂).mono le_rfl ?_,
    LinearMap.ext fun ρ ↦ ?_⟩
  · have htwo := two_mul_half_mul_pred q; by_cases h0 : c.depth = 0
    · rw [ite_eq_left h0]; exact le_max_of_le_left (by omega)
    · rw [ite_eq_right h0]; have hqeq := mul_pred_add_two_mul_eq hq
      have := Nat.le_mul_of_pos_right (q ^ 2 + q) (Nat.pos_of_ne_zero h0)
      have := Nat.mul_le_mul_left (q ^ 2 + q) hcT; exact le_max_of_le_right (by omega)
  · have h1 := LinearMap.congr_fun hmΨ₁ ρ; have h2 := LinearMap.congr_fun hG_inter ρ
    have h3 := LinearMap.congr_fun hmP
      ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat X).symm) ρ)
    have h4 := LinearMap.congr_fun hS_inter
      (c.map KrausGate.ev ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat X).symm) ρ))
    have h5 := LinearMap.congr_fun hmΨ₂ ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat Z))
      (c.map KrausGate.ev ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat X).symm) ρ)))
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply] at h1 h2 h3 h4 h5 ⊢
    rw [h1, h2, h3, h4, h5]

/-- **Single-block physical-port `QCcc` compilation of a bounded blocked protocol**
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289; Prop. 2, p. 8). -/
theorem IsBoundedProtocol.unblock_portRing_direct_isQCccBlock {B T : ℕ} (hM : 2 ≤ M) (hq : 1 ≤ q)
    (hB : B ≤ d ^ q) {X Z : Fin (M * q) → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    (hX : ∀ s, Nat.card (X s) ≤ d) (hZ : ∀ s, Nat.card (Z s) ≤ d)
    {Φ : Matrix (Config (blockSystem Fin.divNat X)) (Config (blockSystem Fin.divNat X)) ℂ →ₗ[ℂ]
      Matrix (Config (blockSystem Fin.divNat Z)) (Config (blockSystem Fin.divNat Z)) ℂ}
    (h : IsBoundedProtocol (Geometry.ring M) B T Φ)
    (a : ∀ s, X s ↪ blockSystem Prod.fst (Qudits (Fin (M * q) × Fin (2 * q + 1)) d) s)
    (b : ∀ s, Z s ↪ blockSystem Prod.fst (Qudits (Fin (M * q) × Fin (2 * q + 1)) d) s)
    (D : Finset (Fin (M * q) × Fin (2 * q + 1))) (hD : ∀ i, ∃ w, (i, w) ∈ D) :
    ∃ Φ', IsQCccBlock (Geometry.portRing (M * q) (2 * q + 1)) D d
        (max (q * (q - 1)) ((q ^ 2 + q) * T)) Φ' ∧
      Φ' ∘ₗ (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin (M * q) × Fin (2 * q + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring (M * q)) a).map KrausGate.ev =
        (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin (M * q) × Fin (2 * q + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring (M * q)) b).map KrausGate.ev ∘ₗ
          ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat Z)).toLinearMap ∘ₗ Φ ∘ₗ
            (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat X).symm).toLinearMap) := by
  obtain ⟨Φ', hΦ', hm⟩ := h.unblock_portRing_direct hM hq hB hX hZ a b D hD
  exact ⟨Φ', hΦ'.isQCccBlock, hm⟩

end ProtocolCompilation

end QuantumCircuit
