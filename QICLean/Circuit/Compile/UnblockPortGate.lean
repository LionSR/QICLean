/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Circuit.Compile.PortCode
import QICLean.Circuit.Compile.UnblockPortRouting

/-!
# Single-gate and unit-block direct physical-port unblocking

Direct compilation of individual `q`-blocked one-block and two-block gates (unitary or CPTP), and
of `q = 1` unitary two-block layers, onto the physical-port ring
`Geometry.portRing (M * q) (2 * q + 1)` with fixed port dimension `d`:

* single one-block gate (`exists_unblock_portRing_oneBlock_gate`, `_dilation`): depth and port gate
  count `≤ q * (q - 1) < q ^ 2`;
* single two-block gate (`exists_unblock_portRing_twoBlock_gate`, `_dilation`): depth
  `≤ q * (q - 1) + 2 * q = q ^ 2 + q` (`< 2 * q ^ 2` for `q ≥ 2`) and port gate count
  `≤ 2 * q ^ 2`;
* `q = 1` unitary two-block layer (`exists_unblock_portRing_twoBlock_unitary_one`): depth
  `≤ L.depth ≤ 1 < 2` and port gate count `≤ L.cells.card`.

Source: Piroli, Styliaris and Cirac, arXiv:2103.13367v3, Supplemental Material, `main.tex`,
lines 287–289 and proof of Proposition 2, p. 8.
-/

open Matrix ManyBody
open scoped Kronecker

namespace QuantumCircuit

namespace UnblockPort

section SpectatorLift

/-- Conjugating a configuration matrix unit by `sitePermOp π` permutes both configuration indices
by `π.symm`. -/
theorem sitePermOp_conj_single {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) (u u' : Config (Qudits V d)) :
    sitePermOp π * Matrix.single u u' (1 : ℂ) * (sitePermOp π)ᴴ =
      Matrix.single (u ∘ π.symm) (u' ∘ π.symm) 1 := by
  rw [sitePermOp_mul_mul_conjTranspose]; ext y y'
  simp only [reindex_apply, submatrix_apply, Matrix.single_apply]
  have hsc (z : Config (Qudits V d)) (v : V) :
      (siteConfigurationEquiv π fun _ ↦ Equiv.refl (Fin d)).symm z v = z (π v) := rfl
  refine if_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩ rfl rfl
  · funext v; rw [Function.comp_apply, h1, hsc, Equiv.apply_symm_apply]
  · funext v; rw [Function.comp_apply, h2, hsc, Equiv.apply_symm_apply]
  · funext v; rw [hsc, ← h1, Function.comp_apply, Equiv.symm_apply_apply]
  · funext v; rw [hsc, ← h2, Function.comp_apply, Equiv.symm_apply_apply]

/-- Matrix entries of `(sitePermOp π)ᴴ * M' * sitePermOp π` evaluate `M'` on configurations
precomposed with `π.symm`. -/
theorem sitePermOp_conj_entry {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) (M' : Matrix (Config (Qudits V d)) (Config (Qudits V d)) ℂ)
    (y y' : Config (Qudits V d)) :
    ((sitePermOp (α := Fin d) π)ᴴ * M' * sitePermOp (α := Fin d) π) y y' =
      M' (y ∘ π.symm) (y' ∘ π.symm) := by
  have hinv : sitePermOp (α := Fin d) π = (sitePermOp (α := Fin d) π⁻¹)ᴴ := by
    rw [conjTranspose_sitePermOp, inv_inv]
  rw [conjTranspose_sitePermOp, hinv, sitePermOp_mul_mul_conjTranspose]
  rfl

/-- Left multiplication by `sitePermOp π` transports a basis inclusion `basisInclusion e₁` to
`basisInclusion e₂` whenever `e₂ x w = e₁ x (π.symm w)`. -/
theorem sitePermOp_mul_basisInclusion_eq {V α β : Type} [Fintype V] [DecidableEq V]
    [Fintype α] [DecidableEq α] (π : Equiv.Perm V)
    (e₁ e₂ : β ↪ (V → α)) (h : ∀ x w, e₂ x w = e₁ x (π.symm w)) :
    sitePermOp (α := α) π * basisInclusion e₁ = basisInclusion e₂ := by
  ext σ x; rw [mul_basisInclusion_apply, sitePermOp_apply]
  simp only [basisInclusion, submatrix_apply, id, Matrix.one_apply]
  refine if_congr ⟨fun he ↦ funext fun v ↦ ?_, fun he ↦ funext fun w ↦ ?_⟩ rfl rfl
  · rw [h, he, Function.comp_apply, Equiv.apply_symm_apply]
  · simp [he, h]

/-- Reindexing a matrix unit `Matrix.single x x' c` by an equivalence `e` sends it to
`Matrix.single (e x) (e x') c`. -/
theorem reindexAlgEquiv_single {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (x x' : α) (c : ℂ) :
    reindexAlgEquiv ℂ ℂ e (Matrix.single x x' c) = Matrix.single (e x) (e x') c := by
  ext a b; simp [reindex_apply, Matrix.single_apply, Equiv.eq_symm_apply]

/-- Sequential composition of two circuits unitary off `D` remains unitary off `D`. -/
theorem circuit_isUnitaryOff_comp {S : Type} [DecidableEq S] {Γ : Geometry S}
    {D : Finset S} :
    {X Y Z : S → Type} → [∀ s, Fintype (X s)] → [∀ s, DecidableEq (X s)] →
    [∀ s, Fintype (Y s)] → [∀ s, DecidableEq (Y s)] →
    {c₁ : Circuit Γ KrausGate X Y} → {c₂ : Circuit Γ KrausGate Y Z} →
    c₁.IsUnitaryOff D → c₂.IsUnitaryOff D → (c₁.comp c₂).IsUnitaryOff D
  | _, _, _, i₁, i₂, i₃, i₄, Circuit.done _, _, _, h₂ => by
    obtain rfl : i₁ = i₃ := Subsingleton.elim _ _
    obtain rfl : i₂ = i₄ := Subsingleton.elim _ _
    exact h₂
  | _, _, _, _, _, _, _, Circuit.step _ _, _, h₁, h₂ =>
    ⟨h₁.1, fun i ↦ circuit_isUnitaryOff_comp (h₁.2 i) h₂⟩

/-- Tensor a Kraus family `K` on an active subsystem `α` with the identity on a spectator subsystem
`β`, transported across an equivalence `e : γ ≃ α × β`. -/
noncomputable def liftSpectatorGate {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (K : KrausFamily α α) (e : γ ≃ α × β) : KrausFamily γ γ :=
  (⟨K.Index, fun i ↦ K.op i ⊗ₖ (1 : Matrix β β ℂ)⟩ : KrausFamily (α × β) (α × β)).reindex e e

/-- Spectator lifting preserves trace preservation of a Kraus family. -/
theorem isTP_liftSpectatorGate {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {K : KrausFamily α α} (hK : K.IsTP) (e : γ ≃ α × β) : (liftSpectatorGate K e).IsTP := by
  refine KrausFamily.IsTP.reindex
    (K := ⟨K.Index, fun i ↦ K.op i ⊗ₖ (1 : Matrix β β ℂ)⟩) ?_ e e
  change ∑ i, (K.op i ⊗ₖ (1 : Matrix β β ℂ))ᴴ * (K.op i ⊗ₖ (1 : Matrix β β ℂ)) = 1
  simp_rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
  ext ⟨a, b⟩ ⟨a', b'⟩; have hE := congrFun (congrFun hK a) a'
  simp only [Matrix.one_apply, Matrix.sum_apply] at hE
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.one_apply, ← Finset.sum_mul, hE]
  split_ifs <;> simp_all

/-- Spectator lifting preserves unitarity of a Kraus family. -/
theorem isUnitary_liftSpectatorGate {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {K : KrausFamily α α} (hK : K.IsUnitary) (e : γ ≃ α × β) :
    (liftSpectatorGate K e).IsUnitary := by
  refine KrausFamily.IsUnitary.reindex
    (K := ⟨K.Index, fun i ↦ K.op i ⊗ₖ (1 : Matrix β β ℂ)⟩) ⟨hK.1, fun i ↦ ⟨?_, ?_⟩⟩ e e
  · change (K.op i ⊗ₖ (1 : Matrix β β ℂ))ᴴ * _ = 1
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, (hK.2 i).1]
    exact one_kronecker_one
  · change _ * (K.op i ⊗ₖ (1 : Matrix β β ℂ))ᴴ = 1
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, (hK.2 i).2]
    exact one_kronecker_one

/-- Every block Kraus family of a trace-preserving layer `L` is trace-preserving. -/
theorem isTP_blockFamily {S : Type} [DecidableEq S] {Γ : Geometry S}
    {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    {L : Layer Γ KrausGate X X} (hL : L.Forall KrausGate.ev KrausFamily.IsTP) (β : L.Block) :
    (⟨L.BlockIndex β, L.blockKraus KrausGate.ev β⟩ :
      KrausFamily (RegionConfig X (L.region β)) (RegionConfig X (L.region β))).IsTP :=
  L.blockEffect_eq_one KrausGate.ev hL β

/-- Every block Kraus family of a unitary layer `L` is unitary. -/
theorem isUnitary_blockFamily {S : Type} [DecidableEq S] {Γ : Geometry S}
    {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    {L : Layer Γ KrausGate X X} (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary) (β : L.Block) :
    (⟨L.BlockIndex β, L.blockKraus KrausGate.ev β⟩ :
      KrausFamily (RegionConfig X (L.region β)) (RegionConfig X (L.region β))).IsUnitary := by
  match β with
  | .inl b => exact hL.1 b
  | .inr s =>
    let e : RegionConfig X (L.region (.inr s)) ≃ X s.val :=
      ⟨fun u ↦ u ⟨s.val, Finset.mem_singleton_self _⟩,
       fun x ⟨v, hv⟩ ↦ (Finset.mem_singleton.mp hv).symm ▸ x,
       fun u ↦ funext fun ⟨v, hv⟩ ↦ by cases Finset.mem_singleton.mp hv; rfl,
       fun _ ↦ rfl⟩
    exact (hL.2 s).reindex e e

end SpectatorLift

section PortEncoding
variable {M q d : ℕ} [NeZero d]

/-- Physical site qudit family of local dimension `d` on `M * q` sites. -/
abbrev QSite (M q d : ℕ) := Qudits (Fin (M * q)) d

/-- Physical-port wire qudit family of local dimension `d` on `(M * q) × (2 * q + 1)` wires. -/
abbrev QWire (M q d : ℕ) := Qudits (Fin (M * q) × Fin (2 * q + 1)) d

/-- `q`-blocked site family on `M` blocks obtained from `QSite M q d` via `Fin.divNat`. -/
abbrev BlkQ (M q d : ℕ) := blockSystem Fin.divNat (QSite M q d)

/-- Isometric channel placing each physical site's qudit onto port wire `0` and initializing all
other wires to `0`. -/
noncomputable def portEnc (M q d : ℕ) [NeZero d] :
    Matrix (Config (QSite M q d)) (Config (QSite M q d)) ℂ →ₗ[ℂ]
      Matrix (Config (QWire M q d)) (Config (QWire M q d)) ℂ :=
  (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst (QWire M q d))).toLinearMap ∘ₗ
    (encodeCircuit (Geometry.ring (M * q)) (portWireEmbedding (M * q) q d)).map KrausGate.ev

/-- Basis embedding induced by `portEnc M q d`. -/
def portEmb (M q d : ℕ) [NeZero d] : Config (QSite M q d) ↪ Config (QWire M q d) :=
  (Function.Embedding.piCongrRight (portWireEmbedding (M * q) q d)).trans
    (blockConfigEquiv Prod.fst (QWire M q d)).toEmbedding

/-- Pointwise evaluation of `portEmb M q d x` on wire `w`: equals `x w.1` on port wire `0` and `0`
on all non-port wires. -/
theorem portEmb_apply (x : Config (QSite M q d)) (w : Fin (M * q) × Fin (2 * q + 1)) :
    portEmb M q d x w = if w.2 = 0 then x w.1 else 0 := rfl

/-- Action of `portEnc M q d` on a computational-basis matrix unit. -/
theorem portEnc_single (x x' : Config (QSite M q d)) :
    portEnc M q d (Matrix.single x x' 1) =
      Matrix.single (portEmb M q d x) (portEmb M q d x') 1 := by
  simp only [portEnc, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  rw [reindex_map_encodeCircuit, basisInclusion_mul_single_mul_conjTranspose]; rfl

/-- Explicit matrix-entry evaluation of `portEnc M q d A'`: vanishes unless all non-port wires
equal `0` in both indices, in which case it restricts to the port wires. -/
theorem portEnc_apply (A' : Matrix (Config (QSite M q d)) (Config (QSite M q d)) ℂ)
    (y y' : Config (QWire M q d)) :
    portEnc M q d A' y y' =
      if ∀ w : Fin (M * q) × Fin (2 * q + 1), w.2 ≠ 0 → y w = 0 ∧ y' w = 0 then
        A' (fun s ↦ y (s, 0)) (fun s ↦ y' (s, 0)) else 0 := by
  simp only [portEnc, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, reindex_map_encodeCircuit]
  change (basisInclusion (portEmb M q d) * A' * (basisInclusion (portEmb M q d))ᴴ) y y' = _
  have hm (z u) : basisInclusion (portEmb M q d) z u = if z = portEmb M q d u then 1 else 0 := by
    simp [basisInclusion, Matrix.one_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, hm]
  by_cases hall : ∀ w : Fin (M * q) × Fin (2 * q + 1), w.2 ≠ 0 → y w = 0 ∧ y' w = 0
  · rw [ite_eq_left hall]
    have hy : y = portEmb M q d (fun s ↦ y (s, 0)) := funext fun w ↦ by
      rw [portEmb_apply]
      split_ifs with h0
      · exact congrArg y (Prod.ext rfl h0)
      · exact (hall w h0).1
    have hy' : y' = portEmb M q d (fun s ↦ y' (s, 0)) := funext fun w ↦ by
      rw [portEmb_apply]
      split_ifs with h0
      · exact congrArg y' (Prod.ext rfl h0)
      · exact (hall w h0).2
    rw [Finset.sum_eq_single (fun s ↦ y' (s, 0)) (fun u _ hu ↦ by
      have hne : y' ≠ portEmb M q d u := fun h ↦ hu ((portEmb M q d).injective (h.symm.trans hy'))
      simp only [hne, ↓reduceIte, star_zero, mul_zero]) (by simp),
      Finset.sum_eq_single (fun s ↦ y (s, 0)) (fun u _ hu ↦ by
      have hne : y ≠ portEmb M q d u := fun h ↦ hu ((portEmb M q d).injective (h.symm.trans hy))
      simp only [hne, ↓reduceIte, zero_mul]) (by simp)]
    simp only [← hy, ← hy', ↓reduceIte, star_one, mul_one, one_mul]
  · rw [ite_eq_right hall]; refine Finset.sum_eq_zero fun u' _ ↦ ?_
    by_cases hy' : y' = portEmb M q d u'
    · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun u _ ↦ ?_) _
      by_cases hy : y = portEmb M q d u
      · exact (hall fun w hw ↦ ⟨by rw [hy, portEmb_apply, ite_eq_right hw],
          by rw [hy', portEmb_apply, ite_eq_right hw]⟩).elim
      · simp [hy]
    · simp [hy']

/-- Decomposition of a whole-site cell `inlCell p` into active port-sourced wires (matching block
region `R`) and spectator wires, under wire permutation `τ`. -/
def siteCellSplit (τ : Equiv.Perm (Fin (M * q) × Fin (2 * q + 1))) (p : Fin (M * q))
    (R : Finset (Fin M)) (hR : ∀ s : Fin (M * q), (τ (s, 0)).1 = p ↔ Fin.divNat s ∈ R) :
    RegionConfig (QWire M q d) ((Geometry.portRing (M * q) (2 * q + 1)).cell (inlCell p)) ≃
      RegionConfig (BlkQ M q d) R ×
      RegionConfig (QWire M q d)
        (((Geometry.portRing (M * q) (2 * q + 1)).cell (inlCell p)).filter
          fun w ↦ (τ.symm w).2 ≠ 0) :=
  let C := (Geometry.portRing (M * q) (2 * q + 1)).cell (inlCell p)
  let act := C.filter fun w ↦ (τ.symm w).2 = 0
  let rest := C.filter fun w ↦ (τ.symm w).2 ≠ 0
  let hunion : act ∪ rest = C := Finset.ext fun w ↦ by
    simp only [act, rest, Finset.mem_union, Finset.mem_filter]; tauto
  let hdis : Disjoint act rest := Finset.disjoint_left.mpr fun w h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  let eAct : {w // w ∈ act} ≃ {s // s ∈ blockPreimage Fin.divNat R} :=
    ⟨fun w ↦ ⟨(τ.symm w.val).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hR _).mp <| by
        have hw := Finset.mem_filter.mp w.property
        have h0 : τ.symm w.val = ((τ.symm w.val).1, 0) := Prod.ext rfl hw.2
        rw [← h0, Equiv.apply_symm_apply]; exact mem_cell_inlCell.mp hw.1⟩⟩,
     fun s ↦ ⟨τ (s.val, 0), Finset.mem_filter.mpr
        ⟨mem_cell_inlCell.mpr ((hR s.val).mpr (Finset.mem_filter.mp s.property).2), by simp⟩⟩,
     fun w ↦ Subtype.ext <| by
        conv_rhs => rw [← Equiv.apply_symm_apply τ w.val]
        exact congrArg τ (Prod.ext rfl (Finset.mem_filter.mp w.property).2.symm),
     fun s ↦ Subtype.ext (by simp)⟩
  ((Equiv.piCongrLeft' _ (Equiv.subtypeEquivRight fun _ ↦ by rw [hunion])).symm.trans
    (regionUnionEquiv hdis)).trans
    (((Equiv.piCongrLeft' (fun _ ↦ Fin d) eAct).trans
      (blockRegionConfigEquiv Fin.divNat (QSite M q d) R).symm).prodCongr (Equiv.refl _))

/-- Matrix-entry evaluation of a spectator-lifted block Kraus family on the whole-site cell
`inlCell p` under wire permutation `τ`: vanishes unless all spectator wires at `p` vanish in `y`
and `y'`, and otherwise evaluates `K.map` on the active blocked registers. -/
theorem map_siteCell_lift (τ : Equiv.Perm (Fin (M * q) × Fin (2 * q + 1))) (p : Fin (M * q))
    (R : Finset (Fin M)) (hR : ∀ s : Fin (M * q), (τ (s, 0)).1 = p ↔ Fin.divNat s ∈ R)
    (K : KrausFamily (RegionConfig (BlkQ M q d) R) (RegionConfig (BlkQ M q d) R))
    (x x' : Config (QSite M q d)) (y y' : Config (QWire M q d)) :
    (liftSpectatorGate K (siteCellSplit τ p R hR)).map
      (Matrix.single (fun v ↦ (portEmb M q d x ∘ τ.symm) v)
        (fun v ↦ (portEmb M q d x' ∘ τ.symm) v) 1)
      (fun v ↦ (y ∘ τ.symm) v) (fun v ↦ (y' ∘ τ.symm) v) =
    (if ∀ w, w.1 = p → (τ.symm w).2 ≠ 0 → y (τ.symm w) = 0 ∧ y' (τ.symm w) = 0 then 1 else 0) *
    K.map (Matrix.single (fun v : R ↦ (blockConfigEquiv Fin.divNat (QSite M q d)).symm x v.val)
        (fun v : R ↦ (blockConfigEquiv Fin.divNat (QSite M q d)).symm x' v.val) 1)
      (fun v : R ↦ (blockConfigEquiv Fin.divNat (QSite M q d)).symm (fun s ↦ y (s, 0)) v.val)
      (fun v : R ↦ (blockConfigEquiv Fin.divNat (QSite M q d)).symm (fun s ↦ y' (s, 0)) v.val) := by
  let e := siteCellSplit (d := d) τ p R hR
  have hmap : ∀ u u' v v', (liftSpectatorGate K e).map (Matrix.single u u' 1) v v' =
      (if (e v).2 = (e u).2 ∧ (e v').2 = (e u').2 then 1 else 0) *
        K.map (Matrix.single (e u).1 (e u').1 1) (e v).1 (e v').1 := fun u u' v v' ↦ by
    simp only [KrausFamily.map_matrixUnit_apply, liftSpectatorGate, KrausFamily.reindex,
      submatrix_apply, kroneckerMap_apply, Matrix.one_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : (e v).2 = (e u).2 <;> by_cases h2 : (e v').2 = (e u').2 <;> simp [h1, h2]
  rw [hmap]
  have hrest (z : Config (QWire M q d)) (u : Config (QSite M q d)) :
      (e fun v ↦ (z ∘ τ.symm) v).2 = (e fun v ↦ (portEmb M q d u ∘ τ.symm) v).2 ↔
        ∀ w, w.1 = p → (τ.symm w).2 ≠ 0 → z (τ.symm w) = 0 := by
    constructor
    · intro h w h1 h2
      have hw := congrFun h ⟨w, Finset.mem_filter.mpr ⟨mem_cell_inlCell.mpr h1, h2⟩⟩
      change z (τ.symm w) = portEmb M q d u (τ.symm w) at hw
      simpa [portEmb_apply, h2] using hw
    · intro h; funext ⟨w, hw⟩
      have hw' := Finset.mem_filter.mp hw
      change z (τ.symm w) = portEmb M q d u (τ.symm w)
      rw [h w (mem_cell_inlCell.mp hw'.1) hw'.2, portEmb_apply, ite_eq_right hw'.2]
  have hact_in (u : Config (QSite M q d)) : (e fun v ↦ (portEmb M q d u ∘ τ.symm) v).1 =
      fun v : R ↦ (blockConfigEquiv Fin.divNat (QSite M q d)).symm u v.val := by
    funext b s; change portEmb M q d u (τ.symm (τ (s.val, 0))) = u s.val
    rw [Equiv.symm_apply_apply]; rfl
  have hact_out (z : Config (QWire M q d)) : (e fun v ↦ (z ∘ τ.symm) v).1 =
      fun v : R ↦ (blockConfigEquiv Fin.divNat (QSite M q d)).symm (fun s ↦ z (s, 0)) v.val := by
    funext b s; change z (τ.symm (τ (s.val, 0))) = z (s.val, 0)
    rw [Equiv.symm_apply_apply]
  rw [hact_in x, hact_in x', hact_out y, hact_out y']
  exact congrArg (· * _) (if_congr (by
    rw [hrest y x, hrest y' x']
    exact ⟨fun ⟨h1, h2⟩ w hp hw ↦ ⟨h1 w hp hw, h2 w hp hw⟩,
      fun h ↦ ⟨fun w hp hw ↦ (h w hp hw).1, fun w hp hw ↦ (h w hp hw).2⟩⟩) rfl rfl)

end PortEncoding

end UnblockPort

open UnblockPort

section SingleGate
variable {M q d : ℕ} [NeZero d]

private theorem map_ofLayer_single {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}
    {W : S → Type} [∀ s, Fintype (W s)] [∀ s, DecidableEq (W s)] (c₀ : Γ.Cell)
    (K : KrausGate (Γ.cell c₀) W W) :
    (Circuit.ofLayer (Layer.single c₀ K)).map KrausGate.ev =
      (Layer.placeFamily (Γ.cell c₀) K).map := LinearMap.ext fun ρ ↦ by
  rw [Circuit.map_ofLayer, KrausFamily.map_apply, KrausFamily.map_apply]
  refine Fintype.sum_equiv (⟨fun i ↦ i.1 ⟨c₀, Finset.mem_singleton_self _⟩,
    fun k ↦ (fun ⟨_, h⟩ ↦ cast (by cases Finset.mem_singleton.mp h; rfl) k, fun _ ↦ ()),
    fun _ ↦ Prod.ext (funext fun ⟨_, h⟩ ↦ by cases Finset.mem_singleton.mp h; rfl) rfl,
    fun _ ↦ rfl⟩ : (Layer.single c₀ K).Index ≃ K.Index) _ _ fun i ↦
    congrArg (fun M ↦ M * ρ * Mᴴ) (Layer.kraus_single KrausGate.ev c₀ K i)

private theorem exists_unblock_single_region {dep gc : ℕ}
    {τ : Equiv.Perm (Fin (M * q) × Fin (2 * q + 1))} (r : PermCirc (M * q) q d dep gc τ)
    (p : Fin (M * q)) (R : Finset (Fin M))
    (hR : ∀ s : Fin (M * q), (τ (s, 0)).1 = p ↔ Fin.divNat s ∈ R)
    (g : KrausFamily (RegionConfig (BlkQ M q d) R) (RegionConfig (BlkQ M q d) R)) (hg : g.IsTP)
    (D : Finset (Fin (M * q) × Fin (2 * q + 1))) (hD : ∀ i, ∃ w, (i, w) ∈ D) :
    ∃ c : Circuit (Geometry.portRing (M * q) (2 * q + 1)) KrausGate (QWire M q d) (QWire M q d),
      c.IsUnbranched ∧ c.Forall KrausGate.ev KrausFamily.IsTP ∧
      (g.IsUnitary → c.Forall KrausGate.ev KrausFamily.IsUnitary) ∧
      c.IsUnitaryOff D ∧ c.IsDimBounded Finset.univ d ∧ c.depth ≤ 2 * dep ∧ c.gateCount ≤ 2 * gc ∧
      c.map KrausGate.ev ∘ₗ portEnc M q d = portEnc M q d ∘ₗ
        ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat (QSite M q d))).toLinearMap ∘ₗ
          (Layer.placeFamily R g).map ∘ₗ
          (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat (QSite M q d)).symm).toLinearMap) := by
  let Lmid : Layer (Geometry.portRing (M * q) (2 * q + 1)) KrausGate (QWire M q d) (QWire M q d) :=
    Layer.single (inlCell p) (liftSpectatorGate g (siteCellSplit τ p R hR))
  have hmid_off : Lmid.IsUnitaryOff D := ⟨fun ⟨b, hb⟩ _ hdis ↦ by
    obtain rfl : b = inlCell p := Finset.mem_singleton.mp hb; obtain ⟨w, hw⟩ := hD p
    exact (Finset.disjoint_left.mp hdis (mem_cell_inlCell.mpr rfl : (p, w) ∈ _) hw).elim,
    fun _ _ ↦ KrausFamily.isUnitary_single (one_mem _)⟩
  let c := r.fwd.comp ((Circuit.ofLayer Lmid).comp r.bwd)
  refine ⟨c, r.f_ub.comp ((Circuit.isUnbranched_ofLayer Lmid).comp r.b_ub),
    (r.f_U.mono fun _ h ↦ h.isTP).comp _ (Circuit.Forall.comp _
      ⟨Layer.forall_single _ (KrausFamily.isUnitary_single (one_mem _)).isTP _ _
        (isTP_liftSpectatorGate hg _), fun _ ↦ trivial⟩ (r.b_U.mono fun _ h ↦ h.isTP)),
    fun hgu ↦ r.f_U.comp _ (Circuit.Forall.comp _ ⟨Layer.forall_single _
      (KrausFamily.isUnitary_single (one_mem _)) _ _ (isUnitary_liftSpectatorGate hgu _),
      fun _ ↦ trivial⟩ r.b_U),
    circuit_isUnitaryOff_comp (Circuit.isUnitaryOff_of_forall_isUnitary D r.f_U)
      (circuit_isUnitaryOff_comp ⟨hmid_off, fun _ ↦ trivial⟩
        (Circuit.isUnitaryOff_of_forall_isUnitary D r.b_U)),
    r.f_dim.comp ((Circuit.isDimBounded_ofLayer Lmid (fun s _ ↦ card_qudits_port s)
      (fun s _ ↦ card_qudits_port s)).comp r.b_dim),
    (Circuit.depth_comp _ _).trans <| by
      have := Circuit.depth_comp (Circuit.ofLayer Lmid) r.bwd
      have hd0 : Lmid.depth = 0 := by simp [Lmid, Layer.single, Layer.depth, cost_inlCell]
      rw [Circuit.depth_ofLayer, hd0, zero_add] at this; have := r.f_dep; have := r.b_dep; omega,
    (Circuit.gateCount_comp _ _).trans <| by
      have := Circuit.gateCount_comp (Circuit.ofLayer Lmid) r.bwd
      have hg0 : Lmid.gateCount = 0 := by rw [Layer.gateCount_single]; rfl
      rw [gateCount_ofLayer, hg0, zero_add] at this; have := r.f_gc; have := r.b_gc; omega, ?_⟩
  apply Matrix.ext_linearMap; intro x x'; apply LinearMap.ext_ring; ext y y'
  simp only [LinearMap.comp_apply, Matrix.singleLinearMap_apply, c, Circuit.map_comp,
    portEnc_single, r.f_map, r.b_map, sitePermOp_conj_single, sitePermOp_conj_entry,
    Circuit.map_ofLayer, Layer.map_matrixUnit_apply, portEnc_apply]
  simp only [AlgEquiv.toLinearMap_apply, reindexAlgEquiv_single]
  simp only [coe_reindexAlgEquiv, reindex_apply, submatrix_apply]
  rw [Fintype.prod_eq_single (⟨inlCell p, Finset.mem_singleton_self _⟩ : Lmid.cells)
    fun b hb ↦ absurd (Subtype.ext (Finset.mem_singleton.mp b.property)) hb]
  change (liftSpectatorGate g (siteCellSplit τ p R hR)).map _ _ _ * _ = _
  rw [map_siteCell_lift]
  have hfree : (∏ t : Lmid.Free, (Lmid.onsite t).map
      (Matrix.single ((portEmb M q d x ∘ τ.symm) t.val) ((portEmb M q d x' ∘ τ.symm) t.val) 1)
      ((y ∘ τ.symm) t.val) ((y' ∘ τ.symm) t.val)) =
      if ∀ w, w.1 ≠ p → y (τ.symm w) = portEmb M q d x (τ.symm w) ∧
        y' (τ.symm w) = portEmb M q d x' (τ.symm w) then 1 else 0 := by
    have ht (t : Lmid.Free) : (Lmid.onsite t).map
        (Matrix.single ((portEmb M q d x ∘ τ.symm) t.val) ((portEmb M q d x' ∘ τ.symm) t.val) 1)
        ((y ∘ τ.symm) t.val) ((y' ∘ τ.symm) t.val) =
        if y (τ.symm t.val) = portEmb M q d x (τ.symm t.val) ∧
          y' (τ.symm t.val) = portEmb M q d x' (τ.symm t.val) then 1 else 0 := by
      simp [Lmid, Layer.single, KrausFamily.map_single, Matrix.single_apply, eq_comm]
    simp_rw [ht]
    by_cases h : ∀ w, w.1 ≠ p → y (τ.symm w) = portEmb M q d x (τ.symm w) ∧
        y' (τ.symm w) = portEmb M q d x' (τ.symm w)
    · rw [ite_eq_left h]; exact Finset.prod_eq_one fun t _ ↦ ite_eq_left (h t.val fun hp ↦
        t.property (Finset.mem_biUnion.mpr
          ⟨inlCell p, Finset.mem_singleton_self _, mem_cell_inlCell.mpr hp⟩))
    · rw [ite_eq_right h]; push Not at h; obtain ⟨w, hwp, hne⟩ := h
      refine Finset.prod_eq_zero
        (Finset.mem_univ ⟨w, by simp [Lmid, Layer.single, mem_cell_inlCell, hwp]⟩)
        (ite_eq_right fun hc ↦ hne hc.1 hc.2)
  have hplace : (Layer.placeFamily R g).map
      (Matrix.single ((blockConfigEquiv Fin.divNat (QSite M q d)).symm x)
        ((blockConfigEquiv Fin.divNat (QSite M q d)).symm x') 1)
      ((blockConfigEquiv Fin.divNat (QSite M q d)).symm (fun s ↦ y (s, 0)))
      ((blockConfigEquiv Fin.divNat (QSite M q d)).symm (fun s ↦ y' (s, 0))) =
      (if ∀ s : Fin (M * q), Fin.divNat s ∉ R → y (s, 0) = x s ∧ y' (s, 0) = x' s then 1 else 0) *
        g.map (Matrix.single (fun v : R ↦ (blockConfigEquiv Fin.divNat (QSite M q d)).symm x v.val)
          (fun v : R ↦ (blockConfigEquiv Fin.divNat (QSite M q d)).symm x' v.val) 1)
          (fun v : R ↦ (blockConfigEquiv Fin.divNat (QSite M q d)).symm (fun s ↦ y (s, 0)) v.val)
          (fun v : R ↦
            (blockConfigEquiv Fin.divNat (QSite M q d)).symm (fun s ↦ y' (s, 0)) v.val) := by
    simp only [KrausFamily.map_matrixUnit_apply, Layer.placeFamily, place_apply]
    have hiff (z u : Config (QSite M q d)) :
        (∀ b ∉ R, (blockConfigEquiv Fin.divNat (QSite M q d)).symm z b =
          (blockConfigEquiv Fin.divNat (QSite M q d)).symm u b) ↔
        ∀ s : Fin (M * q), Fin.divNat s ∉ R → z s = u s :=
      ⟨fun h s hs ↦ congrFun (h (Fin.divNat s) hs) ⟨s, by simp⟩,
       fun h b hb ↦ funext fun ⟨s, hs⟩ ↦ h s ((mem_blockPreimage_singleton _).mp hs ▸ hb)⟩
    simp only [hiff]
    by_cases h : ∀ s : Fin (M * q), Fin.divNat s ∉ R → y (s, 0) = x s ∧ y' (s, 0) = x' s
    · rw [ite_eq_left h, one_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [ite_eq_left fun s hs ↦ (h s hs).1, ite_eq_left fun s hs ↦ (h s hs).2]
    · rw [ite_eq_right h, zero_mul]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases h1 : ∀ s : Fin (M * q), Fin.divNat s ∉ R → y (s, 0) = x s
      · rw [ite_eq_left h1, ite_eq_right fun h2 ↦ h fun s hs ↦ ⟨h1 s hs, h2 s hs⟩, star_zero,
          mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  rw [hfree, hplace]
  have hy_inv (w : Fin (M * q) × Fin (2 * q + 1)) : y (τ.symm (τ w)) = y w :=
    congrArg (fun u ↦ (y u : Fin d)) (Equiv.symm_apply_apply τ w)
  have hy'_inv (w : Fin (M * q) × Fin (2 * q + 1)) : y' (τ.symm (τ w)) = y' w :=
    congrArg (fun u ↦ (y' u : Fin d)) (Equiv.symm_apply_apply τ w)
  have hcomb : (∀ w, w.1 = p → (τ.symm w).2 ≠ 0 → y (τ.symm w) = 0 ∧ y' (τ.symm w) = 0) ∧
      (∀ w, w.1 ≠ p → y (τ.symm w) = portEmb M q d x (τ.symm w) ∧
        y' (τ.symm w) = portEmb M q d x' (τ.symm w)) ↔
      (∀ v : Fin (M * q) × Fin (2 * q + 1), v.2 ≠ 0 → y v = 0 ∧ y' v = 0) ∧
      (∀ s : Fin (M * q), Fin.divNat s ∉ R → y (s, 0) = x s ∧ y' (s, 0) = x' s) := by
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun v hv ↦ if hp : (τ v).1 = p then by
        have := h1 (τ v) hp (by rw [Equiv.symm_apply_apply]; exact hv)
        rwa [hy_inv v, hy'_inv v] at this
      else by
        have := h2 (τ v) hp
        rw [hy_inv v, hy'_inv v, Equiv.symm_apply_apply, portEmb_apply, portEmb_apply,
          ite_eq_right hv, ite_eq_right hv] at this
        exact this,
      fun s hs ↦ by
        have := h2 (τ (s, 0)) (mt (hR s).mp hs)
        rw [hy_inv (s, 0), hy'_inv (s, 0), Equiv.symm_apply_apply, portEmb_apply, portEmb_apply,
          ite_eq_left rfl, ite_eq_left rfl] at this
        exact this⟩,
      fun ⟨h0, h1⟩ ↦ ⟨fun w _ hw ↦ h0 _ hw, fun w hw ↦ if h2 : (τ.symm w).2 = 0 then by
        have hp : τ.symm w = ((τ.symm w).1, 0) := Prod.ext rfl h2
        have hnr : Fin.divNat (τ.symm w).1 ∉ R := fun hm ↦ hw <| by
          have := (hR _).mpr hm; rw [← hp, Equiv.apply_symm_apply] at this; exact this
        rw [hp]; simpa [portEmb_apply] using h1 _ hnr
      else by simpa [portEmb_apply, h2] using h0 _ h2⟩⟩
  by_cases hb : (∀ v : Fin (M * q) × Fin (2 * q + 1), v.2 ≠ 0 → y v = 0 ∧ y' v = 0) ∧
      (∀ s : Fin (M * q), Fin.divNat s ∉ R → y (s, 0) = x s ∧ y' (s, 0) = x' s)
  · have ha := hcomb.mpr hb
    rw [ite_eq_left ha.1, ite_eq_left ha.2, ite_eq_left hb.1, ite_eq_left hb.2, one_mul, mul_one]
  · have ha := mt hcomb.mp hb
    have hL0 : (if ∀ w, w.1 = p → (τ.symm w).2 ≠ 0 → y (τ.symm w) = 0 ∧ y' (τ.symm w) = 0 then
          (1 : ℂ) else 0) *
        g.map (Matrix.single (fun v : R ↦ (blockConfigEquiv Fin.divNat (QSite M q d)).symm x v.val)
            (fun v : R ↦ (blockConfigEquiv Fin.divNat (QSite M q d)).symm x' v.val) 1)
          (fun v : R ↦ (blockConfigEquiv Fin.divNat (QSite M q d)).symm (fun s ↦ y (s, 0)) v.val)
          (fun v : R ↦ (blockConfigEquiv Fin.divNat (QSite M q d)).symm (fun s ↦ y' (s, 0)) v.val) *
        (if ∀ w, w.1 ≠ p → y (τ.symm w) = portEmb M q d x (τ.symm w) ∧
          y' (τ.symm w) = portEmb M q d x' (τ.symm w) then 1 else 0) = 0 := by
      by_cases h1 : ∀ w, w.1 = p → (τ.symm w).2 ≠ 0 → y (τ.symm w) = 0 ∧ y' (τ.symm w) = 0
      · rw [ite_eq_right fun h2 ↦ ha ⟨h1, h2⟩, mul_zero]
      · rw [ite_eq_right h1, zero_mul, zero_mul]
    rw [hL0]
    by_cases h1 : ∀ v : Fin (M * q) × Fin (2 * q + 1), v.2 ≠ 0 → y v = 0 ∧ y' v = 0
    · rw [ite_eq_left h1, ite_eq_right fun h2 ↦ hb ⟨h1, h2⟩, zero_mul]
    · rw [ite_eq_right h1]

/-- **Direct physical-port compilation of a single one-block gate.** For `q ≥ 1` and a
trace-preserving channel `g` on block `b`, there is an unbranched trace-preserving circuit on
`Geometry.portRing (M * q) (2 * q + 1)` of depth and port gate count at most `q * (q - 1)`
(`< q ^ 2`), preserving unitarity, `IsUnitaryOff D`, and wire dimension `d`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289; Prop. 2, p. 8). -/
theorem exists_unblock_portRing_oneBlock_gate (hq : 1 ≤ q) (b : Fin M)
    (g : KrausFamily (blockSystem Fin.divNat (Qudits (Fin (M * q)) d) b)
      (blockSystem Fin.divNat (Qudits (Fin (M * q)) d) b)) (hg : g.IsTP)
    (D : Finset (Fin (M * q) × Fin (2 * q + 1))) (hD : ∀ i, ∃ w, (i, w) ∈ D) :
    ∃ c : Circuit (Geometry.portRing (M * q) (2 * q + 1)) KrausGate
        (Qudits (Fin (M * q) × Fin (2 * q + 1)) d) (Qudits (Fin (M * q) × Fin (2 * q + 1)) d),
      c.IsUnbranched ∧ c.Forall KrausGate.ev KrausFamily.IsTP ∧
      (g.IsUnitary → c.Forall KrausGate.ev KrausFamily.IsUnitary) ∧
      c.IsUnitaryOff D ∧ c.IsDimBounded Finset.univ d ∧
      c.depth ≤ q * (q - 1) ∧ c.gateCount ≤ q * (q - 1) ∧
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
            (Layer.placeFamily {b} (g.reindex (siteEquiv _ b) (siteEquiv _ b))).map ∘ₗ
            (reindexAlgEquiv ℂ ℂ
              (blockConfigEquiv Fin.divNat (Qudits (Fin (M * q)) d)).symm).toLinearMap) := by
  let gR := gatherRec hq d {b} (fun _ ↦ true)
  let r : PermCirc (M * q) q d (q * (q - 1) / 2) (q * (q - 1) / 2)
      (gR.1 * sitePermOf (recodeSigma (M := M) hq)) :=
    ((PermCirc.site d (recodeSigma (M := M) hq)).comp gR.2.1).weaken (by omega) (by simp) rfl
  have hR (s : Fin (M * q)) :
      ((gR.1 * sitePermOf (recodeSigma (M := M) hq)) (s, 0)).1 = rightSite M q hq b ↔
        Fin.divNat s ∈ ({b} : Finset (Fin M)) := by
    rw [Equiv.Perm.mul_apply]
    conv_lhs => rw [← blockSite_divNat_mod hq s, recodePerm_port, gR.2.2]
    set j := Fin.divNat s
    by_cases hjb : j = b
    · subst hjb; simp [anchor_eq_ite]
    · simp only [Finset.mem_singleton, hjb, ↓reduceIte, iff_false]
      exact fun heq ↦ hjb (by simpa [divNat_blockSite] using congrArg Fin.divNat heq)
  obtain ⟨c, hub, hTP, hU, hoff, hdim, hdep, hgc, hm⟩ :=
    exists_unblock_single_region r (rightSite M q hq b) {b} hR
      (g.reindex (siteEquiv _ b) (siteEquiv _ b)) (hg.reindex _ _) D hD
  rw [two_mul_half_mul_pred] at hdep hgc
  exact ⟨c, hub, hTP, fun hgu ↦ hU (hgu.reindex _ _), hoff, hdim, hdep, hgc, hm⟩

/-- **Unitary dilation corollary for a single one-block gate on the physical-port ring**
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289; Prop. 2, p. 8). -/
theorem exists_unblock_portRing_oneBlock_gate_dilation (hq : 1 ≤ q) (b : Fin M)
    (g : KrausFamily (blockSystem Fin.divNat (Qudits (Fin (M * q)) d) b)
      (blockSystem Fin.divNat (Qudits (Fin (M * q)) d) b)) (hg : g.IsTP)
    (D : Finset (Fin (M * q) × Fin (2 * q + 1))) (hD : ∀ i, ∃ w, (i, w) ∈ D) :
    ∃ Φ', IsUnitaryDilation (Geometry.portRing (M * q) (2 * q + 1)) D d (q * (q - 1)) Φ' ∧
      Φ' ∘ₗ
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
            (Layer.placeFamily {b} (g.reindex (siteEquiv _ b) (siteEquiv _ b))).map ∘ₗ
            (reindexAlgEquiv ℂ ℂ
              (blockConfigEquiv Fin.divNat (Qudits (Fin (M * q)) d)).symm).toLinearMap) := by
  obtain ⟨c, hub, hTP, -, hoff, hdim, hdep, -, hm⟩ :=
    exists_unblock_portRing_oneBlock_gate hq b g hg D hD
  exact ⟨c.map KrausGate.ev, (Circuit.isUnitaryDilation D c hTP hub hoff
    (hdim.mono (Finset.subset_univ _) le_rfl)).mono le_rfl hdep, hm⟩

/-- **Direct physical-port compilation of a single two-block gate.** For `2 ≤ M` and `1 ≤ q`, any
trace-preserving two-block gate `g` on `{b, b + 1}` compiles directly on
`Geometry.portRing (M * q) (2 * q + 1)` with depth at most `q * (q - 1) + 2 * q`
(`= q ^ 2 + q < 2 * q ^ 2` for `q ≥ 2`) and port gate count at most `2 * q ^ 2`, preserving
unitarity, `IsUnitaryOff D`, and wire dimension `d`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289; Prop. 2, p. 8). -/
theorem exists_unblock_portRing_twoBlock_gate (hM : 2 ≤ M) (hq : 1 ≤ q) (b : Fin M)
    (g : KrausGate ((Geometry.ring M).cell b)
      (blockSystem Fin.divNat (Qudits (Fin (M * q)) d))
      (blockSystem Fin.divNat (Qudits (Fin (M * q)) d))) (hg : g.IsTP)
    (D : Finset (Fin (M * q) × Fin (2 * q + 1))) (hD : ∀ i, ∃ w, (i, w) ∈ D) :
    ∃ c : Circuit (Geometry.portRing (M * q) (2 * q + 1)) KrausGate
        (Qudits (Fin (M * q) × Fin (2 * q + 1)) d) (Qudits (Fin (M * q) × Fin (2 * q + 1)) d),
      c.IsUnbranched ∧ c.Forall KrausGate.ev KrausFamily.IsTP ∧
      (g.IsUnitary → c.Forall KrausGate.ev KrausFamily.IsUnitary) ∧
      c.IsUnitaryOff D ∧ c.IsDimBounded Finset.univ d ∧
      c.depth ≤ q * (q - 1) + 2 * q ∧ c.gateCount ≤ 2 * q ^ 2 ∧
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
            (Circuit.ofLayer (Layer.single (Γ := Geometry.ring M) b g)).map KrausGate.ev ∘ₗ
            (reindexAlgEquiv ℂ ℂ
              (blockConfigEquiv Fin.divNat (Qudits (Fin (M * q)) d)).symm).toLinearMap) := by
  let A : Finset (Fin M) := {b, finRotate M b}
  let dir : Fin M → Bool := fun j ↦ decide (j = b)
  let gR := gatherRec hq d A dir
  let bR := boundaryPrefixRec hM hq d {b} (by simp) q le_rfl
  let r : PermCirc (M * q) q d (q * (q - 1) / 2 + q) (q * (q - 1) + q)
      (bR.1 * (gR.1 * sitePermOf (recodeSigma (M := M) hq))) :=
    (((PermCirc.site d (recodeSigma (M := M) hq)).comp gR.2.1).comp bR.2.1).weaken (by simp) (by
      have h1 : A.card * (q * (q - 1) / 2) ≤ q * (q - 1) := by
        have := Nat.mul_le_mul_right (q * (q - 1) / 2)
          (Finset.card_le_two (a := b) (b := finRotate M b))
        rwa [two_mul_half_mul_pred] at this
      simp only [Finset.card_singleton, mul_one]; omega) rfl
  have hR (s : Fin (M * q)) :
      ((bR.1 * (gR.1 * sitePermOf (recodeSigma (M := M) hq))) (s, 0)).1 =
        leftSite M q hq (finRotate M b) ↔
        Fin.divNat s ∈ (Geometry.ring M).cell b := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    conv_lhs => rw [← blockSite_divNat_mod hq s, recodePerm_port, gR.2.2]
    set j := Fin.divNat s; let r' : Fin q := ⟨s.val % q, Nat.mod_lt _ (by omega)⟩
    change _ ↔ j ∈ ({b, finRotate M b} : Finset (Fin M)); by_cases hjb : j = b
    · subst hjb; rw [ite_eq_left (Finset.mem_insert_self _ _), anchor_eq_ite,
        show dir j = true from decide_eq_true rfl, ite_eq_left rfl, bR.2.2,
        ite_eq_left ⟨r'.isLt, Finset.mem_image_of_mem _ (Finset.mem_singleton_self j)⟩,
        divNat_blockSite]; simp
    · by_cases hjr : j = finRotate M b
      · rw [hjr]
        have hnot : leftSite M q hq (finRotate M b) ∉
            ({b} : Finset (Fin M)).image (rightSite M q hq) := by
          simp only [Finset.image_singleton, Finset.mem_singleton]; intro h
          exact ring_finRotate_ne hM b
            (show finRotate M b = b by simpa [divNat_blockSite] using congrArg Fin.divNat h).symm
        rw [ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), anchor_eq_ite,
          show dir (finRotate M b) = false from decide_eq_false (ring_finRotate_ne hM b).symm,
          ite_eq_right Bool.false_ne_true, bR.2.2, ite_eq_right fun h ↦ hnot h.2]; simp
      · have hnotA : j ∉ A := by simp [A, hjb, hjr, -finRotate_apply]
        have hnotB : blockSite M q j r' ∉ ({b} : Finset (Fin M)).image (rightSite M q hq) := by
          simp only [Finset.image_singleton, Finset.mem_singleton]; intro h
          exact hjb (by simpa [divNat_blockSite] using congrArg Fin.divNat h)
        rw [ite_eq_right hnotA, bR.2.2, ite_eq_right fun h ↦ hnotB h.2]
        simp only [Finset.mem_insert, Finset.mem_singleton, hjb, hjr, or_self, iff_false]
        exact fun h ↦ hjr (by simpa [divNat_blockSite] using congrArg Fin.divNat h)
  obtain ⟨c, hub, hTP, hU, hoff, hdim, hdep, hgc, hm⟩ :=
    exists_unblock_single_region r (leftSite M q hq (finRotate M b))
      ((Geometry.ring M).cell b) hR g hg D hD
  have hd : 2 * (q * (q - 1) / 2 + q) = q * (q - 1) + 2 * q := by
    rw [Nat.mul_add, two_mul_half_mul_pred]
  have hg' : 2 * (q * (q - 1) + q) = 2 * q ^ 2 := by zify [hq]; ring
  rw [hd] at hdep; rw [hg'] at hgc; rw [map_ofLayer_single]
  exact ⟨c, hub, hTP, hU, hoff, hdim, hdep, hgc, hm⟩

/-- **Unitary dilation corollary for a single two-block gate on the physical-port ring**
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289; Prop. 2, p. 8). -/
theorem exists_unblock_portRing_twoBlock_gate_dilation (hM : 2 ≤ M) (hq : 1 ≤ q) (b : Fin M)
    (g : KrausGate ((Geometry.ring M).cell b)
      (blockSystem Fin.divNat (Qudits (Fin (M * q)) d))
      (blockSystem Fin.divNat (Qudits (Fin (M * q)) d))) (hg : g.IsTP)
    (D : Finset (Fin (M * q) × Fin (2 * q + 1))) (hD : ∀ i, ∃ w, (i, w) ∈ D) :
    ∃ Φ', IsUnitaryDilation (Geometry.portRing (M * q) (2 * q + 1)) D d (q ^ 2 + q) Φ' ∧
      Φ' ∘ₗ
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
            (Circuit.ofLayer (Layer.single (Γ := Geometry.ring M) b g)).map KrausGate.ev ∘ₗ
            (reindexAlgEquiv ℂ ℂ
              (blockConfigEquiv Fin.divNat (Qudits (Fin (M * q)) d)).symm).toLinearMap) := by
  obtain ⟨c, hub, hTP, -, hoff, hdim, hdep, -, hm⟩ :=
    exists_unblock_portRing_twoBlock_gate hM hq b g hg D hD
  exact ⟨c.map KrausGate.ev, (Circuit.isUnitaryDilation D c hTP hub hoff
    (hdim.mono (Finset.subset_univ _) le_rfl)).mono le_rfl
    (hdep.trans (mul_pred_add_two_mul_eq hq).le), hm⟩

/-- Entries of the basis inclusion of the port embedding times a reindexed blocked matrix `K`:
they vanish unless every non-data wire of the output configuration is in state zero, and are
then the entries of `K` at the data-wire configuration. -/
private theorem basisInclusion_mul_reindex_apply
    (K : Matrix (Config (BlkQ M q d)) (Config (BlkQ M q d)) ℂ) (y : Config (QWire M q d))
    (x : Config (QSite M q d)) :
    (basisInclusion (portEmb M q d) *
        reindex (blockConfigEquiv Fin.divNat (QSite M q d))
          (blockConfigEquiv Fin.divNat (QSite M q d)) K) y x =
      if ∀ w : Fin (M * q) × Fin (2 * q + 1), w.2 ≠ 0 → y w = 0 then
        K ((blockConfigEquiv Fin.divNat (QSite M q d)).symm (fun s ↦ y (s, 0)))
          ((blockConfigEquiv Fin.divNat (QSite M q d)).symm x) else 0 := by
  by_cases hy : ∀ w : Fin (M * q) × Fin (2 * q + 1), w.2 ≠ 0 → y w = 0
  · rw [ite_eq_left hy]
    have hy_eq : y = portEmb M q d (fun s ↦ y (s, 0)) := funext fun w ↦ by
      rw [portEmb_apply]
      split_ifs with h0
      · exact congrArg y (Prod.ext rfl h0)
      · exact hy w h0
    conv_lhs => rw [hy_eq]
    rw [basisInclusion_mul_apply_self]; rfl
  · rw [ite_eq_right hy, basisInclusion_mul_apply_of_notMem _ _ fun ⟨u, hu⟩ ↦
      hy fun w hw ↦ by rw [← hu, portEmb_apply, ite_eq_right hw]]

/-- At `q = 1`, a port layer `L'` whose unique Kraus operator intertwines the basis inclusion of
the port embedding with the reindexed unique Kraus operator of the blocked layer `L` implements
the channel of `L` on the port encoding. -/
private theorem map_ofLayer_comp_encode_of_kraus_mul
    (L : Layer (Geometry.ring M) KrausGate (BlkQ M 1 d) (BlkQ M 1 d))
    (L' : Layer (Geometry.portRing (M * 1) (2 * 1 + 1)) KrausGate (QWire M 1 d) (QWire M 1 d))
    (uL : Unique ((Circuit.ofLayer L).krausFamily KrausGate.ev).Index)
    (uL' : Unique ((Circuit.ofLayer L').krausFamily KrausGate.ev).Index)
    (hK : L'.kraus KrausGate.ev uL'.default.1 * basisInclusion (portEmb M 1 d) =
      basisInclusion (portEmb M 1 d) *
        reindex (blockConfigEquiv Fin.divNat (QSite M 1 d))
          (blockConfigEquiv Fin.divNat (QSite M 1 d)) (L.kraus KrausGate.ev uL.default.1)) :
    (Circuit.ofLayer L').map KrausGate.ev ∘ₗ
          ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst
            (Qudits (Fin (M * 1) × Fin (2 * 1 + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring (M * 1))
            (portWireEmbedding (M * 1) 1 d)).map KrausGate.ev) =
        ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst
            (Qudits (Fin (M * 1) × Fin (2 * 1 + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring (M * 1))
            (portWireEmbedding (M * 1) 1 d)).map KrausGate.ev) ∘ₗ
          ((reindexAlgEquiv ℂ ℂ
              (blockConfigEquiv Fin.divNat (Qudits (Fin (M * 1)) d))).toLinearMap ∘ₗ
            (Circuit.ofLayer L).map KrausGate.ev ∘ₗ
            (reindexAlgEquiv ℂ ℂ
              (blockConfigEquiv Fin.divNat (Qudits (Fin (M * 1)) d)).symm).toLinearMap) := by
  refine LinearMap.ext fun ρ ↦ ?_
  let _ : Unique (Circuit.ofLayer L').Index := uL'
  let _ : Unique (Circuit.ofLayer L).Index := uL
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  rw [reindex_map_encodeCircuit, reindex_map_encodeCircuit]
  simp only [Circuit.map, KrausFamily.map_apply, Fintype.sum_unique, Circuit.krausFamily,
    Circuit.kraus_ofLayer]
  let eR := reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat (QSite M 1 d))
  have hre : eR (L.kraus KrausGate.ev uL.default.1 * eR.symm ρ *
        (L.kraus KrausGate.ev uL.default.1)ᴴ) =
      eR (L.kraus KrausGate.ev uL.default.1) * ρ * (eR (L.kraus KrausGate.ev uL.default.1))ᴴ := by
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]; rfl
  change L'.kraus KrausGate.ev uL'.default.1 *
      (basisInclusion (portEmb M 1 d) * ρ * (basisInclusion (portEmb M 1 d))ᴴ) *
      (L'.kraus KrausGate.ev uL'.default.1)ᴴ =
    basisInclusion (portEmb M 1 d) *
      eR (L.kraus KrausGate.ev uL.default.1 * eR.symm ρ * (L.kraus KrausGate.ev uL.default.1)ᴴ) *
      (basisInclusion (portEmb M 1 d))ᴴ
  rw [hre, show L'.kraus KrausGate.ev uL'.default.1 * (basisInclusion (portEmb M 1 d) * ρ *
        (basisInclusion (portEmb M 1 d))ᴴ) * (L'.kraus KrausGate.ev uL'.default.1)ᴴ =
      (L'.kraus KrausGate.ev uL'.default.1 * basisInclusion (portEmb M 1 d)) * ρ *
      (L'.kraus KrausGate.ev uL'.default.1 * basisInclusion (portEmb M 1 d))ᴴ by
        simp only [conjTranspose_mul, Matrix.mul_assoc], hK]
  simp only [eR, coe_reindexAlgEquiv, conjTranspose_mul, Matrix.mul_assoc]

/-- **Direct `q = 1` compilation of a unitary two-block layer on the physical-port ring.**
At `q = 1`, each two-block unitary gate acts directly on the adjacent port pair `inrCell j`,
giving depth `≤ L.depth ≤ 1 < 2` and port gate count `≤ L.cells.card`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289; Prop. 2, p. 8). -/
theorem exists_unblock_portRing_twoBlock_unitary_one (hM : 2 ≤ M)
    (L : Layer (Geometry.ring M) KrausGate
      (blockSystem Fin.divNat (Qudits (Fin (M * 1)) d))
      (blockSystem Fin.divNat (Qudits (Fin (M * 1)) d)))
    (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary) :
    ∃ c : Circuit (Geometry.portRing (M * 1) (2 * 1 + 1)) KrausGate
        (Qudits (Fin (M * 1) × Fin (2 * 1 + 1)) d) (Qudits (Fin (M * 1) × Fin (2 * 1 + 1)) d),
      c.IsUnbranched ∧ c.Forall KrausGate.ev KrausFamily.IsUnitary ∧
      c.IsDimBounded Finset.univ d ∧ c.depth ≤ L.depth ∧ c.gateCount ≤ L.cells.card ∧
      (∀ D, IsUnitaryDilation (Geometry.portRing (M * 1) (2 * 1 + 1)) D d L.depth
        (c.map KrausGate.ev)) ∧
      c.map KrausGate.ev ∘ₗ
          ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst
            (Qudits (Fin (M * 1) × Fin (2 * 1 + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring (M * 1))
            (portWireEmbedding (M * 1) 1 d)).map KrausGate.ev) =
        ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Prod.fst
            (Qudits (Fin (M * 1) × Fin (2 * 1 + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring (M * 1))
            (portWireEmbedding (M * 1) 1 d)).map KrausGate.ev) ∘ₗ
          ((reindexAlgEquiv ℂ ℂ
              (blockConfigEquiv Fin.divNat (Qudits (Fin (M * 1)) d))).toLinearMap ∘ₗ
            (Circuit.ofLayer L).map KrausGate.ev ∘ₗ
            (reindexAlgEquiv ℂ ℂ
              (blockConfigEquiv Fin.divNat (Qudits (Fin (M * 1)) d)).symm).toLinearMap) := by
  let eM : Fin M ≃ Fin (M * 1) := finCongr (mul_one M).symm
  have heM_div (s : Fin (M * 1)) : Fin.divNat s = eM.symm s := Fin.ext (Nat.div_one s.val)
  have heM_rot (j : Fin M) : finRotate (M * 1) (eM j) = eM (finRotate M j) := by
    have : NeZero M := ⟨by omega⟩; have : NeZero (M * 1) := ⟨by omega⟩
    rw [finRotate_apply, finRotate_apply]; apply Fin.ext
    change (j.val + 1 % (M * 1)) % (M * 1) = (j.val + 1 % M) % M; simp
  let embC : Fin M ↪ (Geometry.portRing (M * 1) (2 * 1 + 1)).Cell :=
    eM.toEmbedding.trans (inrCell (q := 1))
  let portCells := L.cells.map embC
  have hmem_iff (b : Fin M) (w : Fin (M * 1) × Fin (2 * 1 + 1)) :
      w ∈ (Geometry.portRing (M * 1) (2 * 1 + 1)).cell (embC b) ↔
        w.2 = 0 ∧ eM.symm w.1 ∈ (Geometry.ring M).cell b := by
    change w ∈ (Geometry.portRing (M * 1) (2 * 1 + 1)).cell (inrCell (q := 1) (eM b)) ↔ _
    rw [mem_cell_inrCell, heM_rot]
    exact ⟨fun h ↦ h.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h]),
      fun ⟨hw2, hw1⟩ ↦ (Finset.mem_insert.mp hw1).elim
        (fun h1 ↦ Or.inl (Prod.ext (eM.symm_apply_eq.mp h1) hw2))
        (fun h1 ↦ Or.inr (Prod.ext (eM.symm_apply_eq.mp (Finset.mem_singleton.mp h1)) hw2))⟩
  have hport_dis : (portCells : Set (Geometry.portRing (M * 1) (2 * 1 + 1)).Cell).PairwiseDisjoint
      (Geometry.portRing (M * 1) (2 * 1 + 1)).cell := fun _ h₁ _ h₂ hne ↦ by
    obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h₁)
    obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h₂)
    exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ Finset.disjoint_left.mp
      (L.pairwiseDisjoint hb₁ hb₂ fun h ↦ hne (h ▸ rfl))
      ((hmem_iff b₁ w).mp hw₁).2 ((hmem_iff b₂ w).mp hw₂).2
  let fibEquiv (j : Fin M) : BlkQ M 1 d j ≃ Fin d :=
    blockFiberEquiv Fin.divNat (fun s ↦ by rw [heM_div, eM.symm_apply_eq]) (QSite M 1 d)
  have hemb_elim (b : Fin M) : eM.symm (Sum.elim id id (embC b)) = b := by
    change eM.symm (eM b) = b; exact eM.symm_apply_apply b
  let eC : L.cells ≃ portCells :=
    ⟨fun b ↦ ⟨embC b.val, Finset.mem_map_of_mem _ b.property⟩,
     fun c₀ ↦ ⟨eM.symm (Sum.elim id id c₀.val), by
       obtain ⟨b, hb, hcb⟩ := Finset.mem_map.mp c₀.property
       rw [← hcb, hemb_elim]; exact hb⟩,
     fun b ↦ Subtype.ext (hemb_elim b.val),
     fun c₀ ↦ Subtype.ext <| by
       dsimp only; obtain ⟨b, -, hcb⟩ := Finset.mem_map.mp c₀.property; rw [← hcb, hemb_elim]⟩
  have heC_eq (c₀ : portCells) : embC (eC.symm c₀).val = c₀.val :=
    congrArg Subtype.val (eC.apply_symm_apply c₀)
  let cellEquiv (c₀ : portCells) :
      RegionConfig (QWire M 1 d) ((Geometry.portRing (M * 1) (2 * 1 + 1)).cell c₀.val) ≃
        RegionConfig (BlkQ M 1 d) ((Geometry.ring M).cell (eC.symm c₀).val) :=
    ⟨fun u j s ↦ u ⟨(s.val, 0), by
      rw [← heC_eq c₀, hmem_iff]
      exact ⟨rfl, by
        rw [← heM_div, (mem_blockPreimage_singleton _).mp s.property]; exact j.property⟩⟩,
     fun z w ↦ z ⟨eM.symm w.val.1,
        ((hmem_iff (eC.symm c₀).val w.val).mp (by rw [heC_eq]; exact w.property)).2⟩
       ⟨w.val.1, (mem_blockPreimage_singleton _).mpr (heM_div w.val.1)⟩,
     fun u ↦ funext fun ⟨w, hw⟩ ↦ congrArg u (Subtype.ext (Prod.ext rfl
       ((hmem_iff (eC.symm c₀).val w).mp (by rw [heC_eq]; exact hw)).1.symm)),
     fun z ↦ funext fun j ↦ funext fun s ↦ by
       have key : ∀ j' (hj' : j' ∈ (Geometry.ring M).cell (eC.symm c₀).val) (_ : j' = j.val)
           (hs' : s.val ∈ blockPreimage Fin.divNat {j'}), z ⟨j', hj'⟩ ⟨s.val, hs'⟩ = z j s := by
         rintro _ _ rfl _; rfl
       exact key _ _ ((heM_div s.val).symm.trans ((mem_blockPreimage_singleton _).mp s.property)) _⟩
  have hfree_iff (w : Fin (M * 1) × Fin (2 * 1 + 1)) :
      w ∉ portCells.biUnion (Geometry.portRing (M * 1) (2 * 1 + 1)).cell ↔
        w.2 ≠ 0 ∨ eM.symm w.1 ∉ L.cells.biUnion (Geometry.ring M).cell := by
    simp only [portCells, Finset.mem_biUnion, Finset.mem_map, not_exists, not_and]
    exact ⟨fun h ↦ if hw2 : w.2 = 0 then Or.inr fun b hb hbw ↦
        h (embC b) ⟨b, hb, rfl⟩ ((hmem_iff b w).mpr ⟨hw2, hbw⟩) else Or.inl hw2,
      fun h _ ⟨b, hb, hcb⟩ hw ↦ by
        subst hcb
        exact h.elim (fun h0 ↦ h0 ((hmem_iff b w).mp hw).1)
          (fun hf ↦ hf b hb ((hmem_iff b w).mp hw).2)⟩
  let L' : Layer (Geometry.portRing (M * 1) (2 * 1 + 1)) KrausGate (QWire M 1 d) (QWire M 1 d) :=
    ⟨portCells, hport_dis, fun c₀ ↦ (L.gate (eC.symm c₀)).reindex (cellEquiv c₀) (cellEquiv c₀),
     fun w ↦ if h0 : w.val.2 = 0 then
        (L.onsite ⟨eM.symm w.val.1,
          ((hfree_iff w.val).mp w.property).resolve_left (not_not.mpr h0)⟩).reindex
          (fibEquiv _).symm (fibEquiv _).symm
      else KrausFamily.single 1⟩
  have hL'_U : L'.Forall KrausGate.ev KrausFamily.IsUnitary :=
    ⟨fun c₀ ↦ (hL.1 _).reindex _ _, fun w ↦ by
      dsimp only [L']; split_ifs
      · exact (hL.2 _).reindex _ _
      · exact KrausFamily.isUnitary_single (one_mem _)⟩
  have hL'_dep : L'.depth = L.depth := by
    rw [Layer.depth, Layer.depth, Finset.filter_true_of_mem fun _ _ ↦ Geometry.ring_cost_pos _,
      Finset.filter_true_of_mem fun c₀ hc₀ ↦ by
        obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hc₀; exact Nat.one_pos]
    exact if_congr Finset.map_nonempty rfl rfl
  have hL'_gc : L'.gateCount = L.cells.card := by
    rw [Layer.gateCount_eq_sum]; simp [L', portCells, embC, inrCell, Geometry.portRing]
  let c := Circuit.ofLayer L'
  have hcU : c.Forall KrausGate.ev KrausFamily.IsUnitary := ⟨hL'_U, fun _ ↦ trivial⟩
  have hcdim : c.IsDimBounded Finset.univ d :=
    Circuit.isDimBounded_ofLayer L' (fun s _ ↦ card_qudits_port (q := 1) s)
      (fun s _ ↦ card_qudits_port (q := 1) s)
  refine ⟨c, Circuit.isUnbranched_ofLayer L', hcU, hcdim,
    (Circuit.depth_ofLayer L').trans_le hL'_dep.le, (gateCount_ofLayer L').trans_le hL'_gc.le,
    fun D ↦ (Circuit.isUnitaryDilation D c (hcU.mono fun _ h ↦ h.isTP)
      (Circuit.isUnbranched_ofLayer L') (Circuit.isUnitaryOff_of_forall_isUnitary D hcU)
      (hcdim.mono (Finset.subset_univ _) le_rfl)).mono le_rfl
      ((Circuit.depth_ofLayer L').trans_le hL'_dep.le), ?_⟩
  have hLUc : (Circuit.ofLayer L).Forall KrausGate.ev KrausFamily.IsUnitary := ⟨hL, fun _ ↦ trivial⟩
  obtain ⟨uL⟩ := Circuit.nonempty_unique_index KrausGate.ev (hLUc.mono fun _ h ↦ h.1)
  obtain ⟨uL'⟩ := Circuit.nonempty_unique_index KrausGate.ev (hcU.mono fun _ h ↦ h.1)
  have hK : L'.kraus KrausGate.ev uL'.default.1 * basisInclusion (portEmb M 1 d) =
      basisInclusion (portEmb M 1 d) *
        reindex (blockConfigEquiv Fin.divNat (QSite M 1 d))
          (blockConfigEquiv Fin.divNat (QSite M 1 d)) (L.kraus KrausGate.ev uL.default.1) := by
    ext y x; rw [mul_basisInclusion_apply, Layer.kraus_apply]
    rw [basisInclusion_mul_reindex_apply,
      ← Fintype.prod_subtype_mul_prod_subtype (fun w : L'.Free ↦ w.val.2 = 0)]
    have hnp : (∏ w : {w : L'.Free // ¬w.val.2 = 0}, (L'.onsite w.val).op (uL'.default.1.2 w.val)
        (y w.val) (portEmb M 1 d x w.val)) =
        if ∀ w : Fin (M * 1) × Fin (2 * 1 + 1), w.2 ≠ 0 → y w = 0 then 1 else 0 := by
      have ht (w : {w : L'.Free // ¬w.val.2 = 0}) : (L'.onsite w.val).op (uL'.default.1.2 w.val)
          (y w.val) (portEmb M 1 d x w.val) = if y w.val = 0 then 1 else 0 := by
        have hgen : ∀ (K : KrausFamily (Fin d) (Fin d)) (i : K.Index),
            K = KrausFamily.single 1 →
            K.op i (y w.val) (portEmb M 1 d x w.val) = if y w.val = 0 then 1 else 0 := by
          rintro _ i rfl
          simp [KrausFamily.single, Matrix.one_apply, portEmb_apply, ite_eq_right w.property]
        exact hgen (L'.onsite w.val) _ (dite_eq_right w.property)
      simp_rw [ht]; by_cases hy : ∀ w : Fin (M * 1) × Fin (2 * 1 + 1), w.2 ≠ 0 → y w = 0
      · rw [ite_eq_left hy]
        exact Finset.prod_eq_one fun w _ ↦ ite_eq_left (hy w.val.val w.property)
      · rw [ite_eq_right hy]; push Not at hy; obtain ⟨w, hw0, hwne⟩ := hy
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨⟨w, (hfree_iff w).mpr (Or.inl hw0)⟩, hw0⟩)
          (ite_eq_right hwne)
    rw [hnp]; by_cases hy : ∀ w : Fin (M * 1) × Fin (2 * 1 + 1), w.2 ≠ 0 → y w = 0
    · rw [ite_eq_left hy, ite_eq_left hy, mul_one (M := ℂ), Layer.kraus_apply]; congr 1
      · refine (Fintype.prod_equiv eC _ _ fun b ↦ ?_).symm
        have h1 : cellEquiv (eC b) (fun v ↦ y v.val) =
            fun v : (Geometry.ring M).cell (eC.symm (eC b)).val ↦
              (blockConfigEquiv Fin.divNat (QSite M 1 d)).symm (fun s ↦ y (s, 0)) v.val := rfl
        have h2 : cellEquiv (eC b) (fun v ↦ portEmb M 1 d x v.val) =
            fun v : (Geometry.ring M).cell (eC.symm (eC b)).val ↦
              (blockConfigEquiv Fin.divNat (QSite M 1 d)).symm x v.val := rfl
        change (L.gate b).op _ _ _ = (L.gate (eC.symm (eC b))).op _
          (cellEquiv (eC b) fun v ↦ y v.val) (cellEquiv (eC b) fun v ↦ portEmb M 1 d x v.val)
        rw [h1, h2]
        have hgen : ∀ (b' : L.cells) (_ : b' = b)
            (i₁ : (L.gate b').Index) (i₂ : (L.gate b).Index),
            (L.gate b).op i₂
              (fun v : (Geometry.ring M).cell b.val ↦
                (blockConfigEquiv Fin.divNat (QSite M 1 d)).symm (fun s ↦ y (s, 0)) v.val)
              (fun v : (Geometry.ring M).cell b.val ↦
                (blockConfigEquiv Fin.divNat (QSite M 1 d)).symm x v.val) =
            (L.gate b').op i₁
              (fun v : (Geometry.ring M).cell b'.val ↦
                (blockConfigEquiv Fin.divNat (QSite M 1 d)).symm (fun s ↦ y (s, 0)) v.val)
              (fun v : (Geometry.ring M).cell b'.val ↦
                (blockConfigEquiv Fin.divNat (QSite M 1 d)).symm x v.val) := by
          intro b' hb' i₁ i₂; cases hb'; have : Unique (L.gate b).Index := (hL.1 b).1.some
          rw [Subsingleton.elim i₁ i₂]
        exact hgen (eC.symm (eC b)) (eC.symm_apply_apply b) _ _
      · let eF : L.Free ≃ {w : L'.Free // w.val.2 = 0} :=
          ⟨fun j ↦ ⟨⟨(eM j.val, 0), (hfree_iff _).mpr (Or.inr (by simpa using j.property))⟩, rfl⟩,
           fun w ↦ ⟨eM.symm w.val.val.1, ((hfree_iff w.val.val).mp w.val.property).resolve_left
             (not_not.mpr w.property)⟩,
           fun j ↦ Subtype.ext (eM.symm_apply_apply j.val),
           fun w ↦ Subtype.ext (Subtype.ext (Prod.ext (eM.apply_symm_apply _) w.property.symm))⟩
        refine (Fintype.prod_equiv eF _ _ fun j ↦ ?_).symm
        have hfib (u : Config (QSite M 1 d)) : (fibEquiv j.val).symm (u (eM j.val)) =
            (blockConfigEquiv Fin.divNat (QSite M 1 d)).symm u j.val := funext fun ⟨s, hs⟩ ↦ by
          obtain rfl : s = eM j.val := eM.symm_apply_eq.mp ((heM_div s).symm.trans
            ((mem_blockPreimage_singleton _).mp hs))
          rfl
        have hgen : ∀ (j' : L.Free) (_ : j = j')
            (i₁ : (L.onsite j').Index) (i₂ : (L.onsite j).Index),
            (L.onsite j).op i₂
              ((blockConfigEquiv Fin.divNat (QSite M 1 d)).symm (fun s ↦ y (s, 0)) j.val)
              ((blockConfigEquiv Fin.divNat (QSite M 1 d)).symm x j.val) =
            (L.onsite j').op i₁ ((fibEquiv j'.val).symm (y (eM j.val, 0)))
              ((fibEquiv j'.val).symm (portEmb M 1 d x (eM j.val, 0))) := by
          rintro _ rfl i₁ i₂; have : Unique (L.onsite j).Index := (hL.2 j).1.some
          rw [Subsingleton.elim i₁ i₂, portEmb_apply, ite_eq_left rfl, hfib x,
            hfib (fun s ↦ y (s, 0))]
        exact hgen ⟨eM.symm (eM j.val), _⟩ (Subtype.ext (eM.symm_apply_apply j.val).symm) _ _
    · rw [ite_eq_right hy, ite_eq_right hy, mul_zero, mul_zero]
  exact map_ofLayer_comp_encode_of_kraus_mul L L' uL uL' hK

end SingleGate

end QuantumCircuit
