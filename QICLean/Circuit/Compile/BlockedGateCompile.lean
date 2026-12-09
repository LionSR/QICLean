/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Circuit.Compile.PortCode
import QICLean.Circuit.Core.Coarsen
import QICLean.Circuit.Geometry.Ring

/-!
# Compiling blocked ring gates and protocols back to the original ring

Reverse compilation of `Geometry.ringBlocking` (`Fin.divNat`) for `2 ≤ M` and `1 ≤ q`: one- and
two-block gates compile to `Geometry.ring (M * q)` in depth `≤ 2 * q - 1 < 2 * q ^ 2` and gate
count `≤ 4 * q - 3 < 2 * q ^ 2` (preserving unitarity and any local dimension bound `B`), layers
compile in depth `≤ 2 * (q - 1) + L.depth`, depth-`T` protocols compile in depth
`≤ max (2 * (q - 1)) (q * T + (q - 1))` preserving `B`, and bounded blocked protocols compile to
unitary dilations on `Geometry.portRing (M * q) (2 * k + 1)`
(Piroli, Styliaris and Cirac, arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289).
-/

open Matrix ManyBody
open scoped Kronecker

namespace QuantumCircuit

/-! ### Arithmetic bounds -/

/-- For `q ≥ 1`, `2 * q - 1 < 2 * q ^ 2`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem two_mul_sub_one_lt_two_mul_sq {q : ℕ} (hq : 1 ≤ q) : 2 * q - 1 < 2 * q ^ 2 := by
  zify [show 1 ≤ 2 * q by omega]; nlinarith

/-- For `q ≥ 1`, `4 * q - 3 < 2 * q ^ 2`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem four_mul_sub_three_lt_two_mul_sq {q : ℕ} (hq : 1 ≤ q) : 4 * q - 3 < 2 * q ^ 2 := by
  zify [show 3 ≤ 4 * q by omega]; nlinarith [sq_nonneg ((q : ℤ) - 1)]

/-- For `q ≥ 1` and `T ≥ 1`, `max (2 * (q - 1)) (q * T + (q - 1)) = q * T + (q - 1)` is at most
`(2 * q - 1) * T < 2 * q ^ 2 * T`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem unblock_ring_depth_le_and_lt {q T : ℕ} (hq : 1 ≤ q) (hT : 1 ≤ T) :
    max (2 * (q - 1)) (q * T + (q - 1)) = q * T + (q - 1) ∧
    q * T + (q - 1) ≤ (2 * q - 1) * T ∧ (2 * q - 1) * T < 2 * q ^ 2 * T := by
  have := Nat.le_mul_of_pos_right q hT; have := Nat.mul_le_mul_left (q - 1) hT
  have : (2 * q - 1) * T = q * T + (q - 1) * T := by rw [← Nat.add_mul]; congr 1; omega
  exact ⟨max_eq_right (by omega), by omega,
    Nat.mul_lt_mul_of_pos_right (two_mul_sub_one_lt_two_mul_sq hq) hT⟩

/-! ### Local-bijection and reblocking circuits -/
section Reblock
private abbrev AllInBound {ι : Type} (W : ι → Type) (B : ℕ) : Prop :=
  ∀ i, 0 < Nat.card (W i) ∧ Nat.card (W i) ≤ B
private abbrev reindexMap {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ := (reindexAlgEquiv ℂ ℂ e).toLinearMap
variable {S : Type} [DecidableEq S]
private theorem reindex_comp {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype γ] [DecidableEq γ] (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    reindexMap e₂ ∘ₗ reindexMap e₁ = reindexMap (e₁.trans e₂) :=
  LinearMap.ext fun _ ↦ by ext _ _; simp [reindex_apply]
private theorem card_blockSystem_le_of_subset {V : Type} [Fintype V] {W : V → Type}
    [∀ v, Finite (W v)] (hW : ∀ v, 0 < Nat.card (W v)) (f : V → S) (s : S) {R : Finset V}
    (hsub : blockPreimage f {s} ⊆ R) : 0 < Nat.card (blockSystem f W s) ∧
      Nat.card (blockSystem f W s) ≤ Nat.card (RegionConfig W R) := by
  classical
  let _ : ∀ v, Fintype (W v) := fun v ↦ Fintype.ofFinite (W v)
  have hp (v : V) : 0 < Fintype.card (W v) := by rw [← Nat.card_eq_fintype_card]; exact hW v
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi,
    Finset.prod_coe_sort (blockPreimage f {s}) (fun v ↦ Fintype.card (W v)),
    Finset.prod_coe_sort R (fun v ↦ Fintype.card (W v))]
  exact ⟨Finset.prod_pos fun v _ ↦ hp v,
    Finset.prod_le_prod_of_subset_of_one_le hsub fun v _ _ ↦ hp v⟩
private theorem card_blockSystem_of_injective {V : Type} [Fintype V] {W : V → Type}
    [∀ v, Finite (W v)] {B : ℕ} (hB1 : 1 ≤ B) (hW : AllInBound W B) {f : V → S}
    (hf : Function.Injective f) : AllInBound (blockSystem f W) B := fun s ↦ by
  classical
  by_cases h : ∃ v, f v = s
  · obtain ⟨v, rfl⟩ := h
    rw [Nat.card_congr (blockFiberEquiv f (fun _ ↦ ⟨fun h ↦ hf h, (· ▸ rfl)⟩) W)]; exact hW v
  · push Not at h
    have : IsEmpty {u // u ∈ blockPreimage f {s}} :=
      ⟨fun u ↦ h u.val ((mem_blockPreimage_singleton f).mp u.property)⟩
    have : Unique (blockSystem f W s) := Pi.uniqueOfIsEmpty _
    rw [Nat.card_unique]; exact ⟨Nat.one_pos, hB1⟩
variable [Fintype S] {Γ : Geometry S}
private theorem gateCount_ofLayer {X Y : S → Type} [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (L : Layer Γ KrausGate X Y) : (Circuit.ofLayer L).gateCount = L.gateCount :=
  (congrArg (L.gateCount + ·) ((Finset.sup_eq_bot_iff _ _).mpr fun _ _ ↦ rfl)).trans (add_zero _)
private structure UnitaryCirc (Γ : Geometry S) (X Y : S → Type) [∀ s, Fintype (X s)]
    [∀ s, DecidableEq (X s)] [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (d g : ℕ) (P : ℕ → Prop) (φ : Config X ≃ Config Y) where
  c : Circuit Γ KrausGate X Y
  unbranched : c.IsUnbranched
  unitary : c.Forall KrausGate.ev KrausFamily.IsUnitary
  depth_le : c.depth ≤ d
  gateCount_le : c.gateCount ≤ g
  dimBounded : ∀ B, P B → c.IsDimBounded Finset.univ B
  map_eq : c.map KrausGate.ev = reindexMap φ
private def UnitaryCirc.done (X : S → Type) [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    {g : ℕ} {φ : Config X ≃ Config X} (hφ : φ = Equiv.refl _) :
    UnitaryCirc Γ X X 0 g (AllInBound X) φ :=
  ⟨Circuit.done _, trivial, trivial, le_rfl, Nat.zero_le _, fun _ hB s _ ↦ hB s,
    by subst hφ; rw [Circuit.map_done]; refine LinearMap.ext fun _ ↦ ?_; ext _ _; simp⟩
variable {X Y Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Y s)]
  [∀ s, DecidableEq (Y s)] [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
private def UnitaryCirc.comp {d₁ g₁ d₂ g₂ : ℕ} {P₁ P₂ : ℕ → Prop} {φ₁ : Config X ≃ Config Y}
    {φ₂ : Config Y ≃ Config Z} (r₁ : UnitaryCirc Γ X Y d₁ g₁ P₁ φ₁)
    (r₂ : UnitaryCirc Γ Y Z d₂ g₂ P₂ φ₂) :
    UnitaryCirc Γ X Z (d₁ + d₂) (g₁ + g₂) (fun B ↦ P₁ B ∧ P₂ B) (φ₁.trans φ₂) :=
  ⟨r₁.c.comp r₂.c, r₁.unbranched.comp r₂.unbranched, r₁.unitary.comp KrausGate.ev r₂.unitary,
    (Circuit.depth_comp _ _).trans (Nat.add_le_add r₁.depth_le r₂.depth_le),
    (Circuit.gateCount_comp _ _).trans (Nat.add_le_add r₁.gateCount_le r₂.gateCount_le),
    fun B h ↦ (r₁.dimBounded B h.1).comp (r₂.dimBounded B h.2),
    by rw [Circuit.map_comp, r₁.map_eq, r₂.map_eq, reindex_comp]⟩
private def UnitaryCirc.weaken {d d' g g' : ℕ} {P P' : ℕ → Prop} {φ φ' : Config X ≃ Config Y}
    (r : UnitaryCirc Γ X Y d g P φ) (hd : d ≤ d') (hg : g ≤ g') (hP : ∀ B, P' B → P B)
    (hφ : φ = φ') : UnitaryCirc Γ X Y d' g' P' φ' :=
  ⟨r.c, r.unbranched, r.unitary, r.depth_le.trans hd, r.gateCount_le.trans hg,
    fun B h ↦ r.dimBounded B (hP B h), hφ ▸ r.map_eq⟩
private noncomputable def relabelCirc (e : ∀ s, X s ≃ Y s) (φ : Config X ≃ Config Y)
    (hφ : ∀ x s, φ x s = e s (x s)) : UnitaryCirc Γ X Y 0 0 (AllInBound X) φ :=
  ⟨relabelCircuit Γ e, isUnbranched_relabelCircuit e, forall_isUnitary_relabelCircuit e,
    (depth_relabelCircuit e).le, by simp [relabelCircuit, encodeCircuit, gateCount_ofLayer,
      Layer.gateCount_eq_sum, Layer.ofOnsite],
    fun _ hB ↦ isDimBounded_relabelCircuit e fun s _ ↦ hB s, LinearMap.ext fun ρ ↦ by
      have hs (z : Config Y) (s : S) : (e s).symm (z s) = φ.symm z s := (e s).injective (by
        rw [Equiv.apply_symm_apply, ← hφ, Equiv.apply_symm_apply])
      ext y y'; simp [map_relabelCircuit_apply, reindex_apply, hs]⟩
variable {V : Type} [Fintype V] [DecidableEq V]
private abbrev ReblockCirc (Γ : Geometry S) (W : V → Type) [∀ v, Fintype (W v)]
    [∀ v, DecidableEq (W v)] (f₁ f₂ : V → S) (d g : ℕ) (P : ℕ → Prop) :=
  UnitaryCirc Γ (blockSystem f₁ W) (blockSystem f₂ W) d g P
    ((blockConfigEquiv f₁ W).trans (blockConfigEquiv f₂ W).symm)
private noncomputable def reblockLayerCirc (W : V → Type) [∀ v, Fintype (W v)]
    [∀ v, DecidableEq (W v)] (f₁ f₂ : V → S) (cells : Finset Γ.Cell)
    (hdis : (cells : Set Γ.Cell).PairwiseDisjoint Γ.cell)
    (hmove : ∀ v, f₁ v = f₂ v ∨ ∃ c ∈ cells, f₁ v ∈ Γ.cell c ∧ f₂ v ∈ Γ.cell c) :
    ReblockCirc Γ W f₁ f₂ 1 (∑ c ∈ cells, Γ.cost c)
      (fun B ↦ AllInBound (blockSystem f₁ W) B ∧ AllInBound (blockSystem f₂ W) B) := by
  have hc (c) (hc : c ∈ cells) : blockPreimage f₁ (Γ.cell c) = blockPreimage f₂ (Γ.cell c) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hmove v).elim (fun h ↦ by rw [h]) fun ⟨c', hc', h1, h2⟩ ↦
      ⟨fun h ↦ hdis.elim_finset hc' hc _ h1 h ▸ h2, fun h ↦ hdis.elim_finset hc' hc _ h2 h ▸ h1⟩
  have hf (s) (hs : s ∉ cells.biUnion Γ.cell) : blockPreimage f₁ {s} = blockPreimage f₂ {s} := by
    ext v; simp only [mem_blockPreimage_singleton]
    exact (hmove v).elim (fun h ↦ by rw [h]) fun ⟨c, hc, h1, h2⟩ ↦
      ⟨fun h ↦ (hs (Finset.mem_biUnion.mpr ⟨c, hc, h ▸ h1⟩)).elim,
        fun h ↦ (hs (Finset.mem_biUnion.mpr ⟨c, hc, h ▸ h2⟩)).elim⟩
  let eb (b : cells) :
      RegionConfig (blockSystem f₁ W) (Γ.cell b) ≃ RegionConfig (blockSystem f₂ W) (Γ.cell b) :=
    (blockRegionConfigEquiv f₁ W (Γ.cell b)).trans ((Equiv.piCongrLeft' _
      (Equiv.subtypeEquivRight fun _ ↦ by rw [hc b.val b.property])).trans
      (blockRegionConfigEquiv f₂ W (Γ.cell b)).symm)
  let es (s : {s // s ∉ cells.biUnion Γ.cell}) : blockSystem f₁ W s.val ≃ blockSystem f₂ W s.val :=
    Equiv.piCongrLeft' _ (Equiv.subtypeEquivRight fun _ ↦ by rw [hf s.val s.property])
  let φ := (blockConfigEquiv f₁ W).trans (blockConfigEquiv f₂ W).symm
  have hφs (s : {s // s ∉ cells.biUnion Γ.cell}) (σ) : φ σ s = es s (σ s) := funext fun ⟨w, hw⟩ ↦ by
    have key : ∀ t, f₁ w = t → ∀ p, σ (f₁ w) ⟨w, by simp⟩ = σ t ⟨w, p⟩ := by rintro _ rfl _; rfl
    exact key s.val ((mem_blockPreimage_singleton f₁).mp ((hf s.val s.property).symm ▸ hw)) _
  let L : Layer Γ KrausGate (blockSystem f₁ W) (blockSystem f₂ W) := ⟨cells, hdis,
    fun b ↦ KrausFamily.embed (eb b).toEmbedding, fun s ↦ KrausFamily.embed (es s).toEmbedding⟩
  refine ⟨Circuit.ofLayer L, Circuit.isUnbranched_ofLayer L,
    ⟨⟨fun b ↦ (KrausFamily.isUnitary_single (one_mem _)).reindex (eb b) (Equiv.refl _),
      fun s ↦ (KrausFamily.isUnitary_single (one_mem _)).reindex (es s) (Equiv.refl _)⟩,
      fun _ ↦ trivial⟩, (Circuit.depth_ofLayer L).trans_le (Layer.depth_le_one L),
    by rw [gateCount_ofLayer, Layer.gateCount_eq_sum],
    fun B h ↦ Circuit.isDimBounded_ofLayer L (fun s _ ↦ h.1 s) (fun s _ ↦ h.2 s), ?_⟩
  let u : Unique L.Index := ⟨⟨(fun _ ↦ (), fun _ ↦ ())⟩, fun _ ↦ Prod.ext rfl rfl⟩
  have hk : L.kraus KrausGate.ev u.default = basisInclusion φ.toEmbedding := by
    ext y x; rw [Layer.kraus_apply]
    simp only [L, KrausGate.ev, KrausFamily.embed, KrausFamily.single, basisInclusion,
      submatrix_apply, id, Matrix.one_apply, Equiv.coe_toEmbedding]
    by_cases h : y = φ x
    · rw [ite_eq_left h, Fintype.prod_eq_one _ fun b ↦ ite_eq_left (funext fun _ ↦ by rw [h]; rfl),
        Fintype.prod_eq_one _ fun s ↦ ite_eq_left (by rw [h, hφs s x]), one_mul]
    · rw [ite_eq_right h]; obtain ⟨v, hv⟩ := Function.ne_iff.mp h
      by_cases hm : v ∈ cells.biUnion Γ.cell
      · obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp hm
        rw [Finset.prod_eq_zero (Finset.mem_univ (⟨b, hb⟩ : L.cells))
          (ite_eq_right fun he ↦ hv (congrFun he ⟨v, hvb⟩)), zero_mul]
      · rw [Finset.prod_eq_zero (Finset.mem_univ (⟨v, hm⟩ : L.Free))
          (ite_eq_right fun he ↦ hv (he.trans (hφs ⟨v, hm⟩ x).symm)), mul_zero]
  refine LinearMap.ext fun ρ ↦ ?_
  rw [Circuit.map_ofLayer, KrausFamily.map_apply, reindexMap, AlgEquiv.toLinearMap_apply,
    reindexAlgEquiv_eq_basisInclusion_mul]
  change ∑ i : L.Index, L.kraus KrausGate.ev i * ρ * (L.kraus KrausGate.ev i)ᴴ = _
  rw [Finset.sum_eq_single u.default (fun i _ hi ↦ absurd (u.uniq i) hi) (by simp), hk]
private noncomputable def reblockChainPair (W : V → Type) [∀ v, Fintype (W v)]
    [∀ v, DecidableEq (W v)] (f : ℕ → V → S) (K : ℕ) :
    ∀ n : ℕ, (∀ t < n, ∃ cells : Finset Γ.Cell, (cells : Set Γ.Cell).PairwiseDisjoint Γ.cell ∧
      (∑ c ∈ cells, Γ.cost c) ≤ K ∧
      ∀ v, f t v = f (t + 1) v ∨ ∃ c ∈ cells, f t v ∈ Γ.cell c ∧ f (t + 1) v ∈ Γ.cell c) →
      ReblockCirc Γ W (f 0) (f n) n (n * K) (fun B ↦ ∀ t ≤ n, AllInBound (blockSystem (f t) W) B) ×
      ReblockCirc Γ W (f n) (f 0) n (n * K) (fun B ↦ ∀ t ≤ n, AllInBound (blockSystem (f t) W) B)
  | 0, _ => let d := (UnitaryCirc.done (Γ := Γ) (blockSystem (f 0) W) (g := 0 * K)
      (Equiv.self_trans_symm _)).weaken le_rfl le_rfl (fun _ hB ↦ hB 0 le_rfl) rfl; (d, d)
  | n + 1, hs =>
    let (fwd, bwd) := reblockChainPair W f K n fun t ht ↦ hs t (by omega)
    let h := hs n (Nat.lt_succ_self n); let hm := h.choose_spec.2.2
    let rF := reblockLayerCirc W (f n) (f (n + 1)) h.choose h.choose_spec.1 hm
    let rB := reblockLayerCirc W (f (n + 1)) (f n) h.choose h.choose_spec.1 fun v ↦
      (hm v).imp Eq.symm fun ⟨c, hc, h1, h2⟩ ↦ ⟨c, hc, h2, h1⟩
    ((fwd.comp rF).weaken le_rfl (by nlinarith [h.choose_spec.2.1]) (fun _ b ↦
      ⟨fun t ht ↦ b t (by omega), b n (by omega), b (n + 1) le_rfl⟩) (Equiv.ext fun _ ↦ by simp),
      (rB.comp bwd).weaken (by omega) (by nlinarith [h.choose_spec.2.1]) (fun _ b ↦
      ⟨⟨b (n + 1) le_rfl, b n (by omega)⟩, fun t ht ↦ b t (by omega)⟩) (Equiv.ext fun _ ↦ by simp))
end Reblock

/-! ### Block-site indexing, gather/scatter, and shuttle circuits -/
section RingRouting
variable {M q : ℕ}
private def blockSite (M q : ℕ) (j : Fin M) (r : Fin q) : Fin (M * q) :=
  ⟨j.val * q + r.val, by nlinarith [j.isLt, r.isLt]⟩
private def flipIdx (q : ℕ) (dir : Bool) (r : ℕ) : ℕ := if dir then r else q - 1 - r
private def flipFin (q : ℕ) (hq : 1 ≤ q) (dir : Bool) (r : ℕ) : Fin q :=
  if dir then ⟨min r (q - 1), by omega⟩ else ⟨q - 1 - min r (q - 1), by omega⟩
private abbrev leftSite (M q : ℕ) (hq : 1 ≤ q) (j : Fin M) := blockSite M q j ⟨0, by omega⟩
private abbrev rightSite (M q : ℕ) (hq : 1 ≤ q) (j : Fin M) := blockSite M q j ⟨q - 1, by omega⟩
private def anchor (M q : ℕ) (hq : 1 ≤ q) (dir : Fin M → Bool) (j : Fin M) : Fin (M * q) :=
  if dir j then rightSite M q hq j else leftSite M q hq j
private def gatherCell (dir : Fin M → Bool) (t : ℕ) (ht : t + 1 < q) (j : Fin M) : Fin (M * q) :=
  blockSite M q j ⟨if dir j then t else q - 2 - t, by split_ifs <;> omega⟩
private def gatherOwner (hq : 1 ≤ q) (A : Finset (Fin M)) (dir : Fin M → Bool) (t : ℕ)
    (u : Fin (M * q)) : Fin (M * q) :=
  if Fin.divNat u ∈ A then blockSite M q (Fin.divNat u) (flipFin q hq (dir (Fin.divNat u))
    (max (flipIdx q (dir (Fin.divNat u)) (u.val % q)) t)) else u
private def shuttlePos (hq : 1 ≤ q) (dir₁ dir₂ : Fin M → Bool) (t : ℕ) (j : Fin M) : Fin (M * q) :=
  if dir₁ j = dir₂ j then anchor M q hq dir₁ j else blockSite M q j (flipFin q hq (dir₂ j) t)
private theorem divNat_blockSite (j : Fin M) (r : Fin q) : Fin.divNat (blockSite M q j r) = j :=
  Fin.ext <| by
    rw [Fin.coe_divNat]; change (j.val * q + r.val) / q = j.val
    rw [mul_comm j.val q, Nat.mul_add_div (Fin.pos r), Nat.div_eq_of_lt r.isLt, add_zero]
private theorem divNat_anchor (hq : 1 ≤ q) (d : Fin M → Bool) (j : Fin M) :
    Fin.divNat (anchor M q hq d j) = j := by unfold anchor; split_ifs <;> exact divNat_blockSite _ _
private theorem anchor_injective (hq : 1 ≤ q) (d : Fin M → Bool) :
    Function.Injective (anchor M q hq d) := fun _ _ h ↦ by
  have := congrArg Fin.divNat h; rwa [divNat_anchor, divNat_anchor] at this
private theorem finRotate_blockSite_of_lt (j : Fin M) {r : ℕ} (hr : r + 1 < q) :
    finRotate (M * q) (blockSite M q j ⟨r, by omega⟩) = blockSite M q j ⟨r + 1, hr⟩ := by
  have hMq : 1 < M * q := by nlinarith [Fin.pos j]
  have : NeZero (M * q) := ⟨by omega⟩; rw [finRotate_apply]; apply Fin.ext
  change (j.val * q + r + 1 % (M * q)) % (M * q) = j.val * q + (r + 1)
  rw [Nat.mod_eq_of_lt hMq, Nat.mod_eq_of_lt (by nlinarith [j.isLt])]; ring
private theorem cell_rightSite (hM : 2 ≤ M) (hq : 1 ≤ q) (j : Fin M) :
    (Geometry.ring (M * q)).cell (rightSite M q hq j) =
      {rightSite M q hq j, leftSite M q hq (finRotate M j)} := by
  have : NeZero M := ⟨by omega⟩; have : NeZero (M * q) := ⟨by nlinarith⟩
  have hrot : finRotate (M * q) (rightSite M q hq j) = leftSite M q hq (finRotate M j) := by
    rw [finRotate_apply, finRotate_apply]; apply Fin.ext
    change (j.val * q + (q - 1) + 1 % (M * q)) % (M * q) = (j.val + 1 % M) % M * q + 0
    rw [Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by nlinarith : 1 < M * q), add_zero,
      show j.val * q + (q - 1) + 1 = (j.val + 1) * q by nlinarith [Nat.sub_add_cancel hq],
      Nat.mul_mod_mul_right]
  change ({rightSite M q hq j, finRotate (M * q) (rightSite M q hq j)} : Finset _) = _; rw [hrot]
private theorem ring_finRotate_ne (hM : 2 ≤ M) (j : Fin M) : j ≠ finRotate M j := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 2 := ⟨M - 2, by omega⟩
  rw [finRotate_apply]; intro h; simpa using congrArg (· - j) h
private theorem ring_finRotate_notMem (hM : 2 ≤ M) {C : Finset (Fin M)}
    (hring : (C : Set (Fin M)).PairwiseDisjoint (Geometry.ring M).cell) :
    ∀ j ∈ C, finRotate M j ∉ C := fun j hj hj' ↦
  Finset.disjoint_left.mp (hring hj hj' (ring_finRotate_ne hM j))
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_self _ _)
private theorem card_pos_of_card_blockSystem_pos {X : Fin (M * q) → Type} [∀ s, Finite (X s)]
    (hX : ∀ j : Fin M, 0 < Nat.card (blockSystem Fin.divNat X j)) (s : Fin (M * q)) :
    0 < Nat.card (X s) := Nat.card_pos_iff.mpr
  ⟨⟨(Nat.card_pos_iff.mp (hX (Fin.divNat s))).1.some ⟨s, by simp⟩⟩, inferInstance⟩
private theorem mem_gatherCell_flip (hq : 1 ≤ q) (d : Fin M → Bool) {t : ℕ} (ht : t + 1 < q)
    (j : Fin M) :
    blockSite M q j (flipFin q hq (d j) t) ∈ (Geometry.ring (M * q)).cell (gatherCell d t ht j) ∧
    blockSite M q j (flipFin q hq (d j) (t + 1)) ∈
      (Geometry.ring (M * q)).cell (gatherCell d t ht j) := by
  have mk {a b : ℕ} {ha hb} (h : a = b) : blockSite M q j ⟨a, ha⟩ = blockSite M q j ⟨b, hb⟩ :=
    congrArg _ (Fin.ext h)
  change _ ∈ ({_, _} : Finset _) ∧ _ ∈ ({_, _} : Finset _)
  simp only [gatherCell, finRotate_blockSite_of_lt j (r := if d j then t else q - 2 - t)
    (by split_ifs <;> omega), Finset.mem_insert, Finset.mem_singleton, flipFin]
  by_cases h : d j = true <;> simp only [h, ↓reduceIte]
  · exact ⟨Or.inl (mk (by omega)), Or.inr (mk (by omega))⟩
  · exact ⟨Or.inr (mk (by dsimp; omega)), Or.inl (mk (by dsimp; omega))⟩
private theorem pairwiseDisjoint_gatherCell (A : Finset (Fin M)) (d : Fin M → Bool) (t : ℕ)
    (ht : t + 1 < q) :
    ((A.image (gatherCell d t ht) : Finset (Fin (M * q))) : Set (Fin (M * q))).PairwiseDisjoint
      (Geometry.ring (M * q)).cell := by
  have hm (j) {v} (hv : v ∈ (Geometry.ring (M * q)).cell (gatherCell d t ht j)) :
      Fin.divNat v = j := by
    change v ∈ ({_, _} : Finset _) at hv
    simp only [gatherCell, finRotate_blockSite_of_lt j (r := if d j then t else q - 2 - t)
      (by split_ifs <;> omega), Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact divNat_blockSite _ _
  intro _ hc₁ _ hc₂ hne
  obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hc₁; obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hc₂
  exact Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (by rw [(hm j₁ h₁).symm.trans (hm j₂ h₂)])
private theorem gatherOwner_zero (hq : 1 ≤ q) (A : Finset (Fin M)) (d : Fin M → Bool) :
    gatherOwner hq A d 0 = id := funext fun u ↦ by
  unfold gatherOwner; split_ifs
  · rw [show flipFin q hq (d u.divNat) (max (flipIdx q (d u.divNat) (u.val % q)) 0) =
      ⟨u.val % q, Nat.mod_lt u.val (by omega)⟩ by
        have := Nat.mod_lt u.val (by omega : 0 < q)
        cases d u.divNat <;> (ext; simp [flipFin, flipIdx]; omega)]
    exact Fin.ext (by change (u.val / q) * q + u.val % q = u.val; rw [mul_comm, Nat.div_add_mod])
  · rfl
private theorem divNat_gatherOwner (hq : 1 ≤ q) (A : Finset (Fin M)) (d : Fin M → Bool) (t : ℕ)
    (u : Fin (M * q)) : Fin.divNat (gatherOwner hq A d t u) = Fin.divNat u := by
  unfold gatherOwner; split_ifs <;> first | exact divNat_blockSite _ _ | rfl
private theorem gatherOwner_last_of_mem (hq : 1 ≤ q) (A : Finset (Fin M)) (d : Fin M → Bool)
    {u : Fin (M * q)} (hu : Fin.divNat u ∈ A) :
    gatherOwner hq A d (q - 1) u = anchor M q hq d (Fin.divNat u) := by
  unfold gatherOwner anchor; rw [ite_eq_left hu]
  cases d (Fin.divNat u) <;> exact congrArg _ (Fin.ext (by simp [flipFin]))
private theorem isDimBounded_gatherOwner {B : ℕ} (hq : 1 ≤ q) (A : Finset (Fin M))
    (d : Fin M → Bool) (t : ℕ) {X : Fin (M * q) → Type} [∀ s, Finite (X s)]
    (hX : AllInBound (blockSystem Fin.divNat X) B) :
    AllInBound (blockSystem (gatherOwner hq A d t) X) B := fun p ↦ by
  have h := card_blockSystem_le_of_subset (card_pos_of_card_blockSystem_pos fun j ↦ (hX j).1)
    (gatherOwner hq A d t) p (R := blockPreimage Fin.divNat {Fin.divNat p}) fun u hu ↦ by
      rw [mem_blockPreimage_singleton] at hu ⊢; rw [← divNat_gatherOwner hq A d t u, hu]
  exact ⟨h.1, h.2.trans (hX (Fin.divNat p)).2⟩
private noncomputable def gatherScatterCirc (hq : 1 ≤ q) (A : Finset (Fin M)) (d : Fin M → Bool)
    {fEnd : Fin (M * q) → Fin (M * q)} (hEnd : gatherOwner hq A d (q - 1) = fEnd)
    (X : Fin (M * q) → Type) [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] :
    UnitaryCirc (Geometry.ring (M * q)) X (blockSystem fEnd X) (q - 1) ((q - 1) * A.card)
      (AllInBound (blockSystem Fin.divNat X)) (blockConfigEquiv fEnd X).symm ×
    UnitaryCirc (Geometry.ring (M * q)) (blockSystem fEnd X) X (q - 1) ((q - 1) * A.card)
      (AllInBound (blockSystem Fin.divNat X)) (blockConfigEquiv fEnd X) := by
  subst hEnd; have h0 := gatherOwner_zero hq A d
  let eId : ∀ p, X p ≃ blockSystem id X p := fun _ ↦ (blockFiberEquiv id (fun _ ↦ Iff.rfl) X).symm
  obtain ⟨fwd, bwd⟩ := reblockChainPair (Γ := Geometry.ring (M * q)) X (gatherOwner hq A d)
    A.card (q - 1) fun t ht ↦ ⟨A.image (gatherCell d t (by omega)),
      pairwiseDisjoint_gatherCell A d t (by omega),
      by simpa [Geometry.ring] using Finset.card_image_le, fun u ↦
        if hj : Fin.divNat u ∈ A then
          let idx := flipIdx q (d u.divNat) (u.val % q)
          if hrt : idx ≤ t then
            let ⟨h1, h2⟩ := mem_gatherCell_flip hq d (by omega : t + 1 < q) u.divNat
            Or.inr ⟨_, Finset.mem_image_of_mem _ hj,
              by simpa [gatherOwner, hj, idx, Nat.max_eq_right hrt] using h1,
              by simpa [gatherOwner, hj, idx, Nat.max_eq_right (by omega : idx ≤ t + 1)] using h2⟩
          else Or.inl (by simp [gatherOwner, hj, idx,
            Nat.max_eq_left (by omega : t ≤ idx), Nat.max_eq_left (by omega : t + 1 ≤ idx)])
        else Or.inl (by simp only [gatherOwner, hj, ↓reduceIte])⟩
  rw [h0] at fwd bwd
  have hB0 (B) (hX : AllInBound (blockSystem Fin.divNat X) B) (p) :=
    h0 ▸ isDimBounded_gatherOwner hq A d 0 hX p
  exact (((relabelCirc (Γ := Geometry.ring (M * q)) eId (blockConfigEquiv id X).symm fun _ p ↦
      funext fun ⟨u, hu⟩ ↦ by obtain rfl : u = p := (by simpa using hu); rfl).comp fwd).weaken
      (by omega) (by omega) (fun _ hX ↦ ⟨fun p ↦ (Nat.card_congr (eId p)).symm ▸ hB0 _ hX p,
        fun t _ ↦ isDimBounded_gatherOwner hq A d t hX⟩) (Equiv.ext fun _ ↦ by simp),
    (bwd.comp (relabelCirc (Γ := Geometry.ring (M * q)) (fun p ↦ (eId p).symm)
      (blockConfigEquiv id X) fun _ _ ↦ rfl)).weaken (by omega) (by omega)
      (fun _ hX ↦ ⟨fun t _ ↦ isDimBounded_gatherOwner hq A d t hX, hB0 _ hX⟩)
      (Equiv.ext fun _ ↦ by simp))
private noncomputable def shuttleCirc (hq : 1 ≤ q) (d₁ d₂ : Fin M → Bool) (W : Fin M → Type)
    [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)] :
    ReblockCirc (Geometry.ring (M * q)) W (anchor M q hq d₁) (anchor M q hq d₂)
      (if d₁ = d₂ then 0 else q - 1) ((q - 1) * M) (fun B ↦ 1 ≤ B ∧ AllInBound W B) := by
  by_cases h : d₁ = d₂
  · subst h; exact (UnitaryCirc.done _ (Equiv.self_trans_symm _)).weaken (by simp) le_rfl
      (fun _ hB ↦ card_blockSystem_of_injective hB.1 hB.2 (anchor_injective hq d₁)) rfl
  · have h0 : shuttlePos hq d₁ d₂ 0 = anchor M q hq d₁ := funext fun j ↦ by
      unfold shuttlePos anchor flipFin; cases d₁ j <;> cases d₂ j <;> simp
    have hL : shuttlePos hq d₁ d₂ (q - 1) = anchor M q hq d₂ := funext fun j ↦ by
      unfold shuttlePos anchor flipFin; cases d₁ j <;> cases d₂ j <;> simp
    have hd (t j) : Fin.divNat (shuttlePos hq d₁ d₂ t j) = j := by
      unfold shuttlePos; split_ifs <;> simp [divNat_anchor, divNat_blockSite]
    have hinj (t) : Function.Injective (shuttlePos hq d₁ d₂ t) := fun _ _ e ↦ by
      simpa [hd] using congrArg Fin.divNat e
    obtain ⟨fwd, _⟩ := reblockChainPair (Γ := Geometry.ring (M * q)) W (shuttlePos hq d₁ d₂)
      M (q - 1) fun t ht ↦ ⟨Finset.univ.image (gatherCell d₂ t (by omega)),
        pairwiseDisjoint_gatherCell Finset.univ d₂ t (by omega),
        by simpa [Geometry.ring] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin M)))),
        fun j ↦ if heq : d₁ j = d₂ j then Or.inl (by simp [shuttlePos, heq]) else
          let ⟨h1, h2⟩ := mem_gatherCell_flip hq d₂ (by omega : t + 1 < q) j
          Or.inr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j),
            by simpa [shuttlePos, heq] using h1, by simpa [shuttlePos, heq] using h2⟩⟩
    rw [h0, hL] at fwd
    exact fwd.weaken (by simp [h]) le_rfl
      (fun _ hB t _ p ↦ card_blockSystem_of_injective (S := Fin (M * q)) hB.1 hB.2 (hinj t) p) rfl
end RingRouting

/-! ### Single one-block and two-block gates -/
section SingleGate
private theorem map_ofLayer_single {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}
    {W : S → Type} [∀ s, Fintype (W s)] [∀ s, DecidableEq (W s)] (c₀ : Γ.Cell)
    (K : KrausGate (Γ.cell c₀) W W) :
    (Circuit.ofLayer (Layer.single c₀ K)).map KrausGate.ev =
      (Layer.placeFamily (Γ.cell c₀) K).map := LinearMap.ext fun ρ ↦ by
  rw [Circuit.map_ofLayer, KrausFamily.map_apply, KrausFamily.map_apply]
  refine Fintype.sum_equiv (⟨fun i ↦ i.1 ⟨c₀, Finset.mem_singleton_self _⟩,
    fun k ↦ (fun ⟨_, h⟩ ↦ cast (by cases Finset.mem_singleton.mp h; rfl) k, fun _ ↦ ()),
    fun _ ↦ Prod.ext (funext fun ⟨_, h⟩ ↦ by cases Finset.mem_singleton.mp h; rfl) rfl,
    fun _ ↦ rfl⟩ : (Layer.single c₀ K).Index ≃ K.Index) _ _ fun i ↦ ?_
  exact congrArg (fun M ↦ M * ρ * Mᴴ) (Layer.kraus_single KrausGate.ev c₀ K i)
variable {M q : ℕ} {X : Fin (M * q) → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- **Compiling a single two-block gate to the original ring.** For `2 ≤ M` and `1 ≤ q`, a
trace-preserving two-block gate `g` on `{b, b + 1}` of `Geometry.ring M` compiles to an unbranched
trace-preserving circuit on `Geometry.ring (M * q)` of depth `≤ 2 * q - 1 < 2 * q ^ 2` and gate
count `≤ 4 * q - 3 < 2 * q ^ 2`, preserving unitarity and any local dimension bound `B`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem exists_unblock_ring_twoBlock_gate (hM : 2 ≤ M) (hq : 1 ≤ q) (b : Fin M)
    (g : KrausGate ((Geometry.ring M).cell b) (blockSystem Fin.divNat X) (blockSystem Fin.divNat X))
    (hg : g.IsTP) :
    ∃ c : Circuit (Geometry.ring (M * q)) KrausGate X X,
      c.IsUnbranched ∧ c.Forall KrausGate.ev KrausFamily.IsTP ∧
      (g.IsUnitary → c.Forall KrausGate.ev KrausFamily.IsUnitary) ∧
      c.depth ≤ 2 * q - 1 ∧ c.gateCount ≤ 4 * q - 3 ∧
      (∀ B, (∀ j, 0 < Nat.card (blockSystem Fin.divNat X j) ∧
          Nat.card (blockSystem Fin.divNat X j) ≤ B) → c.IsDimBounded Finset.univ B) ∧
      c.map KrausGate.ev =
        (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat X)).toLinearMap ∘ₗ
          (Circuit.ofLayer (Layer.single (Γ := Geometry.ring M) b g)).map KrausGate.ev ∘ₗ
          (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat X).symm).toLinearMap := by
  let A := (Geometry.ring M).cell b; let D := (Geometry.ring (M * q)).cell (rightSite M q hq b)
  let dir : Fin M → Bool := fun j ↦ decide (j = b); let f := gatherOwner hq A dir (q - 1)
  have hpre : blockPreimage f D = blockPreimage Fin.divNat A := by
    ext u; simp only [blockPreimage, Finset.mem_filter, Finset.mem_univ, true_and, D,
      cell_rightSite hM hq b, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.elim (fun h ↦ Finset.mem_insert.mpr <| Or.inl <| by
        simpa [f, divNat_gatherOwner, divNat_blockSite] using congrArg Fin.divNat h)
      (fun h ↦ Finset.mem_insert.mpr <| Or.inr <| Finset.mem_singleton.mpr <| by
        simpa [f, divNat_gatherOwner, divNat_blockSite] using congrArg Fin.divNat h), fun hu ↦ ?_⟩
    have h1 := gatherOwner_last_of_mem hq A dir hu
    exact (Finset.mem_insert.mp hu).imp (fun hb' ↦ by simpa [f, dir, anchor, hb'] using h1)
      fun hb' ↦ by
        rw [Finset.mem_singleton.mp hb'] at h1
        simpa only [f, dir, anchor, decide_eq_false (ring_finRotate_ne hM b).symm,
          Bool.false_eq_true, ↓reduceIte] using h1
  let e_cell := (blockRegionConfigEquiv f X D).trans ((Equiv.piCongrLeft' _
    (Equiv.subtypeEquivRight fun _ ↦ by rw [hpre])).trans
    (blockRegionConfigEquiv Fin.divNat X A).symm)
  let Lmid : Layer (Geometry.ring (M * q)) KrausGate (blockSystem f X) (blockSystem f X) :=
    Layer.single (rightSite M q hq b) (g.reindex e_cell e_cell)
  let (rG, rS) := gatherScatterCirc hq A dir (fEnd := f) rfl X
  refine ⟨rG.c.comp ((Circuit.ofLayer Lmid).comp rS.c),
    rG.unbranched.comp ((Circuit.isUnbranched_ofLayer Lmid).comp rS.unbranched),
    (rG.unitary.mono fun _ h ↦ h.isTP).comp KrausGate.ev (Circuit.Forall.comp KrausGate.ev
      ⟨Layer.forall_single KrausGate.ev (KrausFamily.isUnitary_single (one_mem _)).isTP _ _
        (hg.reindex _ _), fun _ ↦ trivial⟩ (rS.unitary.mono fun _ h ↦ h.isTP)),
    fun hgu ↦ rG.unitary.comp KrausGate.ev (Circuit.Forall.comp KrausGate.ev
      ⟨Layer.forall_single KrausGate.ev (KrausFamily.isUnitary_single (one_mem _)) _ _
        (hgu.reindex _ _), fun _ ↦ trivial⟩ rS.unitary),
    (Circuit.depth_comp _ _).trans <| by
      have h2 := Circuit.depth_comp (Circuit.ofLayer Lmid) rS.c; rw [Circuit.depth_ofLayer] at h2
      have := rG.depth_le; have := rS.depth_le; have := Layer.depth_le_one Lmid; omega,
    (Circuit.gateCount_comp _ _).trans <| by
      have h2 : ((Circuit.ofLayer Lmid).comp rS.c).gateCount ≤ 1 + rS.c.gateCount := by
        simpa [Lmid, gateCount_ofLayer, Layer.gateCount_single] using
          Circuit.gateCount_comp (Circuit.ofLayer Lmid) rS.c
      have : (q - 1) * A.card ≤ (q - 1) * 2 := Nat.mul_le_mul_left _ Finset.card_le_two
      have := rG.gateCount_le; have := rS.gateCount_le; omega,
    fun B hX ↦ (rG.dimBounded B hX).comp ((Circuit.isDimBounded_ofLayer Lmid
      (fun p _ ↦ isDimBounded_gatherOwner hq A dir (q - 1) hX p)
      (fun p _ ↦ isDimBounded_gatherOwner hq A dir (q - 1) hX p)).comp (rS.dimBounded B hX)), ?_⟩
  rw [Circuit.map_comp, Circuit.map_comp, rG.map_eq, rS.map_eq, map_ofLayer_single,
    map_ofLayer_single, ← LinearMap.comp_assoc]
  let σ := (blockConfigEquiv f X).trans (blockConfigEquiv Fin.divNat X).symm
  have hk (i) : place D ((g.reindex e_cell e_cell).op i) = (place A (g.op i)).submatrix σ σ := by
    ext y x
    have h1 := congrFun (congrFun (reindex_blockConfigEquiv_place Fin.divNat A (g.op i))
      (blockConfigEquiv f X y)) (blockConfigEquiv f X x)
    have h2 := congrFun (congrFun (reindex_blockConfigEquiv_place f D
      ((g.reindex e_cell e_cell).op i)) (blockConfigEquiv f X y)) (blockConfigEquiv f X x)
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply] at h1 h2
    rw [submatrix_apply, h2, show place A (g.op i) (σ y) (σ x) = _ from h1]
    simp only [place_apply, submatrix_apply]
    by_cases h : ∀ v ∉ blockPreimage f D, blockConfigEquiv f X y v = blockConfigEquiv f X x v
    · rw [ite_eq_left h, ite_eq_left fun v hv ↦ h v (hpre ▸ hv)]; rfl
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h fun v hv ↦ h' v (hpre.symm ▸ hv)]
  refine LinearMap.ext fun ρ ↦ ?_
  have hsub := Layer.map_submatrix_of_op (K := Layer.placeFamily A g)
    (K' := Layer.placeFamily D (g.reindex e_cell e_cell)) (Equiv.refl _) σ σ hk
    (ρ.submatrix (blockConfigEquiv Fin.divNat X) (blockConfigEquiv Fin.divNat X))
  rw [show (ρ.submatrix (blockConfigEquiv Fin.divNat X) _).submatrix σ σ =
    ρ.submatrix (blockConfigEquiv f X) (blockConfigEquiv f X) by ext _ _; simp [σ]] at hsub
  simp only [reindexMap, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, coe_reindexAlgEquiv,
    reindex_apply, Equiv.symm_symm]
  change ((Layer.placeFamily D (g.reindex e_cell e_cell)).map _).submatrix _ _ =
    ((Layer.placeFamily A g).map _).submatrix _ _
  rw [hsub]; ext _ _; simp [σ]

/-- **Compiling a single one-block gate to the original ring.** For `2 ≤ M` and `1 ≤ q`, a
trace-preserving one-block channel `g` on block `b` compiles to an unbranched trace-preserving
circuit on `Geometry.ring (M * q)` of depth `≤ 2 * q - 1 < 2 * q ^ 2` and gate count
`≤ 4 * q - 3 < 2 * q ^ 2`, preserving unitarity and any block-level local dimension bound `B`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem exists_unblock_ring_oneBlock_gate (hM : 2 ≤ M) (hq : 1 ≤ q) (b : Fin M)
    (g : KrausFamily (blockSystem Fin.divNat X b) (blockSystem Fin.divNat X b)) (hg : g.IsTP) :
    ∃ c : Circuit (Geometry.ring (M * q)) KrausGate X X,
      c.IsUnbranched ∧ c.Forall KrausGate.ev KrausFamily.IsTP ∧
      (g.IsUnitary → c.Forall KrausGate.ev KrausFamily.IsUnitary) ∧
      c.depth ≤ 2 * q - 1 ∧ c.gateCount ≤ 4 * q - 3 ∧
      (∀ B, (∀ j, 0 < Nat.card (blockSystem Fin.divNat X j) ∧
          Nat.card (blockSystem Fin.divNat X j) ≤ B) → c.IsDimBounded Finset.univ B) ∧
      c.map KrausGate.ev =
        (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat X)).toLinearMap ∘ₗ
          (Layer.placeFamily {b} (g.reindex (siteEquiv (blockSystem Fin.divNat X) b)
            (siteEquiv (blockSystem Fin.divNat X) b))).map ∘ₗ
          (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat X).symm).toLinearMap := by
  let W := blockSystem Fin.divNat X; let K_b := g.reindex (siteEquiv W b) (siteEquiv W b)
  have hdis : Disjoint ({b} : Finset (Fin M)) {finRotate M b} :=
    Finset.disjoint_singleton.mpr (ring_finRotate_ne hM b)
  have hcell : ({b} ∪ {finRotate M b} : Finset (Fin M)) = (Geometry.ring M).cell b :=
    Finset.singleton_union _ _
  let I : Matrix (RegionConfig W {finRotate M b}) (RegionConfig W {finRotate M b}) ℂ := 1
  let g₁ : KrausFamily (RegionConfig W {b} × RegionConfig W {finRotate M b}) _ :=
    ⟨g.Index, fun i ↦ K_b.op i ⊗ₖ I⟩
  let e := (Equiv.cast (congrArg (RegionConfig W) hcell.symm)).trans (regionUnionEquiv hdis)
  let g₂ : KrausGate ((Geometry.ring M).cell b) W W := g₁.reindex e e
  have hmul (A B : Matrix (RegionConfig W {b}) (RegionConfig W {b}) ℂ) :
      (A ⊗ₖ I) * (B ⊗ₖ I) = (A * B) ⊗ₖ I := by rw [← mul_kronecker_mul, Matrix.mul_one]
  have hTP₁ : g₁.IsTP := by
    have hKb : K_b.IsTP := hg.reindex _ _
    change ∑ i, (K_b.op i ⊗ₖ I)ᴴ * (K_b.op i ⊗ₖ I) = 1
    simp_rw [conjTranspose_kronecker, show Iᴴ = I from conjTranspose_one, hmul]; ext ⟨a, c⟩ ⟨a', c'⟩
    have hE := congrFun (congrFun hKb a) a'; simp only [Matrix.one_apply, Matrix.sum_apply] at hE
    simp only [Matrix.sum_apply, kroneckerMap_apply, I, Matrix.one_apply, ← Finset.sum_mul, hE]
    split_ifs <;> simp_all
  have hU₁ (hgu : g.IsUnitary) : g₁.IsUnitary :=
    have hU := hgu.reindex (siteEquiv W b) (siteEquiv W b)
    ⟨hU.1, fun i ↦ ⟨by change (K_b.op i ⊗ₖ I)ᴴ * _ = 1; rw [conjTranspose_kronecker,
        show Iᴴ = I from conjTranspose_one, hmul, (hU.2 i).1]; exact one_kronecker_one,
      by change _ * (K_b.op i ⊗ₖ I)ᴴ = 1; rw [conjTranspose_kronecker,
        show Iᴴ = I from conjTranspose_one, hmul, (hU.2 i).2]; exact one_kronecker_one⟩⟩
  obtain ⟨c, hu, hTP, hU, hd, hgC, hB, hm⟩ :=
    exists_unblock_ring_twoBlock_gate hM hq b g₂ (hTP₁.reindex e e)
  refine ⟨c, hu, hTP, fun hgu ↦ hU ((hU₁ hgu).reindex e e), hd, hgC, hB, ?_⟩
  rw [hm, map_ofLayer_single, show Layer.placeFamily ((Geometry.ring M).cell b) g₂ =
    Layer.placeFamily {b} K_b from congrArg (KrausFamily.mk g.Index) (funext fun i ↦ by
      have h1 := place_union_kronecker hdis (K_b.op i) I; rw [place_one, Matrix.mul_one] at h1
      have hc (D) (hD : ({b} ∪ {finRotate M b} : Finset (Fin M)) = D) :
          place D ((g₁.op i).submatrix ((Equiv.cast (congrArg (RegionConfig W) hD.symm)).trans
            (regionUnionEquiv hdis)) ((Equiv.cast (congrArg (RegionConfig W) hD.symm)).trans
            (regionUnionEquiv hdis))) = place ({b} ∪ {finRotate M b})
            (reindex (regionUnionEquiv hdis).symm (regionUnionEquiv hdis).symm (g₁.op i)) := by
        subst hD; rfl
      exact (hc _ hcell).trans h1)]
end SingleGate

/-! ### Unblocking layers and protocols -/
section UnblockProtocol
variable {M q : ℕ}
private abbrev Blk (W : Fin (M * q) → Type) := blockSystem Fin.divNat W
private abbrev Anchored (hq : 1 ≤ q) (dir : Fin M → Bool) (U : Fin M → Type) :=
  blockSystem (anchor M q hq dir) U
private abbrev parkEq (hq : 1 ≤ q) (d : Fin M → Bool) (W : Fin (M * q) → Type) :=
  (blockConfigEquiv Fin.divNat W).symm.trans (blockConfigEquiv (anchor M q hq d) (Blk W)).symm
private theorem exists_parked_layer (hM : 2 ≤ M) (hq : 1 ≤ q) {U V : Fin M → Type}
    [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)] [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (L : Layer (Geometry.ring M) KrausGate U V) (hL : L.Forall KrausGate.ev KrausFamily.IsTP)
    (d : Fin M → Bool) (hd : ∀ b ∈ L.cells, d b = true ∧ d (finRotate M b) = false) :
    ∃ L' : Layer (Geometry.ring (M * q)) KrausGate (Anchored hq d U) (Anchored hq d V),
      L'.depth = L.depth ∧ L'.Forall KrausGate.ev KrausFamily.IsTP ∧
      (∀ B, AllInBound U B → AllInBound V B → (Circuit.ofLayer L').IsDimBounded Finset.univ B) ∧
      (Circuit.ofLayer L').map KrausGate.ev ∘ₗ
          reindexMap (blockConfigEquiv (anchor M q hq d) U).symm =
        reindexMap (blockConfigEquiv (anchor M q hq d) V).symm ∘ₗ
          (Circuit.ofLayer L).map KrausGate.ev := by
  obtain ⟨L', hcells, hTP', hmap⟩ := L.exists_coarsen (Γ' := Geometry.ring (M * q))
    (anchor M q hq d) (rightSite M q hq)
    (fun b hb v hv ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      rw [cell_rightSite hM hq b, Finset.mem_insert, Finset.mem_singleton]
      rcases Finset.mem_insert.mp hu with h | h
      · left; rw [h]; unfold anchor; rw [(hd b hb).1]; rfl
      · right; rw [Finset.mem_singleton.mp h]; unfold anchor; rw [(hd b hb).2]; rfl)
    (fun b₁ hb₁ b₂ hb₂ hne ↦ by
      have hm (b) {v} (hv : v ∈ (Geometry.ring (M * q)).cell (rightSite M q hq b)) :
          Fin.divNat v ∈ (Geometry.ring M).cell b := by
        rw [cell_rightSite hM hq b, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> (rw [divNat_blockSite]; simp)
      exact Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ Finset.disjoint_left.mp
        (L.pairwiseDisjoint hb₁ hb₂ fun h ↦ hne (h ▸ rfl)) (hm b₁ h₁) (hm b₂ h₂))
  refine ⟨L', ?_, hTP' hL, fun B hU hV ↦ Circuit.isDimBounded_ofLayer L'
    (fun p _ ↦ card_blockSystem_of_injective (by have := hU ⟨0, by omega⟩; omega) hU
      (anchor_injective hq d) p)
    (fun p _ ↦ card_blockSystem_of_injective (by have := hU ⟨0, by omega⟩; omega) hV
      (anchor_injective hq d) p), hmap⟩
  rw [Layer.depth, Layer.depth, Finset.filter_true_of_mem fun _ _ ↦ Geometry.ring_cost_pos _,
    Finset.filter_true_of_mem fun _ _ ↦ Geometry.ring_cost_pos _, hcells]
  exact if_congr Finset.image_nonempty rfl rfl
private noncomputable def gatherParkedCirc (hq : 1 ≤ q) (d : Fin M → Bool)
    (W : Fin (M * q) → Type) [∀ s, Fintype (W s)] [∀ s, DecidableEq (W s)] :
    UnitaryCirc (Geometry.ring (M * q)) W (Anchored hq d (Blk W)) (q - 1) ((q - 1) * M)
      (AllInBound (Blk W)) (parkEq hq d W) ×
    UnitaryCirc (Geometry.ring (M * q)) (Anchored hq d (Blk W)) W (q - 1) ((q - 1) * M)
      (AllInBound (Blk W)) (parkEq hq d W).symm := by
  let f : Fin (M * q) → Fin (M * q) := anchor M q hq d ∘ Fin.divNat
  let e (p) : blockSystem f W p ≃ Anchored hq d (Blk W) p :=
    ⟨fun h b u ↦ h ⟨u.val, by simp [f, (mem_blockPreimage_singleton _).mp u.property,
        (mem_blockPreimage_singleton _).mp b.property]⟩,
      fun k u ↦ k ⟨u.val.divNat, (mem_blockPreimage_singleton _).mpr
        ((mem_blockPreimage_singleton f).mp u.property)⟩ ⟨u.val, by simp⟩,
      fun _ ↦ rfl, fun _ ↦ funext fun ⟨b, _⟩ ↦ funext fun ⟨u, hu⟩ ↦ by
        obtain rfl : u.divNat = b := (mem_blockPreimage_singleton _).mp hu; rfl⟩
  let φ := (blockConfigEquiv f W).trans (parkEq hq d W)
  have hcompat (y p) : φ y p = e p (y p) := funext fun ⟨b, hb⟩ ↦ funext fun ⟨u, hu⟩ ↦ by
    obtain rfl : u.divNat = b := (mem_blockPreimage_singleton _).mp hu
    obtain rfl : anchor M q hq d u.divNat = p := (mem_blockPreimage_singleton _).mp hb; rfl
  have hE : gatherOwner hq Finset.univ d (q - 1) = f :=
    funext fun _ ↦ gatherOwner_last_of_mem hq Finset.univ d (Finset.mem_univ _)
  have hBnd (B) (hW : AllInBound (Blk W) B) (p) :=
    hE ▸ isDimBounded_gatherOwner hq Finset.univ d (q - 1) hW p
  obtain ⟨rG0, rS0⟩ := gatherScatterCirc hq Finset.univ d hE W
  exact ((rG0.comp (relabelCirc (Γ := Geometry.ring (M * q)) e φ hcompat)).weaken (by omega)
      (by simp) (fun _ hW ↦ ⟨hW, hBnd _ hW⟩) (Equiv.ext fun _ ↦ by simp [φ]),
    ((relabelCirc (Γ := Geometry.ring (M * q)) (fun p ↦ (e p).symm) φ.symm fun _ p ↦
        (e p).injective (by rw [← hcompat, Equiv.apply_symm_apply, Equiv.apply_symm_apply])).comp
      rS0).weaken (by omega) (by simp)
      (fun _ hW ↦ ⟨fun p ↦ (Nat.card_congr (e p).symm).symm ▸ hBnd _ hW p, hW⟩)
      (Equiv.ext fun _ ↦ by simp [φ]))
private theorem wrap_parked_circuit (hq : 1 ≤ q) {X Y : Fin (M * q) → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    {d₁ d₂ : Fin M → Bool} {Φ : Matrix (Config (Blk X)) (Config (Blk X)) ℂ →ₗ[ℂ]
      Matrix (Config (Blk Y)) (Config (Blk Y)) ℂ}
    (cP : Circuit (Geometry.ring (M * q)) KrausGate
      (Anchored hq d₁ (Blk X)) (Anchored hq d₂ (Blk Y)))
    (huP : cP.IsUnbranched) (hTPP : cP.Forall KrausGate.ev KrausFamily.IsTP)
    (hmP : cP.map KrausGate.ev ∘ₗ reindexMap (blockConfigEquiv (anchor M q hq d₁) (Blk X)).symm =
      reindexMap (blockConfigEquiv (anchor M q hq d₂) (Blk Y)).symm ∘ₗ Φ) :
    ∃ c' : Circuit (Geometry.ring (M * q)) KrausGate X Y,
      c'.IsUnbranched ∧ c'.Forall KrausGate.ev KrausFamily.IsTP ∧
      c'.depth ≤ 2 * (q - 1) + cP.depth ∧
      (∀ B, AllInBound (Blk X) B → AllInBound (Blk Y) B →
        cP.IsDimBounded Finset.univ B → c'.IsDimBounded Finset.univ B) ∧
      c'.map KrausGate.ev = reindexMap (blockConfigEquiv Fin.divNat Y) ∘ₗ Φ ∘ₗ
        reindexMap (blockConfigEquiv Fin.divNat X).symm := by
  let rG := (gatherParkedCirc hq d₁ X).1; let rS := (gatherParkedCirc hq d₂ Y).2
  refine ⟨rG.c.comp (cP.comp rS.c), rG.unbranched.comp (huP.comp rS.unbranched),
    (rG.unitary.mono fun _ h ↦ h.isTP).comp KrausGate.ev
      (hTPP.comp KrausGate.ev (rS.unitary.mono fun _ h ↦ h.isTP)),
    (Circuit.depth_comp _ _).trans <| by
      have := Circuit.depth_comp cP rS.c; have := rG.depth_le; have := rS.depth_le; omega,
    fun B hX hY hBP ↦ (rG.dimBounded B hX).comp (hBP.comp (rS.dimBounded B hY)),
    LinearMap.ext fun ρ ↦ by
      have h1 := LinearMap.congr_fun hmP (reindexMap (blockConfigEquiv Fin.divNat X).symm ρ)
      simp only [Circuit.map_comp, rG.map_eq, rS.map_eq, ← reindex_comp, reindexMap,
        LinearMap.comp_apply, AlgEquiv.toLinearMap_apply] at h1 ⊢
      rw [h1]; ext _ _; simp [parkEq, reindex_apply]⟩

/-- **Unblocking a single layer on the ring.** For `2 ≤ M` and `1 ≤ q`, a trace-preserving layer
`L` on `Geometry.ring M` compiles to an unbranched trace-preserving circuit on
`Geometry.ring (M * q)` of depth `≤ 2 * (q - 1) + L.depth ≤ 2 * q - 1 < 2 * q ^ 2`, preserving any
common local dimension bound `B`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem Layer.exists_unblock_ring (hM : 2 ≤ M) (hq : 1 ≤ q) {X Y : Fin (M * q) → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (L : Layer (Geometry.ring M) KrausGate (blockSystem Fin.divNat X) (blockSystem Fin.divNat Y))
    (hL : L.Forall KrausGate.ev KrausFamily.IsTP) :
    ∃ c : Circuit (Geometry.ring (M * q)) KrausGate X Y,
      c.IsUnbranched ∧ c.Forall KrausGate.ev KrausFamily.IsTP ∧
      c.depth ≤ 2 * (q - 1) + L.depth ∧
      (∀ B, (∀ j, 0 < Nat.card (blockSystem Fin.divNat X j) ∧
          Nat.card (blockSystem Fin.divNat X j) ≤ B) →
        (∀ j, 0 < Nat.card (blockSystem Fin.divNat Y j) ∧
          Nat.card (blockSystem Fin.divNat Y j) ≤ B) → c.IsDimBounded Finset.univ B) ∧
      c.map KrausGate.ev =
        (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat Y)).toLinearMap ∘ₗ
          (Circuit.ofLayer L).map KrausGate.ev ∘ₗ
          (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat X).symm).toLinearMap := by
  obtain ⟨L', hdL', hTPL', hBL', hmL'⟩ := exists_parked_layer hM hq L hL
    (fun j ↦ decide (j ∈ L.cells)) fun b hb ↦
      ⟨decide_eq_true hb, decide_eq_false (ring_finRotate_notMem hM L.pairwiseDisjoint b hb)⟩
  obtain ⟨c', hu', hTP', hd', hB', hm'⟩ := wrap_parked_circuit hq (Circuit.ofLayer L')
    (Circuit.isUnbranched_ofLayer L') ⟨hTPL', fun _ ↦ trivial⟩ hmL'
  exact ⟨c', hu', hTP', by simpa [Circuit.depth_ofLayer, hdL'] using hd',
    fun B hX hY ↦ hB' B hX hY (hBL' B hX hY), hm'⟩
private theorem exists_unblock_parked (hM : 2 ≤ M) (hq : 1 ≤ q) :
    {U V : Fin M → Type} → [∀ j, Fintype (U j)] → [∀ j, DecidableEq (U j)] →
    [∀ j, Nonempty (U j)] → [∀ j, Fintype (V j)] → [∀ j, DecidableEq (V j)] →
    (d₀ : Fin M → Bool) → (c : Circuit (Geometry.ring M) KrausGate U V) →
    c.IsUnbranched → c.Forall KrausGate.ev KrausFamily.IsTP →
    ∃ (d₁ d₂ : Fin M → Bool)
      (c' : Circuit (Geometry.ring (M * q)) KrausGate (Anchored hq d₁ U) (Anchored hq d₂ V)),
      (c.depth = 0 → d₁ = d₀ ∧ d₂ = d₀) ∧ c'.IsUnbranched ∧
      c'.Forall KrausGate.ev KrausFamily.IsTP ∧
      c'.depth ≤ (if c.depth = 0 then 0 else q * c.depth - (q - 1)) ∧
      (∀ B, c.IsDimBounded Finset.univ B → c'.IsDimBounded Finset.univ B) ∧
      c'.map KrausGate.ev ∘ₗ reindexMap (blockConfigEquiv (anchor M q hq d₁) U).symm =
        reindexMap (blockConfigEquiv (anchor M q hq d₂) V).symm ∘ₗ c.map KrausGate.ev
  | U, _, i₁, i₂, _, i₃, i₄, d₀, Circuit.done _, _, _ => by
    obtain rfl : i₁ = i₃ := Subsingleton.elim _ _; obtain rfl : i₂ = i₄ := Subsingleton.elim _ _
    exact ⟨d₀, d₀, Circuit.done _, fun _ ↦ ⟨rfl, rfl⟩, trivial, trivial, Nat.zero_le _,
      fun B hdim p _ ↦ card_blockSystem_of_injective
        (by have := hdim ⟨0, by omega⟩ (Finset.mem_univ _); omega)
        (fun j ↦ hdim j (Finset.mem_univ _)) (anchor_injective hq d₀) p,
      by simp [Circuit.map_done]⟩
  | U, V, _, _, _, _, _, d₀, Circuit.step (Y := W) L next, hc, hTP => by
    obtain ⟨i₀⟩ := L.nonempty_index_of_forall_isTP KrausGate.ev hTP.1
    have := L.nonempty_output_of_forall_isTP KrausGate.ev hTP.1
    have hcdepth : (Circuit.step L next).depth = L.depth + (next i₀).depth := by
      rw [Circuit.depth_step]; simp only [hc.1 _ i₀]; rw [Finset.sup_const ⟨i₀, Finset.mem_univ _⟩]
    let d₀' : Fin M → Bool := if L.cells = ∅ then d₀ else fun j ↦ decide (j ∈ L.cells)
    obtain ⟨d₁, d₂, cR, h0R, hcR, hTPR, hdR, hBR, hmR⟩ :=
      exists_unblock_parked hM hq d₀' (next i₀) (hc.2 i₀) (hTP.2 i₀)
    let dL : Fin M → Bool := if L.cells = ∅ then d₁ else fun j ↦ decide (j ∈ L.cells)
    obtain ⟨L', hdL', hTPL', hBL', hmL'⟩ := exists_parked_layer hM hq L hTP.1 dL fun b hb ↦ by
      simp only [dL, Finset.ne_empty_of_mem hb, ↓reduceIte, decide_eq_true_eq,
        decide_eq_false_iff_not]
      exact ⟨hb, ring_finRotate_notMem hM L.pairwiseDisjoint b hb⟩
    let rSh := shuttleCirc hq dL d₁ W
    have hdL : L.depth = if L.cells = ∅ then 0 else 1 := by
      by_cases h : L.cells = ∅
      · simp [Layer.depth, h]
      · obtain ⟨b, hb⟩ := Finset.ne_empty_iff_nonempty.symm.mpr h
        rw [ite_eq_right h]
        exact ite_eq_left ⟨b, Finset.mem_filter.mpr ⟨hb, Geometry.ring_cost_pos b⟩⟩
    refine ⟨dL, d₂, (Circuit.ofLayer L').comp (rSh.c.comp cR), ?_,
      (Circuit.isUnbranched_ofLayer L').comp (rSh.unbranched.comp hcR),
      Circuit.Forall.comp KrausGate.ev ⟨hTPL', fun _ ↦ trivial⟩
        ((rSh.unitary.mono fun _ h ↦ h.isTP).comp KrausGate.ev hTPR), ?_,
      fun B h ↦ (hBL' B (fun j ↦ h.1 j (Finset.mem_univ _))
        (fun j ↦ (h.2 i₀).input j (Finset.mem_univ _))).comp
        ((rSh.dimBounded B ⟨by have := h.1 ⟨0, by omega⟩ (Finset.mem_univ _); omega,
          fun j ↦ (h.2 i₀).input j (Finset.mem_univ _)⟩).comp (hBR B (h.2 i₀))), ?_⟩
    · intro h0; by_cases h : L.cells = ∅
      · rw [hcdepth, hdL, ite_eq_left h, zero_add] at h0; simpa [dL, d₀', h] using h0R h0
      · rw [hcdepth, hdL, ite_eq_right h] at h0; omega
    · have h1 := Circuit.depth_comp (Circuit.ofLayer L') (rSh.c.comp cR)
      have := Circuit.depth_comp rSh.c cR; rw [Circuit.depth_ofLayer, hdL'] at h1
      have hSh := rSh.depth_le
      by_cases h : L.cells = ∅
      · have hdLeq : dL = d₁ := ite_eq_left h
        simp only [hdLeq, ↓reduceIte] at hSh; rw [hcdepth, hdL, ite_eq_left h, zero_add] at *; omega
      · have hdLeq : dL = d₀' := by simp [dL, d₀', h]
        have hpos : (Circuit.step L next).depth ≠ 0 := by rw [hcdepth, hdL, ite_eq_right h]; omega
        rw [ite_eq_right hpos, hcdepth, hdL, ite_eq_right h] at *
        by_cases hN0 : (next i₀).depth = 0
        · simp only [hdLeq.trans (h0R hN0).1.symm, ↓reduceIte] at hSh
          rw [ite_eq_left hN0] at hdR; rw [hN0, add_zero, mul_one]; omega
        · rw [ite_eq_right hN0] at hdR; rw [Nat.mul_add, mul_one]
          have := Nat.le_mul_of_pos_right q (by omega : 1 ≤ (next i₀).depth)
          split_ifs at hSh <;> omega
    · refine LinearMap.ext fun ρ ↦ ?_; rw [Circuit.step_eq_ofLayer_comp L hc.1 i₀]
      have h1 := LinearMap.congr_fun hmL' ρ
      have h3 := LinearMap.congr_fun hmR ((Circuit.ofLayer L).map KrausGate.ev ρ)
      simp only [Circuit.map_comp, rSh.map_eq, LinearMap.comp_apply] at h1 h3 ⊢
      rw [h1, ← h3]; congr 1
variable {X Z : Fin (M * q) → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  [∀ s, Fintype (Z s)]
private theorem exists_unblock_circuit (hM : 2 ≤ M) (hq : 1 ≤ q) [∀ s, Nonempty (X s)]
    [∀ s, DecidableEq (Z s)] {T : ℕ} (c : Circuit (Geometry.ring M) KrausGate (Blk X) (Blk Z))
    (hc : c.IsUnbranched) (hTP : c.Forall KrausGate.ev KrausFamily.IsTP) (hd : c.depth ≤ T) :
    ∃ c' : Circuit (Geometry.ring (M * q)) KrausGate X Z,
      c'.IsUnbranched ∧ c'.Forall KrausGate.ev KrausFamily.IsTP ∧
      c'.depth ≤ max (2 * (q - 1)) (q * T + (q - 1)) ∧
      (∀ B, c.IsDimBounded Finset.univ B → c'.IsDimBounded Finset.univ B) ∧
      c'.map KrausGate.ev = reindexMap (blockConfigEquiv Fin.divNat Z) ∘ₗ c.map KrausGate.ev ∘ₗ
        reindexMap (blockConfigEquiv Fin.divNat X).symm := by
  have : ∀ j : Fin M, Nonempty (Blk X j) := fun _ ↦ inferInstance
  obtain ⟨_, _, cP, -, huP, hTPP, hdP, hBP, hmP⟩ :=
    exists_unblock_parked hM hq (fun _ ↦ false) c hc hTP
  obtain ⟨c', hu', hTP', hd', hB', hm'⟩ := wrap_parked_circuit hq cP huP hTPP hmP
  refine ⟨c', hu', hTP', ?_, fun B hdim ↦ ?_, hm'⟩
  · have hqT : q * c.depth ≤ q * T := Nat.mul_le_mul_left q hd
    split_ifs at hdP with h0
    · exact le_max_of_le_left (by omega)
    · exact le_max_of_le_right (by have := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero h0); omega)
  · obtain ⟨p⟩ := (c.isTP_krausFamily KrausGate.ev hTP).nonempty_index
    exact hB' B (fun j ↦ hdim.input j (Finset.mem_univ _))
      (fun j ↦ hdim.output p j (Finset.mem_univ _)) (hBP B hdim)
section WithDecEq
variable [∀ s, DecidableEq (Z s)]
  {Φ : Matrix (Config (blockSystem Fin.divNat X)) (Config (blockSystem Fin.divNat X)) ℂ →ₗ[ℂ]
    Matrix (Config (blockSystem Fin.divNat Z)) (Config (blockSystem Fin.divNat Z)) ℂ}

omit [∀ s, DecidableEq (Z s)] in
/-- **Unblocking a protocol on the ring.** For `2 ≤ M` and `1 ≤ q`, a depth-`T` protocol `Φ` on
`Geometry.ring M` compiles to a protocol on `Geometry.ring (M * q)` of depth at most
`max (2 * (q - 1)) (q * T + (q - 1))`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem IsProtocol.unblock_ring {T : ℕ} (hM : 2 ≤ M) (hq : 1 ≤ q) [∀ s, Nonempty (X s)]
    (h : IsProtocol (Geometry.ring M) T Φ) :
    IsProtocol (Geometry.ring (M * q)) (max (2 * (q - 1)) (q * T + (q - 1)))
      ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat Z)).toLinearMap ∘ₗ Φ ∘ₗ
        (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat X).symm).toLinearMap) := by
  let : ∀ s, DecidableEq (Z s) := fun _ ↦ Classical.decEq _
  obtain ⟨c, hTP, hd, rfl, hu⟩ := h
  obtain ⟨c', hu', hTP', hd', -, hm'⟩ := exists_unblock_circuit hM hq c hu hTP hd
  exact ⟨c', hTP', hd', hm', hu'⟩

omit [∀ s, DecidableEq (Z s)] in
/-- **Unblocking a positive-depth protocol on the ring.** For `2 ≤ M`, `1 ≤ q`, and `1 ≤ T`, a
depth-`T` protocol on `Geometry.ring M` compiles to a protocol on `Geometry.ring (M * q)` of depth
at most `(2 * q - 1) * T < 2 * q ^ 2 * T`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem IsProtocol.unblock_ring_of_pos {T : ℕ} (hM : 2 ≤ M) (hq : 1 ≤ q) (hT : 1 ≤ T)
    [∀ s, Nonempty (X s)] (h : IsProtocol (Geometry.ring M) T Φ) :
    IsProtocol (Geometry.ring (M * q)) ((2 * q - 1) * T)
      ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat Z)).toLinearMap ∘ₗ Φ ∘ₗ
        (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat X).symm).toLinearMap) := by
  have ⟨hmax, hle, _⟩ := unblock_ring_depth_le_and_lt hq hT
  exact (h.unblock_ring hM hq).mono (by rw [hmax]; exact hle)

omit [∀ s, DecidableEq (Z s)] in
/-- **Unblocking a bounded protocol on the ring.** For `2 ≤ M` and `1 ≤ q`, a `B`-bounded depth-`T`
protocol on `Geometry.ring M` compiles to a `B`-bounded protocol on `Geometry.ring (M * q)` of
depth at most `max (2 * (q - 1)) (q * T + (q - 1))`, preserving `B` verbatim
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem IsBoundedProtocol.unblock_ring {B T : ℕ} (hM : 2 ≤ M) (hq : 1 ≤ q)
    (h : IsBoundedProtocol (Geometry.ring M) B T Φ) :
    IsBoundedProtocol (Geometry.ring (M * q)) B (max (2 * (q - 1)) (q * T + (q - 1)))
      ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat Z)).toLinearMap ∘ₗ Φ ∘ₗ
        (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat X).symm).toLinearMap) := by
  have : ∀ s, Nonempty (X s) := fun s ↦
    (Nat.card_pos_iff.mp (card_pos_of_card_blockSystem_pos
      (fun j ↦ (h.dimension_bounds.1 j).1) s)).1
  let : ∀ s, DecidableEq (Z s) := fun _ ↦ Classical.decEq _
  obtain ⟨c, hTP, hd, rfl, hu, hdim⟩ := h
  obtain ⟨c', hu', hTP', hd', hB', hm'⟩ := exists_unblock_circuit hM hq c hu hTP hd
  exact ⟨c', hTP', hd', hm', hu', hB' B hdim⟩

/-- **Compiling a bounded blocked protocol to the original physical-port ring.** For `2 ≤ M`,
`1 ≤ q`, and `B ≤ d ^ k`, a `B`-bounded depth-`T` protocol `Φ` on `Geometry.ring M` compiles
between sitewise wire codes `a, b` on `Geometry.portRing (M * q) (2 * k + 1)` to a unitary dilation
with port dimension `d` outside `D` and intersite depth
`2 * k * max (2 * (q - 1)) (q * T + (q - 1))`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289; Prop. 2, p. 8). -/
theorem IsBoundedProtocol.unblock_portRing_of_code {k d B T : ℕ} [NeZero d] (hM : 2 ≤ M)
    (hq : 1 ≤ q) (hB : B ≤ d ^ k) (h : IsBoundedProtocol (Geometry.ring M) B T Φ)
    (a : ∀ s, X s ↪ blockSystem Prod.fst (Qudits (Fin (M * q) × Fin (2 * k + 1)) d) s)
    (b : ∀ s, Z s ↪ blockSystem Prod.fst (Qudits (Fin (M * q) × Fin (2 * k + 1)) d) s)
    (D : Finset (Fin (M * q) × Fin (2 * k + 1))) (hD : ∀ i, ∃ w, (i, w) ∈ D) :
    ∃ Φ', IsUnitaryDilation (Geometry.portRing (M * q) (2 * k + 1)) D d
        (2 * k * max (2 * (q - 1)) (q * T + (q - 1))) Φ' ∧
      Φ' ∘ₗ (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin (M * q) × Fin (2 * k + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring (M * q)) a).map KrausGate.ev =
        (reindexAlgEquiv ℂ ℂ
          (blockConfigEquiv Prod.fst (Qudits (Fin (M * q) × Fin (2 * k + 1)) d))).toLinearMap ∘ₗ
          (encodeCircuit (Geometry.ring (M * q)) b).map KrausGate.ev ∘ₗ
          ((reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat Z)).toLinearMap ∘ₗ Φ ∘ₗ
            (reindexAlgEquiv ℂ ℂ (blockConfigEquiv Fin.divNat X).symm).toLinearMap) :=
  (h.unblock_ring hM hq).exists_portRing_of_code (by nlinarith) hB a b D hD
end WithDecEq

/-- **Unblocking an exact conversion on the ring.** If the `q`-blocked state `ρ` converts into the
`q`-blocked state `σ` in depth `T` on `Geometry.ring M` (`2 ≤ M`, `1 ≤ q`), then `ρ` converts into
`σ` on `Geometry.ring (M * q)` in depth `max (2 * (q - 1)) (q * T + (q - 1))`
(arXiv:2103.13367v3, Supplemental Material, `main.tex`, lines 287–289). -/
theorem IsConversion.unblock_ring {T : ℕ} (hM : 2 ≤ M) (hq : 1 ≤ q) [∀ s, Nonempty (X s)]
    {ρ : Matrix (Config X) (Config X) ℂ} {σ : Matrix (Config Z) (Config Z) ℂ}
    (h : IsConversion (Geometry.ring M) T
      (reindex (blockConfigEquiv Fin.divNat X).symm (blockConfigEquiv Fin.divNat X).symm ρ)
      (reindex (blockConfigEquiv Fin.divNat Z).symm (blockConfigEquiv Fin.divNat Z).symm σ)) :
    IsConversion (Geometry.ring (M * q)) (max (2 * (q - 1)) (q * T + (q - 1))) ρ σ := by
  classical
  obtain ⟨Φ, hΦ, hEq⟩ := h; refine ⟨_, hΦ.unblock_ring hM hq, ?_⟩
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, coe_reindexAlgEquiv]
  rw [hEq]; simp [reindex_apply]
end UnblockProtocol

end QuantumCircuit
