/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Algebra.OperatorSchmidt.Basic
import QICLean.Circuit.Core.Circuit
import QICLean.Circuit.Core.Cost
import QICLean.Circuit.Core.Dimension
import QICLean.Circuit.Geometry.Port
import QICLean.ManyBody.Sites.CutMatrix

/-!
# Cut Schmidt-rank light cones on port geometries

On `Geometry.portRing` and `Geometry.portChain` with physical ports of dimension `d` and arbitrary
local ancillas at every site, whole-site operations have cost `0` and preserve cut Schmidt rank
across every site-aligned cut, while each intersite 2-qudit gate crossing the cut multiplies the
state Schmidt rank (and operator Schmidt rank) by at most `d ^ 2`, completely independently of all
local ancilla dimensions.

A depth-`T` fixed-physical-qudit circuit with arbitrary local ancillas therefore creates Schmidt
rank at most `d ^ (2 * T)` across any prefix cut of `portChain` (one boundary cut) and at most
`d ^ (4 * T)` across any interval cut of `portRing` (two boundary cuts).

## Main definitions

* `QuantumCircuit.Geometry.portChain` — open chain with port wire `0` and `W` wires per site.
* `QuantumCircuit.portWires`, `QuantumCircuit.siteCut`, `QuantumCircuit.prefixSites`,
  `QuantumCircuit.intervalSites` — physical port wires and site-aligned cuts.
* `QuantumCircuit.Layer.crossingLeftSites` — cut sites belonging to crossing cells of a layer.

## Main results

* `QuantumCircuit.Layer.cutRank_kraus_mulVec_le`,
  `QuantumCircuit.Layer.operatorSchmidtRank_cutOperator_kraus_le`,
  `QuantumCircuit.Layer.cutRank_kraus_mulVec_le_of_depth_zero` — general layer light cone and
  depth-`0` cut-rank preservation.
* `QuantumCircuit.Circuit.cutRank_kraus_mulVec_le_portChain`,
  `QuantumCircuit.Circuit.cutRank_kraus_mulVec_le_portRing`,
  `QuantumCircuit.Circuit.operatorSchmidtRank_kraus_le_portChain`,
  `QuantumCircuit.Circuit.operatorSchmidtRank_kraus_le_portRing` — `d ^ (2 * T)` and `d ^ (4 * T)`
  state and operator Schmidt-rank light cones independent of local ancilla dimensions.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, Supplemental Material, proof of Proposition 2,
  p. 8.
-/

open Matrix ManyBody
open scoped Kronecker BigOperators

namespace QuantumCircuit

/-! ### Port geometries and site-aligned cuts -/

namespace Geometry

/-- Open chain of `N` sites with `W` wires per site and physical port at wire `0`: `inl i` is all
wires of site `i` (cost `0`) and `inr j` is the port pair of sites `j, j + 1` (cost `1`).
Source: arXiv:2103.13367, Supplement, proof of Proposition 2, p. 8. -/
def portChain (N W : ℕ) [NeZero W] : Geometry (Fin N × Fin W) where
  Cell := Fin N ⊕ Fin (N - 1)
  cell
    | .inl i => {i} ×ˢ Finset.univ
    | .inr j => {(⟨j.val, by omega⟩, 0), (⟨j.val + 1, by omega⟩, 0)}
  cost
    | .inl _ => 0
    | .inr _ => 1

variable {N W : ℕ} [NeZero W]

@[simp] theorem portChain_cell_inl (i : Fin N) :
    (portChain N W).cell (.inl i) = {i} ×ˢ Finset.univ := rfl

@[simp] theorem portChain_cell_inr (j : Fin (N - 1)) :
    (portChain N W).cell (.inr j) =
      {(⟨j.val, by omega⟩, 0), (⟨j.val + 1, by omega⟩, 0)} := rfl

@[simp] theorem portChain_cost_inl (i : Fin N) : (portChain N W).cost (.inl i) = 0 := rfl

@[simp] theorem portChain_cost_inr (j : Fin (N - 1)) : (portChain N W).cost (.inr j) = 1 := rfl

end Geometry

/-- The physical port wires `(i, 0)` across all `N` sites. -/
def portWires (N W : ℕ) [NeZero W] : Finset (Fin N × Fin W) :=
  Finset.univ.filter fun w ↦ w.2 = 0

/-- The wire cut consisting of all wires (port and onsite ancillas) of the sites in `I`. -/
def siteCut {N : ℕ} (I : Finset (Fin N)) (W : ℕ) : Finset (Fin N × Fin W) := I ×ˢ Finset.univ

/-- The prefix `{i : Fin N | i < m}` of sites. -/
def prefixSites (N m : ℕ) : Finset (Fin N) := Finset.univ.filter fun i ↦ i.val < m

/-- The interval `{i : Fin N | a ≤ i ∧ i < b}` of sites. -/
def intervalSites (N a b : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ a ≤ i.val ∧ i.val < b

@[simp] theorem mem_portWires {N W : ℕ} [NeZero W] {w : Fin N × Fin W} :
    w ∈ portWires N W ↔ w.2 = 0 := by simp [portWires]

@[simp] theorem mem_siteCut {N W : ℕ} {I : Finset (Fin N)} {w : Fin N × Fin W} :
    w ∈ siteCut I W ↔ w.1 ∈ I := by simp [siteCut]

@[simp] theorem mem_prefixSites {N m : ℕ} {i : Fin N} :
    i ∈ prefixSites N m ↔ i.val < m := by simp [prefixSites]

@[simp] theorem mem_intervalSites {N a b : ℕ} {i : Fin N} :
    i ∈ intervalSites N a b ↔ a ≤ i.val ∧ i.val < b := by simp [intervalSites]

theorem intervalSites_zero (N m : ℕ) : intervalSites N 0 m = prefixSites N m := by
  ext i; simp [intervalSites, prefixSites]

/-! ### Rectangular Kronecker decompositions and cut-rank growth -/

section RectSchmidt

private def HasRectSchmidtDecomp {m m' n n' : Type*}
    (K : Matrix (m' × n') (m × n) ℂ) (r : ℕ) : Prop :=
  ∃ (L : Fin r → Matrix m' m ℂ) (R : Fin r → Matrix n' n ℂ), K = ∑ t, L t ⊗ₖ R t

private theorem hasRectSchmidtDecomp_mono {m m' n n' : Type*}
    {K : Matrix (m' × n') (m × n) ℂ} {r s : ℕ}
    (h : HasRectSchmidtDecomp K r) (hrs : r ≤ s) : HasRectSchmidtDecomp K s := by
  classical
  obtain ⟨L, R, rfl⟩ := h
  refine ⟨fun t ↦ if ht : t.val < r then L ⟨t.val, ht⟩ else 0,
    fun t ↦ if ht : t.val < r then R ⟨t.val, ht⟩ else 0,
    Fintype.sum_of_injective (Fin.castLE hrs) (Fin.castLE_injective hrs) _ _
      (fun t ht ↦ by simp [show ¬ t.val < r from fun h ↦ ht ⟨⟨t.val, h⟩, Fin.ext rfl⟩])
      fun t ↦ by simp [t.isLt]⟩

private theorem hasRectSchmidtDecomp_mul {m m' m'' n n' n'' : Type*}
    [Fintype m'] [Fintype n'] {K₂ : Matrix (m'' × n'') (m' × n') ℂ}
    {K₁ : Matrix (m' × n') (m × n) ℂ} {r₂ r₁ : ℕ}
    (h₂ : HasRectSchmidtDecomp K₂ r₂) (h₁ : HasRectSchmidtDecomp K₁ r₁) :
    HasRectSchmidtDecomp (K₂ * K₁) (r₂ * r₁) := by
  obtain ⟨L₂, R₂, rfl⟩ := h₂; obtain ⟨L₁, R₁, rfl⟩ := h₁
  refine ⟨fun t ↦ L₂ (finProdFinEquiv.symm t).1 * L₁ (finProdFinEquiv.symm t).2,
    fun t ↦ R₂ (finProdFinEquiv.symm t).1 * R₁ (finProdFinEquiv.symm t).2, ?_⟩
  rw [Equiv.sum_comp finProdFinEquiv.symm
      (fun t : Fin r₂ × Fin r₁ ↦ (L₂ t.1 * L₁ t.2) ⊗ₖ (R₂ t.1 * R₁ t.2)),
    Fintype.sum_prod_type]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_kronecker_mul]; exact Finset.sum_comm

private theorem rank_sum_le {m n ι : Type*} [Finite n] (s : Finset ι)
    (A : ι → Matrix m n ℂ) : (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  let : Fintype n := Fintype.ofFinite n
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsub : LinearMap.range (A a + ∑ x ∈ s, A x).mulVecLin ≤
        LinearMap.range (A a).mulVecLin ⊔ LinearMap.range (∑ x ∈ s, A x).mulVecLin := by
      rintro _ ⟨v, rfl⟩; rw [Matrix.mulVecLin_add, LinearMap.add_apply]
      exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (A a).mulVecLin) (LinearMap.range (∑ x ∈ s, A x).mulVecLin)
    have hadd : (A a + ∑ x ∈ s, A x).rank ≤ (A a).rank + (∑ x ∈ s, A x).rank := by
      rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
        ← Matrix.finrank_range_mulVecLin]
      refine (Submodule.finrank_mono hsub).trans ?_
      omega
    exact hadd.trans (Nat.add_le_add_left ih _)

private theorem cutRank_mulVec_le_of_hasRectSchmidtDecomp {S : Type*} [Fintype S] [DecidableEq S]
    {X Y : S → Type*} [∀ s, Fintype (X s)] [∀ s, Finite (Y s)]
    {A : Finset S} {K : Matrix (Config Y) (Config X) ℂ} {r : ℕ}
    (hK : HasRectSchmidtDecomp (reindex (cutEquiv Y A) (cutEquiv X A) K) r)
    (ψ : Config X → ℂ) : cutRank A (K *ᵥ ψ) ≤ r * cutRank A ψ := by
  classical
  let (s : S) : Fintype (Y s) := Fintype.ofFinite (Y s)
  obtain ⟨L, R, hdecomp⟩ := hK
  have hKeq : K = ∑ t : Fin r, (reindex (cutEquiv Y A) (cutEquiv X A)).symm (L t ⊗ₖ R t) := by
    ext y x
    have h := congrFun (congrFun hdecomp (cutEquiv Y A y)) (cutEquiv X A x)
    rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    simpa [reindex_apply, Matrix.sum_apply] using h
  have hcut : cutMatrix A (K *ᵥ ψ) = ∑ t : Fin r, L t * cutMatrix A ψ * (R t)ᵀ := by
    rw [hKeq, sum_mulVec]
    have hadd (s : Finset (Fin r)) (f : Fin r → Config Y → ℂ) :
        cutMatrix A (∑ t ∈ s, f t) = ∑ t ∈ s, cutMatrix A (f t) := by
      induction s using Finset.induction_on with
      | empty => ext _ _; simp [cutMatrix_apply]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cutMatrix_add, ih]
    rw [hadd]
    exact Finset.sum_congr rfl fun t _ ↦ cutMatrix_mulVec_of_cutOperator_eq_kronecker (by simp) ψ
  rw [cutRank, hcut]
  calc (∑ t : Fin r, L t * cutMatrix A ψ * (R t)ᵀ).rank
      ≤ ∑ t : Fin r, (L t * cutMatrix A ψ * (R t)ᵀ).rank := rank_sum_le _ _
    _ ≤ ∑ _ : Fin r, cutRank A ψ :=
        Finset.sum_le_sum fun t _ ↦ (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    _ = r * cutRank A ψ := by simp

end RectSchmidt

/-! ### General layer cut-rank light cones -/

section LayerLightCone

variable {S : Type} [DecidableEq S] {Γ : Geometry S}
  {G : Finset S → (S → Type) → (S → Type) → Type 1}

/-- The sites inside `A` belonging to cells of `L` that cross the cut `A`. -/
def Layer.crossingLeftSites [Fintype S] [GateFamily G] {X Y : S → Type}
    (L : Layer Γ G X Y) (A : Finset S) : Finset S :=
  (L.cells.filter fun b ↦ (Γ.cell b ∩ A).Nonempty ∧ (Γ.cell b \ A).Nonempty).biUnion
    fun b ↦ Γ.cell b ∩ A

theorem Layer.crossingLeftSites_subset [Fintype S] [GateFamily G] {X Y : S → Type}
    (L : Layer Γ G X Y) (A : Finset S) : L.crossingLeftSites A ⊆ A := fun _ hv ↦ by
  obtain ⟨_, -, hvb⟩ := Finset.mem_biUnion.mp hv; exact (Finset.mem_inter.mp hvb).2

variable [Fintype S] [GateFamily G]

private theorem Layer.hasRectSchmidtDecomp_kraus (ev : Interpretation G)
    {X Y : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (L : Layer Γ G X Y) (A : Finset S) (i : L.Index) :
    HasRectSchmidtDecomp (reindex (cutEquiv Y A) (cutEquiv X A) (L.kraus ev i))
      (∏ v ∈ L.crossingLeftSites A, Fintype.card (Y v) * Fintype.card (X v)) := by
  classical
  set U := L.crossingLeftSites A; have hUA : U ⊆ A := L.crossingLeftSites_subset A
  let isIn (β : L.Block) : Prop := L.region β ⊆ A
  let isOut (β : L.Block) : Prop := ¬ isIn β ∧ Disjoint (L.region β) A
  let isCross (β : L.Block) : Prop := ¬ isIn β ∧ ¬ Disjoint (L.region β) A
  have hcross : ∀ β : L.Block, isCross β → ∀ v ∈ L.region β, v ∈ A → v ∈ U := by
    rintro (b | s) hβ v hv hvA
    · refine Finset.mem_biUnion.mpr ⟨b.val, Finset.mem_filter.mpr ⟨b.property,
        ⟨v, Finset.mem_inter.mpr ⟨hv, hvA⟩⟩, ?_⟩, Finset.mem_inter.mpr ⟨hv, hvA⟩⟩
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hβ.1 h
    · exact (hβ.1 (Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp hv ▸ hvA))).elim
  let j := L.indexEquiv i
  let sIn := Finset.univ.filter isIn
  let sOut := Finset.univ.filter isOut
  let sCross := Finset.univ.filter isCross
  let FinM (σ' : RegionConfig Y A) (σ : RegionConfig X A) : ℂ :=
    ∏ β ∈ sIn.attach, L.blockKraus ev β.val (j β.val)
      (fun v ↦ σ' ⟨v.val, (Finset.mem_filter.mp β.property).2 v.property⟩)
      (fun v ↦ σ ⟨v.val, (Finset.mem_filter.mp β.property).2 v.property⟩)
  let FoutM (τ' : ComplConfig Y A) (τ : ComplConfig X A) : ℂ :=
    ∏ β ∈ sOut.attach, L.blockKraus ev β.val (j β.val)
      (fun v ↦ τ' ⟨v.val, Finset.disjoint_left.mp (Finset.mem_filter.mp β.property).2.2 v.property⟩)
      (fun v ↦ τ ⟨v.val, Finset.disjoint_left.mp (Finset.mem_filter.mp β.property).2.2 v.property⟩)
  let GM (u' : RegionConfig Y U) (u : RegionConfig X U)
      (τ' : ComplConfig Y A) (τ : ComplConfig X A) : ℂ :=
    ∏ β ∈ sCross.attach, L.blockKraus ev β.val (j β.val)
      (fun v ↦ if hv : v.val ∈ A then
        u' ⟨v.val, hcross β.val (Finset.mem_filter.mp β.property).2 v.val v.property hv⟩
      else τ' ⟨v.val, hv⟩)
      (fun v ↦ if hv : v.val ∈ A then
        u ⟨v.val, hcross β.val (Finset.mem_filter.mp β.property).2 v.val v.property hv⟩
      else τ ⟨v.val, hv⟩)
  let ι := RegionConfig Y U × RegionConfig X U
  have hcard : Fintype.card ι = ∏ v ∈ U, Fintype.card (Y v) * Fintype.card (X v) := by
    rw [Fintype.card_prod, card_regionConfig, card_regionConfig, Finset.prod_mul_distrib]
  let e' : Fin (∏ v ∈ U, Fintype.card (Y v) * Fintype.card (X v)) ≃ ι :=
    (Equiv.cast (congrArg Fin hcard.symm)).trans (Fintype.equivFin ι).symm
  refine ⟨fun t σ' σ ↦
      if (fun v : {v // v ∈ U} ↦ σ' ⟨v.val, hUA v.property⟩) = (e' t).1 ∧
          (fun v : {v // v ∈ U} ↦ σ ⟨v.val, hUA v.property⟩) = (e' t).2
      then FinM σ' σ else 0,
    fun t τ' τ ↦ GM (e' t).1 (e' t).2 τ' τ * FoutM τ' τ, ?_⟩
  ext ⟨σ', τ'⟩ ⟨σ, τ⟩
  rw [Matrix.sum_apply]
  let p₀ : ι := (fun v ↦ σ' ⟨v.val, hUA v.property⟩, fun v ↦ σ ⟨v.val, hUA v.property⟩)
  have hrhs : (∑ t : Fin (∏ v ∈ U, Fintype.card (Y v) * Fintype.card (X v)),
      ((if p₀.1 = (e' t).1 ∧ p₀.2 = (e' t).2 then FinM σ' σ else 0) *
        (GM (e' t).1 (e' t).2 τ' τ * FoutM τ' τ))) =
      FinM σ' σ * (GM p₀.1 p₀.2 τ' τ * FoutM τ' τ) := by
    rw [e'.sum_comp (fun p : ι ↦ (if p₀.1 = p.1 ∧ p₀.2 = p.2 then FinM σ' σ else 0) *
        (GM p.1 p.2 τ' τ * FoutM τ' τ)), Finset.sum_eq_single p₀]
    · simp
    · intro p _ hp
      have hne : ¬ (p₀.1 = p.1 ∧ p₀.2 = p.2) :=
        fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1.symm h2.symm)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  change reindex (cutEquiv Y A) (cutEquiv X A) (L.kraus ev i) (σ', τ') (σ, τ) =
    ∑ t, (if p₀.1 = (e' t).1 ∧ p₀.2 = (e' t).2 then FinM σ' σ else 0) *
      (GM (e' t).1 (e' t).2 τ' τ * FoutM τ' τ)
  rw [hrhs, reindex_apply, submatrix_apply, L.kraus_apply_eq_prod]
  let f (β : L.Block) : ℂ := L.blockKraus ev β (j β)
    (fun v ↦ (cutEquiv Y A).symm (σ', τ') v) (fun v ↦ (cutEquiv X A).symm (σ, τ) v)
  have hpart : (∏ β : L.Block, f β) =
      (∏ β ∈ sIn, f β) * ((∏ β ∈ sCross, f β) * (∏ β ∈ sOut, f β)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ isIn f,
      ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (fun β ↦ ¬ isIn β))
        (fun β ↦ Disjoint (L.region β) A) f,
      Finset.filter_filter, Finset.filter_filter, mul_comm (∏ β ∈ sOut, f β)]
  change (∏ β : L.Block, f β) = _; rw [hpart]
  congr 1
  · rw [← Finset.prod_attach sIn f]; refine Finset.prod_congr rfl fun β _ ↦ ?_
    dsimp only [f]; congr 1 <;> funext v
    · exact cutEquiv_symm_apply_mem σ' τ' ((Finset.mem_filter.mp β.property).2 v.property)
    · exact cutEquiv_symm_apply_mem σ τ ((Finset.mem_filter.mp β.property).2 v.property)
  · congr 1
    · rw [← Finset.prod_attach sCross f]
      exact Finset.prod_congr rfl fun β _ ↦ rfl
    · rw [← Finset.prod_attach sOut f]; refine Finset.prod_congr rfl fun β _ ↦ ?_
      dsimp only [f]; congr 1 <;> funext v
      · exact cutEquiv_symm_apply_not_mem σ' τ'
          (Finset.disjoint_left.mp (Finset.mem_filter.mp β.property).2.2 v.property)
      · exact cutEquiv_symm_apply_not_mem σ τ
          (Finset.disjoint_left.mp (Finset.mem_filter.mp β.property).2.2 v.property)

/-- **General cut Schmidt-rank light cone for a layer.** -/
theorem Layer.cutRank_kraus_mulVec_le (ev : Interpretation G)
    {X Y : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (L : Layer Γ G X Y) (A : Finset S) (i : L.Index) (ψ : Config X → ℂ) :
    cutRank A (L.kraus ev i *ᵥ ψ) ≤
      (∏ v ∈ L.crossingLeftSites A, Fintype.card (Y v) * Fintype.card (X v)) * cutRank A ψ :=
  cutRank_mulVec_le_of_hasRectSchmidtDecomp (L.hasRectSchmidtDecomp_kraus ev A i) ψ

/-- **Operator Schmidt rank of a single square layer across a cut.** -/
theorem Layer.operatorSchmidtRank_cutOperator_kraus_le (ev : Interpretation G)
    {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (L : Layer Γ G X X) (A : Finset S) (i : L.Index) :
    Matrix.operatorSchmidtRank (reindex (cutEquiv X A) (cutEquiv X A) (L.kraus ev i)) ≤
      ∏ v ∈ L.crossingLeftSites A, Fintype.card (X v) ^ 2 := by
  have h := L.hasRectSchmidtDecomp_kraus ev A i; simp_rw [← sq] at h
  exact Matrix.operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition h

/-- **Onsite / depth-`0` layers preserve cut Schmidt rank.** -/
theorem Layer.cutRank_kraus_mulVec_le_of_depth_zero (ev : Interpretation G)
    {X Y : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (L : Layer Γ G X Y) (A : Finset S)
    (hcross : ∀ b : Γ.Cell,
      (Γ.cell b ∩ A).Nonempty → (Γ.cell b \ A).Nonempty → 0 < Γ.cost b)
    (hdepth : L.depth = 0) (i : L.Index) (ψ : Config X → ℂ) :
    cutRank A (L.kraus ev i *ᵥ ψ) ≤ cutRank A ψ := by
  have hempty : L.crossingLeftSites A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hv ↦ by
    obtain ⟨b, hb, -⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hbL, h1, h2⟩ := Finset.mem_filter.mp hb
    have hne : (L.cells.filter fun c ↦ 0 < Γ.cost c).Nonempty :=
      ⟨b, Finset.mem_filter.mpr ⟨hbL, hcross b h1 h2⟩⟩
    simp [Layer.depth, hne] at hdepth
  simpa [hempty] using L.cutRank_kraus_mulVec_le ev A i ψ

end LayerLightCone

/-! ### Port-chain and port-ring cut Schmidt-rank light cones -/

section PortLightCone

variable {N W d : ℕ} [NeZero W] [NeZero d]
  {G : Finset (Fin N × Fin W) →
    (Fin N × Fin W → Type) → (Fin N × Fin W → Type) → Type 1}
  [GateFamily G]

omit [NeZero W] in
private theorem not_cross_wholeSite {I : Finset (Fin N)} (i : Fin N)
    (h1 : (({i} ×ˢ (Finset.univ : Finset (Fin W))) ∩ siteCut I W).Nonempty)
    (h2 : (({i} ×ˢ (Finset.univ : Finset (Fin W))) \ siteCut I W).Nonempty) : False := by
  obtain ⟨_, hw₁⟩ := h1; obtain ⟨_, hw₂⟩ := h2
  rw [Finset.mem_inter, Finset.mem_product, Finset.mem_singleton, mem_siteCut] at hw₁
  rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_singleton, mem_siteCut] at hw₂
  exact hw₂.2 (hw₂.1.1.symm ▸ hw₁.1.1 ▸ hw₁.2)

private theorem portPair_inter_siteCut {I : Finset (Fin N)} {p q : Fin N}
    (h1 : (({(p, (0 : Fin W)), (q, 0)} : Finset _) ∩ siteCut I W).Nonempty)
    (h2 : (({(p, (0 : Fin W)), (q, 0)} : Finset _) \ siteCut I W).Nonempty) :
    (p ∈ I ∧ q ∉ I ∧ ({(p, (0 : Fin W)), (q, 0)} : Finset _) ∩ siteCut I W = {(p, 0)}) ∨
    (p ∉ I ∧ q ∈ I ∧
      ({(p, (0 : Fin W)), (q, 0)} : Finset _) ∩ siteCut I W = {(q, 0)}) := by
  by_cases hp : p ∈ I <;> by_cases hq : q ∈ I
  · obtain ⟨w, hw⟩ := h2
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, mem_siteCut] at hw
    rcases hw.1 with rfl | rfl <;> exact absurd (by assumption) hw.2
  · left; refine ⟨hp, hq, by
      ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, mem_siteCut]
      exact ⟨fun ⟨h, hw⟩ ↦ h.elim id fun h' ↦ by rw [h'] at hw; exact absurd hw hq,
        fun h ↦ ⟨Or.inl h, h ▸ hp⟩⟩⟩
  · right; refine ⟨hp, hq, by
      ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, mem_siteCut]
      exact ⟨fun ⟨h, hw⟩ ↦ h.elim (fun h' ↦ by rw [h'] at hw; exact absurd hw hp) id,
        fun h ↦ ⟨Or.inr h, h ▸ hq⟩⟩⟩
  · obtain ⟨w, hw⟩ := h1
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, mem_siteCut] at hw
    rcases hw.1 with rfl | rfl <;> exact absurd hw.2 (by assumption)

omit [NeZero W] in
private theorem crossingLeftSites_card_of_cost_pos {Γ : Geometry (Fin N × Fin W)}
    {X Y : Fin N × Fin W → Type} (L : Layer Γ G X Y) (A : Finset (Fin N × Fin W)) (K : ℕ)
    (hpos : ∀ b : Γ.Cell,
      (Γ.cell b ∩ A).Nonempty → (Γ.cell b \ A).Nonempty → 0 < Γ.cost b)
    (hcard : (L.crossingLeftSites A).card ≤ K) :
    (L.crossingLeftSites A).card ≤ K * L.depth := by
  by_cases hne : (L.crossingLeftSites A).Nonempty
  · obtain ⟨_, hw₀⟩ := hne; obtain ⟨b₀, hb₀, -⟩ := Finset.mem_biUnion.mp hw₀
    obtain ⟨hbL, h1, h2⟩ := Finset.mem_filter.mp hb₀
    have hp : (L.cells.filter fun c ↦ 0 < Γ.cost c).Nonempty :=
      ⟨b₀, Finset.mem_filter.mpr ⟨hbL, hpos b₀ h1 h2⟩⟩
    simpa [Layer.depth, hp] using hcard
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty]; exact Nat.zero_le _

private theorem crossingLeftSites_portChain_subset {X Y : Fin N × Fin W → Type}
    (L : Layer (Geometry.portChain N W) G X Y) (m : ℕ) :
    L.crossingLeftSites (siteCut (prefixSites N m) W) ⊆ portWires N W ∧
      (L.crossingLeftSites (siteCut (prefixSites N m) W)).card ≤ 1 * L.depth := by
  set A := siteCut (prefixSites N m) W
  have hsub : ∀ b : (Geometry.portChain N W).Cell,
      ((Geometry.portChain N W).cell b ∩ A).Nonempty →
      ((Geometry.portChain N W).cell b \ A).Nonempty →
      ∃ j : Fin (N - 1), b = .inr j ∧ j.val + 1 = m ∧
        (Geometry.portChain N W).cell b ∩ A = {(⟨j.val, by omega⟩, 0)} := by
    rintro (i | j) h1 h2
    · exact (not_cross_wholeSite i h1 h2).elim
    · rcases portPair_inter_siteCut h1 h2 with ⟨hp, hq, heq⟩ | ⟨hp, hq, _⟩ <;>
        simp only [mem_prefixSites] at hp hq
      · exact ⟨j, rfl, by omega, heq⟩
      · omega
  refine ⟨fun w hw ↦ ?_, crossingLeftSites_card_of_cost_pos L A 1
    (fun b h1 h2 ↦ by obtain ⟨j, rfl, -, -⟩ := hsub b h1 h2; exact Nat.one_pos)
    (Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_)⟩
  · obtain ⟨b, hb, hwb⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨_, rfl, -, heq⟩ :=
      hsub b (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp hb).2.2
    rw [heq, Finset.mem_singleton] at hwb; subst hwb; simp
  · obtain ⟨b₁, hb₁, h₁⟩ := Finset.mem_biUnion.mp hw₁
    obtain ⟨b₂, hb₂, h₂⟩ := Finset.mem_biUnion.mp hw₂
    obtain ⟨_, rfl, hj₁, e₁⟩ :=
      hsub b₁ (Finset.mem_filter.mp hb₁).2.1 (Finset.mem_filter.mp hb₁).2.2
    obtain ⟨_, rfl, hj₂, e₂⟩ :=
      hsub b₂ (Finset.mem_filter.mp hb₂).2.1 (Finset.mem_filter.mp hb₂).2.2
    rw [e₁, Finset.mem_singleton] at h₁; rw [e₂, Finset.mem_singleton] at h₂
    subst h₁; subst h₂; ext <;> simp; omega

private theorem crossingLeftSites_portRing_subset {X Y : Fin N × Fin W → Type}
    (L : Layer (Geometry.portRing N W) G X Y) (a b : ℕ) :
    L.crossingLeftSites (siteCut (intervalSites N a b) W) ⊆ portWires N W ∧
      (L.crossingLeftSites (siteCut (intervalSites N a b) W)).card ≤ 2 * L.depth := by
  set I := intervalSites N a b; set A := siteCut I W
  have hcell : ∀ c : (Geometry.portRing N W).Cell,
      ((Geometry.portRing N W).cell c ∩ A).Nonempty →
      ((Geometry.portRing N W).cell c \ A).Nonempty →
      ∃ j : Fin N, c = .inr j ∧
        ((j ∈ I ∧ finRotate N j ∉ I ∧ (Geometry.portRing N W).cell c ∩ A = {(j, 0)}) ∨
         (j ∉ I ∧ finRotate N j ∈ I ∧
            (Geometry.portRing N W).cell c ∩ A = {(finRotate N j, 0)})) := by
    rintro (i | j) h1 h2
    · exact (not_cross_wholeSite i h1 h2).elim
    · exact ⟨j, rfl, portPair_inter_siteCut h1 h2⟩
  refine ⟨fun w hw ↦ ?_, crossingLeftSites_card_of_cost_pos L A 2
    (fun c h1 h2 ↦ by obtain ⟨j, rfl, -⟩ := hcell c h1 h2; exact Nat.one_pos) ?_⟩
  · obtain ⟨c, hc, hwc⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨_, rfl, ⟨-, -, heq⟩ | ⟨-, -, heq⟩⟩ :=
      hcell c (Finset.mem_filter.mp hc).2.1 (Finset.mem_filter.mp hc).2.2 <;>
      · rw [heq, Finset.mem_singleton] at hwc; subst hwc; simp
  · have hrot (x : Fin N) : (finRotate N x).val = if x.val + 1 = N then 0 else x.val + 1 := by
      have hN : 0 < N := Fin.pos x; obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      rw [finRotate_apply]
      by_cases hx : x.val + 1 = n + 1
      · rw [ite_eq_left hx, show x = Fin.last n from Fin.ext (by rw [Fin.val_last]; omega)]; simp
      · rw [ite_eq_right hx]
        rcases n with _ | n
        · omega
        · rw [Fin.val_add_one_of_lt (show x < Fin.last (n + 1) by simp [Fin.lt_def]; omega)]
    let S₁ : Finset (Fin N × Fin W) :=
      (Finset.univ.filter fun j : Fin N ↦ j ∈ I ∧ finRotate N j ∉ I).image fun j ↦ (j, 0)
    let S₂ : Finset (Fin N × Fin W) :=
      (Finset.univ.filter fun j : Fin N ↦ j ∉ I ∧ finRotate N j ∈ I).image
        fun j ↦ (finRotate N j, 0)
    have hS₁ : S₁.card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨-, hx1, hx2⟩ := Finset.mem_filter.mp hx
      obtain ⟨-, hy1, hy2⟩ := Finset.mem_filter.mp hy
      rw [mem_intervalSites] at hx1 hx2 hy1 hy2; rw [hrot] at hx2 hy2
      have hxy : x = y := Fin.ext <| by
        by_cases hxn : x.val + 1 = N <;> by_cases hyn : y.val + 1 = N <;>
          simp [hxn, hyn] at hx2 hy2 <;> omega
      rw [hxy]
    have hS₂ : S₂.card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨-, hx1, hx2⟩ := Finset.mem_filter.mp hx
      obtain ⟨-, hy1, hy2⟩ := Finset.mem_filter.mp hy
      rw [mem_intervalSites] at hx1 hx2 hy1 hy2; rw [hrot] at hx2 hy2
      have hxy : finRotate N x = finRotate N y := Fin.ext <| by
        rw [hrot, hrot]
        by_cases hxn : x.val + 1 = N <;> by_cases hyn : y.val + 1 = N <;>
          simp [hxn, hyn] at hx2 hy2 ⊢ <;> omega
      rw [hxy]
    have hcov : L.crossingLeftSites A ⊆ S₁ ∪ S₂ := fun w hw ↦ by
      obtain ⟨c, hc, hwc⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨j, rfl, ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩⟩ :=
        hcell c (Finset.mem_filter.mp hc).2.1 (Finset.mem_filter.mp hc).2.2
      · rw [e, Finset.mem_singleton] at hwc; subst hwc
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩)
      · rw [e, Finset.mem_singleton] at hwc; subst hwc
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩)
    exact (Finset.card_le_card hcov).trans ((Finset.card_union_le S₁ S₂).trans (by omega))

private theorem Circuit.hasRectSchmidtDecomp_kraus_of_crossing {Γ : Geometry (Fin N × Fin W)}
    (ev : Interpretation G) (A : Finset (Fin N × Fin W)) (K : ℕ)
    (hcross : ∀ {X Y : Fin N × Fin W → Type} (L : Layer Γ G X Y),
      L.crossingLeftSites A ⊆ portWires N W ∧ (L.crossingLeftSites A).card ≤ K * L.depth) :
    {X Z : Fin N × Fin W → Type} → [∀ s, Fintype (X s)] → [∀ s, DecidableEq (X s)] →
    (c : Circuit Γ G X Z) → c.IsDimBounded (portWires N W) d →
    ∀ p : c.Index, HasRectSchmidtDecomp
      (reindex (cutEquiv Z A) (cutEquiv X A) (c.kraus ev p)) (d ^ (2 * K * c.depth))
  | X, _, _, _, Circuit.done _, _, _ => by
    classical
    rw [show d ^ (2 * K * (Circuit.done X : Circuit Γ G X X).depth) = 1 by
      simp [Circuit.depth, Circuit.total]]
    exact ⟨fun _ ↦ 1, fun _ ↦ 1, by
      rw [Fin.sum_univ_one, one_kronecker_one, Circuit.kraus_done, reindex_apply,
        submatrix_one_equiv]⟩
  | X, Z, _, _, Circuit.step (Y := Y) L next, hdim, p => by
    have ih := Circuit.hasRectSchmidtDecomp_kraus_of_crossing ev A K hcross (next p.1)
      (hdim.2 p.1) p.2
    obtain ⟨hsub, hcard⟩ := hcross L
    have hprod : (∏ v ∈ L.crossingLeftSites A, Fintype.card (Y v) * Fintype.card (X v)) ≤
        d ^ (2 * K * L.depth) := by
      calc (∏ v ∈ L.crossingLeftSites A, Fintype.card (Y v) * Fintype.card (X v))
          ≤ ∏ _v ∈ L.crossingLeftSites A, (d * d) :=
            Finset.prod_le_prod fun v hv ↦ Nat.mul_le_mul
              (by rw [← Nat.card_eq_fintype_card]; exact ((hdim.2 p.1).input v (hsub hv)).2)
              (by rw [← Nat.card_eq_fintype_card]; exact (hdim.1 v (hsub hv)).2)
        _ = d ^ (2 * (L.crossingLeftSites A).card) := by rw [Finset.prod_const, ← sq, ← pow_mul]
        _ ≤ d ^ (2 * K * L.depth) := by
            rw [Nat.mul_assoc]
            exact Nat.pow_le_pow_right NeZero.one_le (Nat.mul_le_mul_left 2 hcard)
    have hL := hasRectSchmidtDecomp_mono (L.hasRectSchmidtDecomp_kraus ev A p.1) hprod
    have hEq : reindex (cutEquiv Z A) (cutEquiv X A) ((Circuit.step L next).kraus ev p) =
        reindex (cutEquiv Z A) (cutEquiv Y A) ((next p.1).kraus ev p.2) *
        reindex (cutEquiv Y A) (cutEquiv X A) (L.kraus ev p.1) := by
      change reindex (cutEquiv Z A) (cutEquiv X A) ((next p.1).kraus ev p.2 * L.kraus ev p.1) = _
      rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv]
    rw [hEq]
    refine hasRectSchmidtDecomp_mono (hasRectSchmidtDecomp_mul ih hL) ?_
    rw [← pow_add, Circuit.depth_step]
    have hle : (next p.1).depth ≤ Finset.univ.sup fun j ↦ (next j).depth :=
      Finset.le_sup (f := fun j ↦ (next j).depth) (Finset.mem_univ p.1)
    exact Nat.pow_le_pow_right NeZero.one_le
      (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (2 * K) (by omega))

/-- **Cut Schmidt-rank light cone on `portChain`:** depth-`T` fixed-physical-qudit circuits with
arbitrary local ancillas multiply Schmidt rank across any prefix cut by at most `d ^ (2 * T)`.
Source: arXiv:2103.13367, Supplement, proof of Proposition 2, p. 8. -/
theorem Circuit.cutRank_kraus_mulVec_le_portChain (ev : Interpretation G)
    {X Z : Fin N × Fin W → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Finite (Z s)] (c : Circuit (Geometry.portChain N W) G X Z)
    (hdim : c.IsDimBounded (portWires N W) d) (m : ℕ) (p : c.Index) (ψ : Config X → ℂ) :
    cutRank (siteCut (prefixSites N m) W) (c.kraus ev p *ᵥ ψ) ≤
      d ^ (2 * c.depth) * cutRank (siteCut (prefixSites N m) W) ψ := by
  let (s : Fin N × Fin W) : Fintype (Z s) := Fintype.ofFinite (Z s)
  simpa using cutRank_mulVec_le_of_hasRectSchmidtDecomp
    (c.hasRectSchmidtDecomp_kraus_of_crossing ev (siteCut (prefixSites N m) W) 1
      (fun L ↦ crossingLeftSites_portChain_subset L m) hdim p) ψ

/-- **Cut Schmidt-rank light cone on `portRing`:** depth-`T` fixed-physical-qudit circuits with
arbitrary local ancillas multiply Schmidt rank across any interval cut by at most `d ^ (4 * T)`.
Source: arXiv:2103.13367, Supplement, proof of Proposition 2, p. 8. -/
theorem Circuit.cutRank_kraus_mulVec_le_portRing (ev : Interpretation G)
    {X Z : Fin N × Fin W → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Finite (Z s)] (c : Circuit (Geometry.portRing N W) G X Z)
    (hdim : c.IsDimBounded (portWires N W) d) (a b : ℕ) (p : c.Index) (ψ : Config X → ℂ) :
    cutRank (siteCut (intervalSites N a b) W) (c.kraus ev p *ᵥ ψ) ≤
      d ^ (4 * c.depth) * cutRank (siteCut (intervalSites N a b) W) ψ := by
  let (s : Fin N × Fin W) : Fintype (Z s) := Fintype.ofFinite (Z s)
  simpa using cutRank_mulVec_le_of_hasRectSchmidtDecomp
    (c.hasRectSchmidtDecomp_kraus_of_crossing ev (siteCut (intervalSites N a b) W) 2
      (fun L ↦ crossingLeftSites_portRing_subset L a b) hdim p) ψ

/-- **Cut operator Schmidt-rank light cone on `portChain`.** -/
theorem Circuit.operatorSchmidtRank_kraus_le_portChain (ev : Interpretation G)
    {X : Fin N × Fin W → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (c : Circuit (Geometry.portChain N W) G X X) (hdim : c.IsDimBounded (portWires N W) d)
    (m : ℕ) (p : c.Index) :
    Matrix.operatorSchmidtRank
        (reindex (cutEquiv X (siteCut (prefixSites N m) W))
          (cutEquiv X (siteCut (prefixSites N m) W)) (c.kraus ev p)) ≤
      d ^ (2 * c.depth) := by
  simpa using Matrix.operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition
    (c.hasRectSchmidtDecomp_kraus_of_crossing ev (siteCut (prefixSites N m) W) 1
      (fun L ↦ crossingLeftSites_portChain_subset L m) hdim p)

/-- **Cut operator Schmidt-rank light cone on `portRing`.** -/
theorem Circuit.operatorSchmidtRank_kraus_le_portRing (ev : Interpretation G)
    {X : Fin N × Fin W → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (c : Circuit (Geometry.portRing N W) G X X) (hdim : c.IsDimBounded (portWires N W) d)
    (a b : ℕ) (p : c.Index) :
    Matrix.operatorSchmidtRank
        (reindex (cutEquiv X (siteCut (intervalSites N a b) W))
          (cutEquiv X (siteCut (intervalSites N a b) W)) (c.kraus ev p)) ≤
      d ^ (4 * c.depth) := by
  simpa using Matrix.operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition
    (c.hasRectSchmidtDecomp_kraus_of_crossing ev (siteCut (intervalSites N a b) W) 2
      (fun L ↦ crossingLeftSites_portRing_subset L a b) hdim p)

end PortLightCone

end QuantumCircuit
