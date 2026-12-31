/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.OperatorSchmidt.Basic
public import QICLean.Circuit.Core.Circuit
public import QICLean.Circuit.Core.Cost
public import QICLean.Circuit.Core.Dimension
public import QICLean.Circuit.Geometry.Port
public import QICLean.ManyBody.Sites.Block
public import QICLean.ManyBody.Sites.CutMatrix
public import QICLean.ManyBody.Sites.Lattice.Chain
import QICLean.Algebra.Matrix.MatrixRankBaseChange

/-!
# Cut Schmidt-rank light cones on port geometries

Across a cut `(A, Aᶜ)`, a Kraus operator of a layer acts on each side separately except at the
gates crossing the cut. Fixing the input and output of these gates on the side of `A` writes the
operator as a sum of `r` products `L ⊗ R`, where `r` is the product of the dimensions of the
crossing sites inside `A`. Such decompositions multiply under composition and pass to adjoints, and
their length bounds both the growth of the Schmidt rank of a vector and the operator Schmidt rank.
All bounds below are read off from this one decomposition.

On `Geometry.portRing` and `Geometry.portChain`, whole-site operations never cross a cut between
sites, and a gate on two ports crosses it at one port of dimension at most `d`. A depth-`T` circuit
with arbitrary local ancillas therefore multiplies the Schmidt rank by at most `d ^ (2 * T)` across
a prefix of `portChain`, and by at most `d ^ (2 * b * T)` across a set `S₀` of sites of `portRing`
with `b = ringBoundaryCount N S₀` boundary bonds; an interval has at most two. The bounds do not
depend on the dimensions of the ancillas.

## Main definitions

* `QuantumCircuit.Geometry.portChain` — open chain with port wire `0` and `W` wires per site.
* `QuantumCircuit.portWires`, `QuantumCircuit.siteCut` — physical port wires and site-aligned
  cuts (using `ManyBody.blockPreimage` and `ManyBody.interval`).
* `QuantumCircuit.Layer.crossingLeftSites` — cut sites belonging to crossing cells of a layer.
* `QuantumCircuit.ringBoundaryCount` — the number of ring bonds crossing a set of sites.

## Main results

* `QuantumCircuit.Layer.cutRank_kraus_mulVec_le`,
  `QuantumCircuit.Layer.cutRank_conjTranspose_kraus_mulVec_le`,
  `QuantumCircuit.Layer.operatorSchmidtRank_cutOperator_kraus_le`,
  `QuantumCircuit.Layer.cutRank_kraus_mulVec_le_of_depth_zero` — one layer.
* `QuantumCircuit.Circuit.cutSchmidtRank_portRing_le`,
  `QuantumCircuit.Circuit.cutSchmidtRank_portRing_conjTranspose_le` — the capacity of the ring
  across any set of sites, for a circuit and its adjoint.
* `QuantumCircuit.Circuit.cutRank_kraus_mulVec_le_portChain`,
  `QuantumCircuit.Circuit.cutRank_kraus_mulVec_le_portRing`,
  `QuantumCircuit.Circuit.operatorSchmidtRank_kraus_le_portChain`,
  `QuantumCircuit.Circuit.operatorSchmidtRank_kraus_le_portRing` — prefixes of the chain and
  intervals of the ring.

## References

* Piroli, Styliaris and Cirac, arXiv:2103.13367, Supplemental Material, proof of Proposition 2,
  p. 8.
-/

@[expose] public section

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

end Geometry

/-- The physical port wires `(i, 0)` across all `N` sites. -/
def portWires (N W : ℕ) [NeZero W] : Finset (Fin N × Fin W) :=
  Finset.univ.filter fun w ↦ w.2 = 0

/-- The wire cut consisting of all wires (port and onsite ancillas) of the sites in `I`. -/
abbrev siteCut {N : ℕ} (I : Finset (Fin N)) (W : ℕ) : Finset (Fin N × Fin W) :=
  blockPreimage Prod.fst I

@[simp] theorem mem_portWires {N W : ℕ} [NeZero W] {w : Fin N × Fin W} :
    w ∈ portWires N W ↔ w.2 = 0 := by simp [portWires]

@[simp] theorem mem_siteCut {N W : ℕ} {I : Finset (Fin N)} {w : Fin N × Fin W} :
    w ∈ siteCut I W ↔ w.1 ∈ I := by simp [siteCut]

/-! ### Rectangular Kronecker decompositions and cut-rank growth -/

section RectSchmidt

/-- `K` is a sum of at most `r` products `L t ⊗ R t`, for rectangular `K`. -/
private def HasRectSchmidtDecomp {m m' n n' : Type*}
    (K : Matrix (m' × n') (m × n) ℂ) (r : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (L : ι → Matrix m' m ℂ) (R : ι → Matrix n' n ℂ),
    Fintype.card ι ≤ r ∧ K = ∑ t, L t ⊗ₖ R t

private theorem HasRectSchmidtDecomp.mono {m m' n n' : Type*} {K : Matrix (m' × n') (m × n) ℂ}
    {r s : ℕ} (h : HasRectSchmidtDecomp K r) (hrs : r ≤ s) : HasRectSchmidtDecomp K s :=
  let ⟨ι, i, L, R, hr, hK⟩ := h
  ⟨ι, i, L, R, hr.trans hrs, hK⟩

private theorem HasRectSchmidtDecomp.mul {m m' m'' n n' n'' : Type*}
    [Fintype m'] [Fintype n'] {K₂ : Matrix (m'' × n'') (m' × n') ℂ}
    {K₁ : Matrix (m' × n') (m × n) ℂ} {r₂ r₁ : ℕ}
    (h₂ : HasRectSchmidtDecomp K₂ r₂) (h₁ : HasRectSchmidtDecomp K₁ r₁) :
    HasRectSchmidtDecomp (K₂ * K₁) (r₂ * r₁) := by
  obtain ⟨ι₂, _, L₂, R₂, hr₂, rfl⟩ := h₂
  obtain ⟨ι₁, _, L₁, R₁, hr₁, rfl⟩ := h₁
  refine ⟨ι₂ × ι₁, inferInstance, fun t ↦ L₂ t.1 * L₁ t.2, fun t ↦ R₂ t.1 * R₁ t.2,
    (Fintype.card_prod _ _).trans_le (Nat.mul_le_mul hr₂ hr₁), ?_⟩
  simp only [Fintype.sum_prod_type, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_kronecker_mul]
  exact Finset.sum_comm

private theorem HasRectSchmidtDecomp.conjTranspose {m m' n n' : Type*}
    {K : Matrix (m' × n') (m × n) ℂ} {r : ℕ} (h : HasRectSchmidtDecomp K r) :
    HasRectSchmidtDecomp Kᴴ r := by
  obtain ⟨ι, _, L, R, hr, rfl⟩ := h
  exact ⟨ι, inferInstance, fun t ↦ (L t)ᴴ, fun t ↦ (R t)ᴴ, hr, by
    simp only [conjTranspose_sum, conjTranspose_kronecker]⟩

private theorem HasRectSchmidtDecomp.operatorSchmidtRank_le {m n : Type*} [Fintype m] [Finite n]
    {K : Matrix (m × n) (m × n) ℂ} {r : ℕ} (h : HasRectSchmidtDecomp K r) :
    Matrix.operatorSchmidtRank K ≤ r := by
  obtain ⟨ι, _, L, R, hr, rfl⟩ := h
  exact (Matrix.operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition
    ⟨fun t ↦ L ((Fintype.equivFin ι).symm t), fun t ↦ R ((Fintype.equivFin ι).symm t),
      ((Fintype.equivFin ι).symm.sum_comp fun t ↦ L t ⊗ₖ R t).symm⟩).trans hr

/-- Each of the `r` products multiplies the cut matrix from the left and the right, so the cut
rank grows by the factor `r` at most. -/
private theorem HasRectSchmidtDecomp.cutRank_mulVec_le {S : Type*} [Fintype S] [DecidableEq S]
    {X Y : S → Type*} [∀ s, Fintype (X s)] [∀ s, Finite (Y s)]
    {A : Finset S} {K : Matrix (Config Y) (Config X) ℂ} {r : ℕ}
    (hK : HasRectSchmidtDecomp (reindex (cutEquiv Y A) (cutEquiv X A) K) r)
    (ψ : Config X → ℂ) : cutRank A (K *ᵥ ψ) ≤ r * cutRank A ψ := by
  classical
  let (s : S) : Fintype (Y s) := Fintype.ofFinite (Y s)
  obtain ⟨ι, _, L, R, hr, hdecomp⟩ := hK
  let P (t : ι) := (reindex (cutEquiv Y A) (cutEquiv X A)).symm (L t ⊗ₖ R t)
  have hKeq : K = ∑ t, P t :=
    (reindexLinearEquiv ℂ ℂ (cutEquiv Y A) (cutEquiv X A)).injective (by
      rw [map_sum]
      exact hdecomp.trans (Finset.sum_congr rfl fun t _ ↦ by simp [P]))
  have hsum (s : Finset ι) (f : ι → Config Y → ℂ) :
      cutRank A (∑ t ∈ s, f t) ≤ ∑ t ∈ s, cutRank A (f t) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, cutRank, cutMatrix_add]
      exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)
  calc cutRank A (K *ᵥ ψ) ≤ ∑ t, cutRank A (P t *ᵥ ψ) := by
        rw [hKeq, sum_mulVec]; exact hsum _ _
    _ ≤ ∑ _ : ι, cutRank A ψ := Finset.sum_le_sum fun t _ ↦
        cutRank_mulVec_le_of_cutOperator_eq_kronecker (Equiv.apply_symm_apply _ _) ψ
    _ ≤ r * cutRank A ψ := by simpa using Nat.mul_le_mul_right _ hr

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

/-- A gate of a crossing cell reads the configurations inside `A` only on the crossing sites, so
fixing the input and output there splits a Kraus operator of the layer into products. -/
private theorem Layer.hasRectSchmidtDecomp_kraus (ev : Interpretation G)
    {X Y : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (L : Layer Γ G X Y) (A : Finset S) (i : L.Index) :
    HasRectSchmidtDecomp (reindex (cutEquiv Y A) (cutEquiv X A) (L.kraus ev i))
      (∏ v ∈ L.crossingLeftSites A, Fintype.card (Y v) * Fintype.card (X v)) := by
  classical
  set U := L.crossingLeftSites A
  have hUA : U ⊆ A := L.crossingLeftSites_subset A
  have hmem (b : L.cells) (hb : ¬ Γ.cell b.val ⊆ A) (v : Γ.cell b.val) (hv : v.val ∈ A) :
      v.val ∈ U :=
    Finset.mem_biUnion.mpr ⟨b.val, Finset.mem_filter.mpr ⟨b.property,
      ⟨v.val, Finset.mem_inter.mpr ⟨v.property, hv⟩⟩, Finset.sdiff_nonempty.mpr hb⟩,
      Finset.mem_inter.mpr ⟨v.property, hv⟩⟩
  let F : Matrix (RegionConfig Y A) (RegionConfig X A) ℂ := fun yA xA ↦
    (∏ b : {b : L.cells // Γ.cell b.val ⊆ A}, ev (L.gate b.val) (i.1 b.val)
      (fun v ↦ yA ⟨v.val, b.property v.property⟩) (fun v ↦ xA ⟨v.val, b.property v.property⟩)) *
    ∏ s : {s : L.Free // s.val ∈ A}, (L.onsite s.val).op (i.2 s.val)
      (yA ⟨s.val.val, s.property⟩) (xA ⟨s.val.val, s.property⟩)
  let H (t : RegionConfig Y U × RegionConfig X U) :
      Matrix (ComplConfig Y A) (ComplConfig X A) ℂ := fun yC xC ↦
    (∏ b : {b : L.cells // ¬ Γ.cell b.val ⊆ A}, ev (L.gate b.val) (i.1 b.val)
      (fun v ↦ if hv : v.val ∈ A then t.1 ⟨v.val, hmem b.val b.property v hv⟩ else yC ⟨v.val, hv⟩)
      (fun v ↦ if hv : v.val ∈ A then t.2 ⟨v.val, hmem b.val b.property v hv⟩
        else xC ⟨v.val, hv⟩)) *
    ∏ s : {s : L.Free // s.val ∉ A}, (L.onsite s.val).op (i.2 s.val)
      (yC ⟨s.val.val, s.property⟩) (xC ⟨s.val.val, s.property⟩)
  refine ⟨RegionConfig Y U × RegionConfig X U, inferInstance, fun t yA xA ↦
    if (fun s : {s // s ∈ U} ↦ yA ⟨s.val, hUA s.property⟩,
      fun s : {s // s ∈ U} ↦ xA ⟨s.val, hUA s.property⟩) = t then F yA xA else 0, H, ?_, ?_⟩
  · rw [Fintype.card_prod, card_regionConfig, card_regionConfig, Finset.prod_mul_distrib]
  · ext ⟨yA, yC⟩ ⟨xA, xC⟩
    rw [Matrix.sum_apply]
    change L.kraus ev i ((cutEquiv Y A).symm (yA, yC)) ((cutEquiv X A).symm (xA, xC)) =
      ∑ t, (if (fun s : {s // s ∈ U} ↦ yA ⟨s.val, hUA s.property⟩,
        fun s : {s // s ∈ U} ↦ xA ⟨s.val, hUA s.property⟩) = t then F yA xA else 0) * H t yC xC
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Layer.kraus_apply,
      ← Fintype.prod_subtype_mul_prod_subtype (p := fun b : L.cells ↦ Γ.cell b.val ⊆ A),
      ← Fintype.prod_subtype_mul_prod_subtype (p := fun s : L.Free ↦ s.val ∈ A),
      mul_mul_mul_comm]
    refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (congrArg₂ _ ?_ ?_) <;>
      refine Finset.prod_congr rfl fun b _ ↦ ?_
    · exact congrArg₂ _ (funext fun v ↦ cutEquiv_symm_apply_mem _ _ (b.property v.property))
        (funext fun v ↦ cutEquiv_symm_apply_mem _ _ (b.property v.property))
    · exact congrArg₂ _ (cutEquiv_symm_apply_mem _ _ b.property)
        (cutEquiv_symm_apply_mem _ _ b.property)
    · refine congrArg₂ _ (funext fun v ↦ ?_) (funext fun v ↦ ?_) <;>
      · by_cases hv : v.val ∈ A
        · rw [dite_eq_left hv]; exact cutEquiv_symm_apply_mem _ _ hv
        · rw [dite_eq_right hv]; exact cutEquiv_symm_apply_not_mem _ _ hv
    · exact congrArg₂ _ (cutEquiv_symm_apply_not_mem _ _ b.property)
        (cutEquiv_symm_apply_not_mem _ _ b.property)

/-- **General cut Schmidt-rank light cone for a layer.** -/
theorem Layer.cutRank_kraus_mulVec_le (ev : Interpretation G)
    {X Y : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (L : Layer Γ G X Y) (A : Finset S) (i : L.Index) (ψ : Config X → ℂ) :
    cutRank A (L.kraus ev i *ᵥ ψ) ≤
      (∏ v ∈ L.crossingLeftSites A, Fintype.card (Y v) * Fintype.card (X v)) * cutRank A ψ :=
  (L.hasRectSchmidtDecomp_kraus ev A i).cutRank_mulVec_le ψ

/-- The same light cone for the adjoint of a Kraus operator of the layer.
Source: arXiv:2103.13367, Supplement, Proposition 2, pp. 7–8. -/
theorem Layer.cutRank_conjTranspose_kraus_mulVec_le (ev : Interpretation G)
    {X Y : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (L : Layer Γ G X Y) (A : Finset S) (i : L.Index) (ψ : Config Y → ℂ) :
    cutRank A ((L.kraus ev i)ᴴ *ᵥ ψ) ≤
      (∏ v ∈ L.crossingLeftSites A, Fintype.card (Y v) * Fintype.card (X v)) * cutRank A ψ :=
  (L.hasRectSchmidtDecomp_kraus ev A i).conjTranspose.cutRank_mulVec_le ψ

/-- **Operator Schmidt rank of a single square layer across a cut.** -/
theorem Layer.operatorSchmidtRank_cutOperator_kraus_le (ev : Interpretation G)
    {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (L : Layer Γ G X X) (A : Finset S) (i : L.Index) :
    Matrix.operatorSchmidtRank (reindex (cutEquiv X A) (cutEquiv X A) (L.kraus ev i)) ≤
      ∏ v ∈ L.crossingLeftSites A, Fintype.card (X v) ^ 2 := by
  have h := L.hasRectSchmidtDecomp_kraus ev A i; simp_rw [← sq] at h
  exact h.operatorSchmidtRank_le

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
    L.crossingLeftSites (siteCut (interval N 0 m) W) ⊆ portWires N W ∧
      (L.crossingLeftSites (siteCut (interval N 0 m) W)).card ≤ 1 * L.depth := by
  set A := siteCut (interval N 0 m) W
  have hsub : ∀ b : (Geometry.portChain N W).Cell,
      ((Geometry.portChain N W).cell b ∩ A).Nonempty →
      ((Geometry.portChain N W).cell b \ A).Nonempty →
      ∃ j : Fin (N - 1), b = .inr j ∧ j.val + 1 = m ∧
        (Geometry.portChain N W).cell b ∩ A = {(⟨j.val, by omega⟩, 0)} := by
    rintro (i | j) h1 h2
    · exact (not_cross_wholeSite i h1 h2).elim
    · rcases portPair_inter_siteCut h1 h2 with ⟨hp, hq, heq⟩ | ⟨hp, hq, _⟩ <;>
        simp only [mem_interval_zero_iff] at hp hq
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

/-- The number of ring bonds `{i, i + 1}` crossing the bipartition `(S₀, S₀ᶜ)`. -/
def ringBoundaryCount (N : ℕ) (S₀ : Finset (Fin N)) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦
    (i ∈ S₀ ∧ finRotate N i ∉ S₀) ∨ (i ∉ S₀ ∧ finRotate N i ∈ S₀)).card

/-- The value of the cyclic successor of `x : Fin N`, for every `N`. -/
theorem _root_.Fin.val_finRotate {N : ℕ} (x : Fin N) :
    (finRotate N x).val = if x.val + 1 = N then 0 else x.val + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := x.pos; omega⟩
  simp only [coe_finRotate, Fin.ext_iff, Fin.val_last, Nat.add_right_cancel_iff]

/-- An interval of sites has at most two boundary bonds on the ring: the one after its last site
and the one before its first. -/
private theorem ringBoundaryCount_interval_le (a b : ℕ) :
    ringBoundaryCount N (interval N a b) ≤ 2 := by
  rw [ringBoundaryCount, Finset.filter_or]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (b := 1) (d := 1) ?_ ?_) <;>
  · refine Finset.card_le_one.mpr fun x hx y hy ↦ Fin.ext ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_interval, Fin.val_finRotate]
      at hx hy
    have := x.isLt
    have := y.isLt
    split_ifs at hx hy <;> omega

/-- A singleton `{0}` on a ring of `N ≥ 2` sites has exactly two boundary bonds. -/
theorem ringBoundaryCount_singleton_zero (hN : 2 ≤ N) :
    ringBoundaryCount N ({⟨0, by omega⟩} : Finset (Fin N)) = 2 := by
  rw [ringBoundaryCount, Finset.card_eq_two]
  refine ⟨⟨0, by omega⟩, ⟨N - 1, by omega⟩, by simp only [ne_eq, Fin.ext_iff]; omega, ?_⟩
  ext i
  have := i.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_insert,
    Fin.ext_iff, Fin.val_finRotate]
  split_ifs <;> simp <;> omega

/-- On the ring, a crossing cell is a boundary bond of `S₀` and contributes the port of its end
in `S₀`. -/
private theorem crossingLeftSites_portRing_subset {X Y : Fin N × Fin W → Type}
    (L : Layer (Geometry.portRing N W) G X Y) (S₀ : Finset (Fin N)) :
    L.crossingLeftSites (siteCut S₀ W) ⊆ portWires N W ∧
      (L.crossingLeftSites (siteCut S₀ W)).card ≤ ringBoundaryCount N S₀ * L.depth := by
  let port (j : Fin N) : Fin N × Fin W := (if j ∈ S₀ then j else finRotate N j, 0)
  have hsub : L.crossingLeftSites (siteCut S₀ W) ⊆ (Finset.univ.filter fun j : Fin N ↦
      (j ∈ S₀ ∧ finRotate N j ∉ S₀) ∨ (j ∉ S₀ ∧ finRotate N j ∈ S₀)).image port := by
    intro w hw
    obtain ⟨c, hc, hwc⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hc
    rcases c with j | j
    · exact (not_cross_wholeSite j h1 h2).elim
    · refine Finset.mem_image.mpr ⟨j, ?_⟩
      rcases portPair_inter_siteCut h1 h2 with ⟨hp, hq, heq⟩ | ⟨hp, hq, heq⟩ <;>
      · have hw' := Finset.mem_singleton.mp (heq ▸ hwc)
        exact ⟨by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hp, not_true_eq_false,
          not_false_eq_true, false_and, or_false, false_or] using hq, by simp [port, hp, hw']⟩
  refine ⟨fun w hw ↦ ?_, crossingLeftSites_card_of_cost_pos L _ _ ?_
    ((Finset.card_le_card hsub).trans Finset.card_image_le)⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hsub hw)
    simp [port]
  · rintro (j | j) h1 h2
    · exact (not_cross_wholeSite j h1 h2).elim
    · exact Nat.one_pos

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
    exact ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ 1, le_rfl, by
      rw [Fintype.sum_unique, one_kronecker_one, Circuit.kraus_done, reindex_apply,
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
    have hL := (L.hasRectSchmidtDecomp_kraus ev A p.1).mono hprod
    have hEq : reindex (cutEquiv Z A) (cutEquiv X A) ((Circuit.step L next).kraus ev p) =
        reindex (cutEquiv Z A) (cutEquiv Y A) ((next p.1).kraus ev p.2) *
        reindex (cutEquiv Y A) (cutEquiv X A) (L.kraus ev p.1) := by
      change reindex (cutEquiv Z A) (cutEquiv X A) ((next p.1).kraus ev p.2 * L.kraus ev p.1) = _
      rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv]
    rw [hEq]
    refine (ih.mul hL).mono ?_
    rw [← pow_add, Circuit.depth_step]
    have hle : (next p.1).depth ≤ Finset.univ.sup fun j ↦ (next j).depth :=
      Finset.le_sup (f := fun j ↦ (next j).depth) (Finset.mem_univ p.1)
    exact Nat.pow_le_pow_right NeZero.one_le
      (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (2 * K) (by omega))

private theorem Circuit.hasRectSchmidtDecomp_kraus_interval (ev : Interpretation G)
    {X Z : Fin N × Fin W → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (c : Circuit (Geometry.portRing N W) G X Z) (hdim : c.IsDimBounded (portWires N W) d)
    (a b : ℕ) (p : c.Index) :
    HasRectSchmidtDecomp (reindex (cutEquiv Z (siteCut (interval N a b) W))
      (cutEquiv X (siteCut (interval N a b) W)) (c.kraus ev p)) (d ^ (4 * c.depth)) :=
  c.hasRectSchmidtDecomp_kraus_of_crossing ev _ 2 (fun L ↦
    ⟨(crossingLeftSites_portRing_subset L _).1, (crossingLeftSites_portRing_subset L _).2.trans
      (Nat.mul_le_mul_right _ (ringBoundaryCount_interval_le a b))⟩) hdim p

/-- **Cut Schmidt-rank light cone on `portChain`:** depth-`T` fixed-physical-qudit circuits with
arbitrary local ancillas multiply Schmidt rank across any prefix cut by at most `d ^ (2 * T)`.
Source: arXiv:2103.13367, Supplement, proof of Proposition 2, p. 8. -/
theorem Circuit.cutRank_kraus_mulVec_le_portChain (ev : Interpretation G)
    {X Z : Fin N × Fin W → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Finite (Z s)] (c : Circuit (Geometry.portChain N W) G X Z)
    (hdim : c.IsDimBounded (portWires N W) d) (m : ℕ) (p : c.Index) (ψ : Config X → ℂ) :
    cutRank (siteCut (interval N 0 m) W) (c.kraus ev p *ᵥ ψ) ≤
      d ^ (2 * c.depth) * cutRank (siteCut (interval N 0 m) W) ψ := by
  let (s : Fin N × Fin W) : Fintype (Z s) := Fintype.ofFinite (Z s)
  simpa using (c.hasRectSchmidtDecomp_kraus_of_crossing ev (siteCut (interval N 0 m) W) 1
    (fun L ↦ crossingLeftSites_portChain_subset L m) hdim p).cutRank_mulVec_le ψ

/-- **Cut Schmidt-rank light cone on `portRing`:** depth-`T` fixed-physical-qudit circuits with
arbitrary local ancillas multiply Schmidt rank across any interval cut by at most `d ^ (4 * T)`.
Source: arXiv:2103.13367, Supplement, proof of Proposition 2, p. 8. -/
theorem Circuit.cutRank_kraus_mulVec_le_portRing (ev : Interpretation G)
    {X Z : Fin N × Fin W → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Finite (Z s)] (c : Circuit (Geometry.portRing N W) G X Z)
    (hdim : c.IsDimBounded (portWires N W) d) (a b : ℕ) (p : c.Index) (ψ : Config X → ℂ) :
    cutRank (siteCut (interval N a b) W) (c.kraus ev p *ᵥ ψ) ≤
      d ^ (4 * c.depth) * cutRank (siteCut (interval N a b) W) ψ := by
  let (s : Fin N × Fin W) : Fintype (Z s) := Fintype.ofFinite (Z s)
  exact (c.hasRectSchmidtDecomp_kraus_interval ev hdim a b p).cutRank_mulVec_le ψ

/-- **Cut operator Schmidt-rank light cone on `portChain`.** -/
theorem Circuit.operatorSchmidtRank_kraus_le_portChain (ev : Interpretation G)
    {X : Fin N × Fin W → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (c : Circuit (Geometry.portChain N W) G X X) (hdim : c.IsDimBounded (portWires N W) d)
    (m : ℕ) (p : c.Index) :
    Matrix.operatorSchmidtRank
        (reindex (cutEquiv X (siteCut (interval N 0 m) W))
          (cutEquiv X (siteCut (interval N 0 m) W)) (c.kraus ev p)) ≤
      d ^ (2 * c.depth) := by
  simpa using (c.hasRectSchmidtDecomp_kraus_of_crossing ev (siteCut (interval N 0 m) W) 1
    (fun L ↦ crossingLeftSites_portChain_subset L m) hdim p).operatorSchmidtRank_le

/-- **Cut operator Schmidt-rank light cone on `portRing`.** -/
theorem Circuit.operatorSchmidtRank_kraus_le_portRing (ev : Interpretation G)
    {X : Fin N × Fin W → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (c : Circuit (Geometry.portRing N W) G X X) (hdim : c.IsDimBounded (portWires N W) d)
    (a b : ℕ) (p : c.Index) :
    Matrix.operatorSchmidtRank
        (reindex (cutEquiv X (siteCut (interval N a b) W))
          (cutEquiv X (siteCut (interval N a b) W)) (c.kraus ev p)) ≤
      d ^ (4 * c.depth) :=
  (c.hasRectSchmidtDecomp_kraus_interval ev hdim a b p).operatorSchmidtRank_le

/-- The decomposition behind the capacity of the ring across `S₀ ×ˢ univ`, for a set `D` of
unbounded wires that contains no port. -/
private theorem Circuit.hasRectSchmidtDecomp_portRing {d : ℕ} (hd : 1 ≤ d)
    {D : Finset (Fin N × Fin W)} (hportD : ∀ i : Fin N, (i, 0) ∉ D) (S₀ : Finset (Fin N))
    {X Z : Fin N × Fin W → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (c : Circuit (Geometry.portRing N W) KrausGate X Z) (hc : c.IsDimBounded Dᶜ d)
    (p : c.Index) :
    HasRectSchmidtDecomp (reindex (cutEquiv Z (S₀ ×ˢ Finset.univ))
      (cutEquiv X (S₀ ×ˢ Finset.univ)) (c.kraus KrausGate.ev p))
      ((d ^ (2 * ringBoundaryCount N S₀)) ^ c.depth) := by
  have : NeZero d := ⟨by omega⟩
  have hcut : S₀ ×ˢ Finset.univ = siteCut S₀ W := by ext; simp
  have hport : portWires N W ⊆ Dᶜ := fun w hw ↦ by
    rw [Finset.mem_compl, show w = (w.1, 0) from Prod.ext rfl (mem_portWires.mp hw)]
    exact hportD w.1
  rw [hcut, ← pow_mul]
  exact c.hasRectSchmidtDecomp_kraus_of_crossing KrausGate.ev _ _
    (fun L ↦ crossingLeftSites_portRing_subset L S₀) (hc.mono hport le_rfl) p

/-- **Entanglement-capacity bound on the physical-port ring (forward).** Let `c` be any circuit on
`Geometry.portRing N W` whose port wires `(i, 0)` lie outside `D` and have dimension at most
`d ≥ 1` throughout (`c.IsDimBounded Dᶜ d`), with arbitrary onsite ancilla dimensions on `D`.
Then along every branch `p : c.Index`, `c.kraus KrausGate.ev p` multiplies the Schmidt rank across
`S₀ ×ˢ univ` by at most `(d ^ (2 * ringBoundaryCount N S₀)) ^ c.depth`.

Source: arXiv:2103.13367, Supplement, Proposition 2, pp. 7–8. -/
theorem Circuit.cutSchmidtRank_portRing_le {d : ℕ} (hd : 1 ≤ d)
    {D : Finset (Fin N × Fin W)} (hportD : ∀ i : Fin N, (i, 0) ∉ D) (S₀ : Finset (Fin N))
    {X Z : Fin N × Fin W → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Finite (Z s)] (c : Circuit (Geometry.portRing N W) KrausGate X Z)
    (hc : c.IsDimBounded Dᶜ d) (p : c.Index) (ψ : Config X → ℂ) :
    cutRank (S₀ ×ˢ Finset.univ) (c.kraus KrausGate.ev p *ᵥ ψ) ≤
      (d ^ (2 * ringBoundaryCount N S₀)) ^ c.depth * cutRank (S₀ ×ˢ Finset.univ) ψ :=
  (c.hasRectSchmidtDecomp_portRing hd hportD S₀ hc p).cutRank_mulVec_le ψ

/-- **Entanglement-capacity bound on the physical-port ring (adjoint).** The conjugate transpose of
each Kraus operator of `c` satisfies the same Schmidt-rank growth bound across `S₀ ×ˢ univ`. -/
theorem Circuit.cutSchmidtRank_portRing_conjTranspose_le {d : ℕ} (hd : 1 ≤ d)
    {D : Finset (Fin N × Fin W)} (hportD : ∀ i : Fin N, (i, 0) ∉ D) (S₀ : Finset (Fin N))
    {X Z : Fin N × Fin W → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Z s)] (c : Circuit (Geometry.portRing N W) KrausGate X Z)
    (hc : c.IsDimBounded Dᶜ d) (p : c.Index) (ψ : Config Z → ℂ) :
    cutRank (S₀ ×ˢ Finset.univ) ((c.kraus KrausGate.ev p)ᴴ *ᵥ ψ) ≤
      (d ^ (2 * ringBoundaryCount N S₀)) ^ c.depth * cutRank (S₀ ×ˢ Finset.univ) ψ :=
  (c.hasRectSchmidtDecomp_portRing hd hportD S₀ hc p).conjTranspose.cutRank_mulVec_le ψ

end PortLightCone

end QuantumCircuit
