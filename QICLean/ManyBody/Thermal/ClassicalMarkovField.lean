/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import QICLean.ManyBody.Thermal.MutualInformation
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import QICLean.Entropy.VonNeumann.EntropyDecomposition

/-!
# The area law for classical Gibbs distributions

A classical state is a probability distribution `p` on the configurations, embedded as a diagonal
density matrix. If `p` is the Gibbs distribution of interaction terms `h_i`, each a function of the
configuration on a finite set `S_i`, then `p` is a Markov field: conditioned on a region `C` that
separates `A` from `B`, the configurations of `A` and `B` are independent. Hence the mutual
information of two regions is the mutual information of their boundaries, and it is at most the
entropy of the boundary.

A distribution of the form `F G`, where `F` depends only on `D ∪ E` and `G` does not depend on `D`,
is the general case: the regions `D` and `Z` are independent conditioned on `E`.

## Main definitions and results

* `ManyBody.classicalMarginal`: the marginal of a distribution, as a function of all sites.
* `ManyBody.regionEntropyOf_diagonal`: the entropy of a region in a classical state.
* `ManyBody.classicalGibbs`: the Gibbs distribution, and
  `ManyBody.gibbsState_diagonal`: its diagonal matrix is the Gibbs state.
* `ManyBody.classicalGibbs_markov`: the Markov property.
* `ManyBody.stateMutualInformation_classicalGibbs_eq`,
  `ManyBody.stateMutualInformation_classicalGibbs_le`: the area law
  (arXiv:0704.3906, eq. `boundaryC`).

## References

* M. M. Wolf, F. Verstraete, M. B. Hastings, J. I. Cirac, *Area laws in quantum systems: mutual
  information and correlations*, arXiv:0704.3906.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open ManyBody.GlobalMarkov

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- The marginal of `p` on the region `R`, as a function of the configuration of all sites: the sum
of `p` over the configurations that agree with `σ` on `R`. -/
noncomputable def classicalMarginal (p : Config X → ℝ) (R : Finset V) (σ : Config X) : ℝ :=
  ∑ τ with ∀ v ∈ R, τ v = σ v, p τ

/-- The marginal on a region in the coordinates of the cut. -/
private theorem classicalMarginal_cutEquiv_symm (p : Config X → ℝ) (R : Finset V)
    (a : RegionConfig X R) (c : ComplConfig X R) :
    classicalMarginal p R ((cutEquiv X R).symm (a, c)) =
      ∑ c' : ComplConfig X R, p ((cutEquiv X R).symm (a, c')) := by
  rw [classicalMarginal, Finset.sum_filter, ← (cutEquiv X R).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun c' _ ↦ ite_eq_left fun v hv ↦ ?_
    simp [Equiv.piEquivPiSubtypeProd, hv]
  · intro a' _ hne
    refine Finset.sum_eq_zero fun c' _ ↦ ite_eq_right fun h ↦ hne (funext fun v ↦ ?_)
    simpa [Equiv.piEquivPiSubtypeProd, v.property] using h v v.property
  · simp

/-- A probability is at most its marginals. -/
theorem le_classicalMarginal {p : Config X → ℝ} (hp : ∀ σ, 0 ≤ p σ) (R : Finset V) (σ : Config X) :
    p σ ≤ classicalMarginal p R σ :=
  Finset.single_le_sum (f := p) (fun τ _ ↦ hp τ) (by simp)

/-- Marginals on larger regions are smaller. -/
theorem classicalMarginal_anti {p : Config X → ℝ} (hp : ∀ σ, 0 ≤ p σ) {R T : Finset V} (h : R ⊆ T)
    (σ : Config X) : classicalMarginal p T σ ≤ classicalMarginal p R σ :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun _ _ hτ v hv ↦ hτ v (h hv)) fun τ _ _ ↦ hp τ

/-- **The entropy of a region in a classical state** is the Shannon entropy of the marginal,
`S(R) = -∑_σ p(σ) log p_R(σ)`. -/
theorem regionEntropyOf_diagonal (p : Config X → ℝ)
    (hH : (Matrix.diagonal fun σ ↦ (p σ : ℂ)).IsHermitian) (R : Finset V) :
    regionEntropyOf (Matrix.diagonal fun σ ↦ (p σ : ℂ)) hH R =
      -∑ σ, p σ * Real.log (classicalMarginal p R σ) := by
  let q (a : RegionConfig X R) : ℝ := ∑ c : ComplConfig X R, p ((cutEquiv X R).symm (a, c))
  have hq : regionMatrix (Matrix.diagonal fun σ ↦ (p σ : ℂ)) R =
      Matrix.diagonal fun a ↦ (q a : ℂ) := by
    ext a b
    rw [regionMatrix_apply]
    by_cases hab : a = b
    · subst hab
      simp [q]
    · rw [Matrix.diagonal_apply_ne _ hab]
      refine Finset.sum_eq_zero fun c _ ↦ Matrix.diagonal_apply_ne _ fun h ↦ hab ?_
      exact congrArg Prod.fst ((cutEquiv X R).symm.injective h)
  have hent : regionEntropyOf (Matrix.diagonal fun σ ↦ (p σ : ℂ)) hH R =
      ∑ a, Real.negMulLog (q a) :=
    (vonNeumannEntropy_congr hq _ (Matrix.isHermitian_diagonal_of_self_adjoint _
      (funext fun a ↦ Complex.conj_ofReal (q a)))).trans (Matrix.vonNeumannEntropy_diagonal q _)
  rw [hent, ← (cutEquiv X R).symm.sum_comp, Fintype.sum_prod_type,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [classicalMarginal_cutEquiv_symm]
  rw [← Finset.sum_mul, Real.negMulLog, neg_mul]

/-- In a classical state the entropy does not decrease with the region. -/
theorem regionEntropyOf_diagonal_mono {p : Config X → ℝ} (hp : ∀ σ, 0 ≤ p σ)
    (hH : (Matrix.diagonal fun σ ↦ (p σ : ℂ)).IsHermitian) {R T : Finset V} (h : R ⊆ T) :
    regionEntropyOf (Matrix.diagonal fun σ ↦ (p σ : ℂ)) hH R ≤
      regionEntropyOf (Matrix.diagonal fun σ ↦ (p σ : ℂ)) hH T := by
  rw [regionEntropyOf_diagonal, regionEntropyOf_diagonal]
  refine neg_le_neg (Finset.sum_le_sum fun σ _ ↦ ?_)
  rcases (hp σ).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log (h0.trans_le (le_classicalMarginal hp T σ))
      (classicalMarginal_anti hp h σ)) h0.le

/-! ### Conditional independence -/

section Factor

variable {F G : Config X → ℝ} {D E Z : Finset V}

/-- The marginal of `F G` on a region that contains the sites on which `F` depends. -/
private theorem classicalMarginal_mul_of_subset (hF : DependsOn F ((D ∪ E : Finset V) : Set V))
    {R : Finset V} (hR : D ∪ E ⊆ R) (σ : Config X) :
    classicalMarginal (F * G) R σ = F σ * classicalMarginal G R σ := by
  rw [classicalMarginal, classicalMarginal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  rw [Pi.mul_apply, hF fun v hv ↦ (Finset.mem_filter.mp hτ).2 v (hR hv)]

/-- The marginal of `F G` on a region disjoint from `D` that contains `E` is a product. -/
private theorem classicalMarginal_mul_of_disjoint (hF : DependsOn F ((D ∪ E : Finset V) : Set V))
    (hG : DependsOn G ((Dᶜ : Finset V) : Set V)) {R : Finset V} (hE : E ⊆ R) (hD : Disjoint D R)
    (σ : Config X) :
    classicalMarginal (F * G) R σ =
      classicalMarginal F Dᶜ σ * classicalMarginal G (D ∪ R) σ := by
  rw [classicalMarginal, classicalMarginal, classicalMarginal, Finset.sum_mul_sum,
    ← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun τ ↦ (fun v ↦ if v ∈ D then τ v else σ v, fun v ↦ if v ∈ D then σ v else τ v))
    (fun x v ↦ if v ∈ D then x.1 v else x.2 v) ?_ ?_ ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter_univ, Finset.mem_product, Finset.mem_compl] at hτ ⊢
    refine ⟨fun v hv ↦ ite_eq_right hv, fun v hv ↦ ?_⟩
    by_cases h : v ∈ D
    · simp [h]
    · simpa [h] using hτ v ((Finset.mem_union.mp hv).resolve_left h)
  · intro x hx
    simp only [Finset.mem_filter_univ, Finset.mem_product, Finset.mem_compl] at hx ⊢
    intro v hv
    rw [ite_eq_right (Finset.disjoint_right.mp hD hv)]
    exact hx.2 v (Finset.mem_union_right _ hv)
  · intro τ _
    funext v
    by_cases h : v ∈ D <;> simp [h]
  · intro x hx
    simp only [Finset.mem_filter_univ, Finset.mem_product, Finset.mem_compl] at hx
    refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
    · by_cases h : v ∈ D
      · simp [h]
      · simpa [h] using (hx.1 v h).symm
    · by_cases h : v ∈ D
      · simpa [h] using (hx.2 v (Finset.mem_union_left _ h)).symm
      · simp [h]
  · intro τ hτ
    rw [Finset.mem_filter_univ] at hτ
    rw [Pi.mul_apply]
    congr 1
    · refine hF fun v hv ↦ ?_
      by_cases h : v ∈ D
      · simp [h]
      · simpa [h] using hτ v (hE ((Finset.mem_union.mp (Finset.mem_coe.mp hv)).resolve_left h))
    · refine hG fun v hv ↦ ?_
      simp [Finset.mem_compl.mp (Finset.mem_coe.mp hv)]

/-- **Conditional independence of a factorized distribution.** Let `F` depend only on `D ∪ E` and
let `G` not depend on `D`. For a region `Z` disjoint from `D` the marginals of `p = F G` satisfy
`p_{D ∪ E ∪ Z} p_E = p_{D ∪ E} p_{E ∪ Z}`. -/
theorem classicalMarginal_mul_eq_of_factor (hF : DependsOn F ((D ∪ E : Finset V) : Set V))
    (hG : DependsOn G ((Dᶜ : Finset V) : Set V)) (hDE : Disjoint D E) (hDZ : Disjoint D Z)
    (σ : Config X) :
    classicalMarginal (F * G) (D ∪ (E ∪ Z)) σ * classicalMarginal (F * G) E σ =
      classicalMarginal (F * G) (D ∪ E) σ * classicalMarginal (F * G) (E ∪ Z) σ := by
  rw [classicalMarginal_mul_of_subset hF (Finset.union_subset_union_right Finset.subset_union_left),
    classicalMarginal_mul_of_subset hF subset_rfl,
    classicalMarginal_mul_of_disjoint hF hG subset_rfl hDE,
    classicalMarginal_mul_of_disjoint hF hG Finset.subset_union_left
      (Finset.disjoint_union_right.mpr ⟨hDE, hDZ⟩)]
  ring

/-- For a factorized distribution strong subadditivity holds with equality. -/
theorem regionEntropyOf_diagonal_add_eq_of_factor
    (hF : DependsOn F ((D ∪ E : Finset V) : Set V)) (hG : DependsOn G ((Dᶜ : Finset V) : Set V))
    (hDE : Disjoint D E) (hDZ : Disjoint D Z) (hp : ∀ σ, 0 ≤ (F * G) σ)
    (hH : (Matrix.diagonal fun σ ↦ ((F * G) σ : ℂ)).IsHermitian) :
    regionEntropyOf (Matrix.diagonal fun σ ↦ ((F * G) σ : ℂ)) hH (D ∪ (E ∪ Z)) +
        regionEntropyOf (Matrix.diagonal fun σ ↦ ((F * G) σ : ℂ)) hH E =
      regionEntropyOf (Matrix.diagonal fun σ ↦ ((F * G) σ : ℂ)) hH (D ∪ E) +
        regionEntropyOf (Matrix.diagonal fun σ ↦ ((F * G) σ : ℂ)) hH (E ∪ Z) := by
  simp only [regionEntropyOf_diagonal]
  rw [← neg_add, ← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun σ _ ↦ ?_)
  rcases (hp σ).eq_or_lt with h0 | h0
  · simp [← h0]
  · have hpos (R : Finset V) : classicalMarginal (F * G) R σ ≠ 0 :=
      (h0.trans_le (le_classicalMarginal hp R σ)).ne'
    rw [← mul_add, ← mul_add, ← Real.log_mul (hpos _) (hpos _), ← Real.log_mul (hpos _) (hpos _),
      classicalMarginal_mul_eq_of_factor hF hG hDE hDZ]

end Factor

/-! ### Gibbs distributions -/

section Gibbs

variable {ι : Type*} [Fintype ι]

/-- The Gibbs distribution `p(σ) = e^{-β ∑_i h_i(σ)} / Z` of classical interaction terms `h_i`. -/
noncomputable def classicalGibbs (β : ℝ) (h : ι → Config X → ℝ) (σ : Config X) : ℝ :=
  (∑ τ, Real.exp (-β * ∑ i, h i τ))⁻¹ * Real.exp (-β * ∑ i, h i σ)

/-- The classical Gibbs distribution is the Gibbs state of the diagonal Hamiltonian. -/
theorem gibbsState_diagonal (β : ℝ) (h : ι → Config X → ℝ) :
    gibbsState β (Matrix.diagonal fun σ ↦ ((∑ i, h i σ : ℝ) : ℂ)) =
      Matrix.diagonal fun σ ↦ (classicalGibbs β h σ : ℂ) := by
  have hexp : NormedSpace.exp (-(β : ℝ) • Matrix.diagonal fun σ ↦ ((∑ i, h i σ : ℝ) : ℂ)) =
      Matrix.diagonal fun σ ↦ ((Real.exp (-β * ∑ i, h i σ) : ℝ) : ℂ) := by
    rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
    refine congrArg Matrix.diagonal (funext fun σ ↦ ?_)
    rw [Pi.coe_exp, Pi.smul_apply, Complex.real_smul, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp,
      Complex.ofReal_mul]
  rw [gibbsState, hexp, ← Matrix.diagonal_smul]
  refine congrArg Matrix.diagonal (funext fun σ ↦ ?_)
  rw [Pi.smul_apply, Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re,
    Complex.real_smul, ← Complex.ofReal_mul, classicalGibbs]

omit [∀ v, DecidableEq (X v)] in
/-- The Gibbs weights are nonnegative. -/
theorem classicalGibbs_nonneg (β : ℝ) (h : ι → Config X → ℝ) (σ : Config X) :
    0 ≤ classicalGibbs β h σ := by
  unfold classicalGibbs
  positivity

omit [∀ v, DecidableEq (X v)] in
/-- The Gibbs weights sum to one. -/
theorem sum_classicalGibbs [∀ v, Nonempty (X v)] (β : ℝ) (h : ι → Config X → ℝ) :
    ∑ σ, classicalGibbs β h σ = 1 := by
  simp only [classicalGibbs]
  rw [← Finset.mul_sum]
  exact inv_mul_cancel₀ (Finset.sum_pos (fun τ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

variable {S : ι → Finset V} {h : ι → Config X → ℝ} {D E Z : Finset V}

omit [∀ v, DecidableEq (X v)] in
/-- If every term that meets `D` lies in `D ∪ E`, the Gibbs distribution factorizes. -/
private theorem exists_factor_classicalGibbs (β : ℝ) (hS : ∀ i, DependsOn (h i) (S i : Set V))
    (hDE : ∀ i, ¬ Disjoint (S i) D → S i ⊆ D ∪ E) :
    ∃ F G : Config X → ℝ, classicalGibbs β h = F * G ∧
      DependsOn F ((D ∪ E : Finset V) : Set V) ∧ DependsOn G ((Dᶜ : Finset V) : Set V) := by
  refine ⟨fun σ ↦ Real.exp (-β * ∑ i with ¬ Disjoint (S i) D, h i σ),
    fun σ ↦ (∑ τ, Real.exp (-β * ∑ i, h i τ))⁻¹ * Real.exp (-β * ∑ i with Disjoint (S i) D, h i σ),
    funext fun σ ↦ ?_, fun σ τ hστ ↦ ?_, fun σ τ hστ ↦ ?_⟩
  · rw [Pi.mul_apply, classicalGibbs, mul_left_comm, ← Real.exp_add, ← mul_add,
      add_comm (∑ i with ¬ Disjoint (S i) D, h i σ), Finset.sum_filter_add_sum_filter_not]
  · refine congrArg (fun x ↦ Real.exp (-β * x)) (Finset.sum_congr rfl fun i hi ↦ ?_)
    exact hS i fun v hv ↦ hστ v (hDE i (Finset.mem_filter.mp hi).2 hv)
  · refine congrArg (fun x ↦ (∑ τ, Real.exp (-β * ∑ i, h i τ))⁻¹ * Real.exp (-β * x))
       (Finset.sum_congr rfl fun i hi ↦ ?_)
    exact hS i fun v hv ↦ hστ v (Finset.mem_coe.mpr (Finset.mem_compl.mpr
      (Finset.disjoint_left.mp (Finset.mem_filter.mp hi).2 hv)))

/-- **Gibbs distributions are Markov fields** (arXiv:0704.3906, before eq. `boundaryC`). Let `C`
separate `A` from `B`: every interaction term that meets `A` lies in `A ∪ C`. Then
`p(x_A | x_C, x_B) = p(x_A | x_C)` for the conditional probabilities `p(x | y) = p(x, y) / p(y)`. -/
theorem classicalGibbs_markov (β : ℝ) (hS : ∀ i, DependsOn (h i) (S i : Set V)) {A B C : Finset V}
    (hAC : Disjoint A C) (hAB : Disjoint A B) (hsep : ∀ i, ¬ Disjoint (S i) A → S i ⊆ A ∪ C)
    (σ : Config X) :
    classicalMarginal (classicalGibbs β h) (A ∪ (C ∪ B)) σ /
        classicalMarginal (classicalGibbs β h) (C ∪ B) σ =
      classicalMarginal (classicalGibbs β h) (A ∪ C) σ /
        classicalMarginal (classicalGibbs β h) C σ := by
  have hpos (R : Finset V) : classicalMarginal (classicalGibbs β h) R σ ≠ 0 := by
    have : Nonempty (Config X) := ⟨σ⟩
    refine (lt_of_lt_of_le ?_ (le_classicalMarginal (classicalGibbs_nonneg β h) R σ)).ne'
    exact mul_pos (inv_pos.mpr (Finset.sum_pos (fun τ _ ↦ Real.exp_pos _) Finset.univ_nonempty))
      (Real.exp_pos _)
  rw [div_eq_div_iff (hpos _) (hpos _)]
  obtain ⟨F, G, hFG, hF, hG⟩ := exists_factor_classicalGibbs β hS hsep
  rw [hFG]
  exact classicalMarginal_mul_eq_of_factor hF hG hAC hAB σ

/-- The sites of `A` that an interaction term connects to the exterior of `A`. -/
noncomputable def interactionBoundary (S : ι → Finset V) (A : Finset V) : Finset V :=
  {a ∈ A | ∃ i, a ∈ S i ∧ ¬ S i ⊆ A}

omit [Fintype V] in
/-- The boundary of a region is part of the region. -/
theorem interactionBoundary_subset (S : ι → Finset V) (A : Finset V) :
    interactionBoundary S A ⊆ A := Finset.filter_subset _ _

/-- Replacing a region by its boundary does not change the mutual information. -/
private theorem stateMutualInformation_boundary_left (β : ℝ)
    (hS : ∀ i, DependsOn (h i) (S i : Set V))
    (hH : (Matrix.diagonal fun σ ↦ (classicalGibbs β h σ : ℂ)).IsHermitian) {A B : Finset V}
    (hAB : Disjoint A B) :
    stateMutualInformation (Matrix.diagonal fun σ ↦ (classicalGibbs β h σ : ℂ)) hH A B =
      stateMutualInformation (Matrix.diagonal fun σ ↦ (classicalGibbs β h σ : ℂ)) hH
        (interactionBoundary S A) B := by
  set E := interactionBoundary S A
  have hEA : E ⊆ A := interactionBoundary_subset S A
  have hsep : ∀ i, ¬ Disjoint (S i) (A \ E) → S i ⊆ A \ E ∪ E := by
    intro i hi
    rw [Finset.sdiff_union_of_subset hEA]
    obtain ⟨a, ha, haD⟩ := Finset.not_disjoint_iff.mp hi
    by_contra hc
    rw [Finset.mem_sdiff] at haD
    exact haD.2 (Finset.mem_filter.mpr ⟨haD.1, i, ha, hc⟩)
  obtain ⟨F, G, hFG, hF, hG⟩ := exists_factor_classicalGibbs β hS hsep
  have hp := classicalGibbs_nonneg β h
  simp only [hFG] at hp hH ⊢
  have key := regionEntropyOf_diagonal_add_eq_of_factor (Z := B) hF hG Finset.sdiff_disjoint
    (Finset.disjoint_of_subset_left Finset.sdiff_subset hAB) hp hH
  rw [← Finset.union_assoc, Finset.sdiff_union_of_subset hEA] at key
  unfold stateMutualInformation
  linarith

/-- **The mutual information of a classical Gibbs distribution is localized at the boundaries**
(arXiv:0704.3906, eq. `boundaryC`): `I(A : B) = I(∂A : ∂B)` for disjoint regions. -/
theorem stateMutualInformation_classicalGibbs_eq (β : ℝ)
    (hS : ∀ i, DependsOn (h i) (S i : Set V))
    (hH : (Matrix.diagonal fun σ ↦ (classicalGibbs β h σ : ℂ)).IsHermitian) {A B : Finset V}
    (hAB : Disjoint A B) :
    stateMutualInformation (Matrix.diagonal fun σ ↦ (classicalGibbs β h σ : ℂ)) hH A B =
      stateMutualInformation (Matrix.diagonal fun σ ↦ (classicalGibbs β h σ : ℂ)) hH
        (interactionBoundary S A) (interactionBoundary S B) := by
  rw [stateMutualInformation_boundary_left β hS hH hAB,
    stateMutualInformation_comm hH (interactionBoundary S A) B,
    stateMutualInformation_boundary_left β hS hH
      (Finset.disjoint_of_subset_left (interactionBoundary_subset S A) hAB).symm,
    stateMutualInformation_comm hH]

/-- **The area law for classical Gibbs distributions** (arXiv:0704.3906, eq. `boundaryC`): for
disjoint regions, `I(A : B) ≤ H(∂A) ≤ |∂A| log d` when the sites of `∂A` have at most `d` states. -/
theorem stateMutualInformation_classicalGibbs_le [∀ v, Nonempty (X v)] (β : ℝ)
    (hS : ∀ i, DependsOn (h i) (S i : Set V))
    (hH : (Matrix.diagonal fun σ ↦ (classicalGibbs β h σ : ℂ)).IsHermitian) {A B : Finset V}
    (hAB : Disjoint A B) {d : ℕ} (hd : ∀ v ∈ interactionBoundary S A, Fintype.card (X v) ≤ d) :
    stateMutualInformation (Matrix.diagonal fun σ ↦ (classicalGibbs β h σ : ℂ)) hH A B ≤
        regionEntropyOf (Matrix.diagonal fun σ ↦ (classicalGibbs β h σ : ℂ)) hH
          (interactionBoundary S A) ∧
      regionEntropyOf (Matrix.diagonal fun σ ↦ (classicalGibbs β h σ : ℂ)) hH
          (interactionBoundary S A) ≤ (interactionBoundary S A).card * Real.log d := by
  have hp := classicalGibbs_nonneg β h
  have hpsd : (Matrix.diagonal fun σ ↦ (classicalGibbs β h σ : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun σ ↦ Complex.zero_le_real.mpr (hp σ)
  have htr : (Matrix.diagonal fun σ ↦ (classicalGibbs β h σ : ℂ)).trace = 1 := by
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, sum_classicalGibbs, Complex.ofReal_one]
  refine ⟨?_, regionEntropyOf_le_card_mul_log hpsd htr _ hd⟩
  rw [stateMutualInformation_boundary_left β hS hH hAB, stateMutualInformation]
  linarith [regionEntropyOf_diagonal_mono hp hH
    (Finset.subset_union_right (s₁ := interactionBoundary S A) (s₂ := B))]

end Gibbs

end ManyBody
