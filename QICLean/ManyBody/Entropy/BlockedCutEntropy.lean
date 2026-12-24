/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionState
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Entropy of a state whose cut splits into blocks

If the configuration outside a region determines a label of the configuration inside it, the
regional state is block diagonal in this label. Its largest eigenvalue is then at most the largest
weight of a block, and its entropy at least minus the logarithm of that weight. The blocks need not
be pure or have a known spectrum.

## Main results

* `Matrix.neg_log_le_vonNeumannEntropy` — the entropy of a density matrix with eigenvalues at most
  `ε` is at least `-log ε`.
* `ManyBody.neg_log_le_regionEntropy_of_label` — the entropy of a region whose blocks have weight
  at most `ε` is at least `-log ε`.
-/

public section

open Matrix
open scoped ComplexOrder InnerProductSpace

/-- The entropy of a positive semidefinite matrix of trace one with eigenvalues at most `ε` is at
least `-log ε`: the von Neumann entropy is at least the min-entropy. -/
theorem Matrix.neg_log_le_vonNeumannEntropy {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) {ε : ℝ}
    (h : ∀ i, hρ.isHermitian.eigenvalues i ≤ ε) :
    -Real.log ε ≤ vonNeumannEntropy ρ hρ.isHermitian := by
  have hsum : ∑ i, hρ.isHermitian.eigenvalues i = 1 := by
    have := hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [htr] at this
    exact Complex.ofReal_injective (by simpa using this.symm)
  calc -Real.log ε = ∑ i, hρ.isHermitian.eigenvalues i * -Real.log ε := by
        rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
        rcases (hρ.eigenvalues_nonneg i).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · rw [Real.negMulLog, neg_mul, mul_neg]
          exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.log_le_log h0 (h i)) h0.le)

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- **Entropy of a blocked cut.** Let `κ` be a label of the configurations of `D` such that two
configurations with nonzero coefficients that agree outside `D` have equal labels. If the squared
coefficients of a unit vector with a given label add up to at most `ε`, then the entropy of `D` is
at least `-log ε`. -/
theorem neg_log_le_regionEntropy_of_label {S : Type*} [DecidableEq S]
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1) {D : Finset V} (κ : RegionConfig X D → S)
    (hκ : ∀ σ τ : Config X, Ω σ ≠ 0 → Ω τ ≠ 0 → (cutEquiv X D σ).2 = (cutEquiv X D τ).2 →
      κ (cutEquiv X D σ).1 = κ (cutEquiv X D τ).1) {ε : ℝ}
    (hε : ∀ s, ∑ σ, (if κ (cutEquiv X D σ).1 = s then ‖Ω σ‖ ^ 2 else 0) ≤ ε) :
    -Real.log ε ≤ regionEntropy Ω D := by
  classical
  set M : RegionConfig X D → ComplConfig X D → ℂ := fun a b ↦ Ω ((cutEquiv X D).symm (a, b))
    with hM
  have hκ' (a a' b) (h : M a b ≠ 0) (h' : M a' b ≠ 0) : κ a = κ a' := by
    simpa using hκ _ _ h h' (by simp)
  have hε' (s : S) : ∑ a, ∑ b, (if κ a = s then ‖M a b‖ ^ 2 else 0) ≤ ε := by
    refine le_trans (le_of_eq ?_) (hε s)
    rw [← (cutEquiv X D).symm.sum_comp, Fintype.sum_prod_type]
    simp [hM]
  refine neg_log_le_vonNeumannEntropy (regionState_posSemidef D Ω) (trace_regionState_eq_one hΩ)
    fun i ↦ ?_
  set hρ := (regionState_posSemidef D Ω).isHermitian
  set e := hρ.eigenvectorBasis i with he
  have hnorm : ∑ a, ‖e a‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hρ.eigenvectorBasis.norm_eq_one, one_pow]
  -- the eigenvalue as the squared norm of the coefficients paired with the eigenvector
  have hval : hρ.eigenvalues i = ∑ b, ‖∑ a, star (M a b) * e a‖ ^ 2 := by
    have h2 : star (WithLp.ofLp e) ⬝ᵥ (regionState Ω D *ᵥ WithLp.ofLp e) =
        ∑ b, star (∑ a, star (M a b) * e a) * ∑ a, star (M a b) * e a := by
      simp only [dotProduct, mulVec, regionState, regionMatrix_apply, vecMulVec_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [hM]
      ring
    rw [hρ.eigenvalues_eq i, h2, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  -- the coefficients that meet in the sum over `a` have equal labels
  have hb (b : ComplConfig X D) : ‖∑ a, star (M a b) * e a‖ ^ 2 ≤
      ∑ a, ∑ a', ‖e a‖ ^ 2 * (if κ a' = κ a then ‖M a' b‖ ^ 2 else 0) := by
    set T := Finset.univ.filter fun a ↦ M a b ≠ 0
    have h1 : ‖∑ a, star (M a b) * e a‖ ≤ ∑ a ∈ T, ‖M a b‖ * ‖e a‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ M a b ≠ 0),
        Finset.sum_eq_zero (s := Finset.univ.filter fun a ↦ ¬ M a b ≠ 0) (fun a ha ↦ by
          simp [not_not.mp (Finset.mem_filter.mp ha).2]), add_zero]
      exact (norm_sum_le _ _).trans (le_of_eq (by simp [T]))
    calc ‖∑ a, star (M a b) * e a‖ ^ 2 ≤ (∑ a ∈ T, ‖M a b‖ * ‖e a‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ a ∈ T, ‖M a b‖ ^ 2) * ∑ a ∈ T, ‖e a‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = ∑ a ∈ T, ∑ a' ∈ T, ‖e a‖ ^ 2 * (if κ a' = κ a then ‖M a' b‖ ^ 2 else 0) := by
          rw [mul_comm, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun a' ha' ↦ ?_
          rw [ite_eq_left (hκ' a' a b (Finset.mem_filter.mp ha').2 (Finset.mem_filter.mp ha).2)]
      _ ≤ _ := by
          refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ T) fun a' _ _ ↦ ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun a _ _ ↦
              Finset.sum_nonneg fun a' _ ↦ ?_) <;> split_ifs <;> positivity
  rw [hval]
  calc ∑ b, ‖∑ a, star (M a b) * e a‖ ^ 2
      ≤ ∑ b, ∑ a, ∑ a', ‖e a‖ ^ 2 * (if κ a' = κ a then ‖M a' b‖ ^ 2 else 0) :=
        Finset.sum_le_sum fun b _ ↦ hb b
    _ = ∑ a, ‖e a‖ ^ 2 * ∑ a', ∑ b, (if κ a' = κ a then ‖M a' b‖ ^ 2 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a' _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ a, ‖e a‖ ^ 2 * ε :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hε' _) (by positivity)
    _ = ε := by rw [← Finset.sum_mul, hnorm, one_mul]

end ManyBody
