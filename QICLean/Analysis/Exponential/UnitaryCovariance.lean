/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.VectorVariance
import QICLean.Analysis.Projection.CommonOverlap
import QICLean.Analysis.Norm.MatrixToEuclidean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unit vector estimates for a group commutator

The expectation of a group commutator differs from one by at
most four times the sum of the two variances. We also keep the
exact envelope as a function of the two separate variances.
-/

@[expose] public section

open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
  {Ω : EuclideanSpace ℂ n} {U W A B : Matrix n n ℂ} {ν η : ℝ}

local notation "T" => toEuclideanCLM (n := n) (𝕜 := ℂ)

theorem sqrt_vectorVariance (Ω : EuclideanSpace ℂ n) (A : Matrix n n ℂ) :
    √(vectorVariance Ω A) = ‖T A Ω - ⟪Ω, T A Ω⟫_ℂ • Ω‖ :=
  Real.sqrt_sq (norm_nonneg _)

theorem vectorVariance_conjTranspose (hΩ : ‖Ω‖ = 1) (hU : U ∈ unitaryGroup n ℂ) :
    vectorVariance Ω Uᴴ = vectorVariance Ω U := by
  have hU' : Uᴴ ∈ unitaryGroup n ℂ := Unitary.star_mem hU
  rw [vectorVariance_eq_of_mem_unitaryGroup hΩ hU',
    vectorVariance_eq_of_mem_unitaryGroup hΩ hU,
    ← inner_toEuclideanCLM_left, ← inner_conj_symm, RCLike.norm_conj]

theorem vectorVariance_le_one (hΩ : ‖Ω‖ = 1) (hU : U ∈ unitaryGroup n ℂ) :
    vectorVariance Ω U ≤ 1 := by
  rw [vectorVariance_eq_of_mem_unitaryGroup hΩ hU]
  exact sub_le_self _ (sq_nonneg _)

/-- Cauchy-Schwarz for a matrix covariance, with the adjoint on
the first variance. -/
theorem norm_inner_mul_sub_le_variance (hΩ : ‖Ω‖ = 1) (A B : Matrix n n ℂ) :
    ‖⟪Ω, T (A * B) Ω⟫_ℂ - ⟪Ω, T A Ω⟫_ℂ * ⟪Ω, T B Ω⟫_ℂ‖ ≤
      √(vectorVariance Ω Aᴴ) * √(vectorVariance Ω B) := by
  rw [sqrt_vectorVariance, sqrt_vectorVariance]
  refine le_trans (le_of_eq (congrArg norm ?_)) (norm_inner_le_norm (𝕜 := ℂ) _ _)
  rw [inner_sub_left, inner_smul_left, inner_sub_right, inner_sub_right, inner_smul_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ, inner_toEuclideanCLM_left,
    inner_toEuclideanCLM_left, conjTranspose_conjTranspose, map_mul, mul_apply_eq_comp]
  rw [RCLike.ofReal_one, one_pow, mul_one, sub_self, mul_zero, sub_zero, mul_comm ⟪Ω, T A Ω⟫_ℂ]

/-- The sharp upper bound for the group commutator defect, as a
function of the individual unitary variances. -/
noncomputable def unitaryCommutatorBound (x y : ℝ) : ℝ :=
  2 * (1 - (max 0 (√(1 - x) * √(1 - y) - √x * √y)) ^ 2)

/-- The two orders of applying the unitaries have overlaps in
the same disk, of radius the product of standard deviations. -/
theorem norm_groupCommutator_sub_one_le (hΩ : ‖Ω‖ = 1)
    (hU : U ∈ unitaryGroup n ℂ) (hW : W ∈ unitaryGroup n ℂ) :
    ‖⟪Ω, T (Uᴴ * W * U * Wᴴ) Ω⟫_ℂ - 1‖ ≤
      unitaryCommutatorBound (vectorVariance Ω U) (vectorVariance Ω W) := by
  have hW' : Wᴴ ∈ unitaryGroup n ℂ := Unitary.star_mem hW
  have h1 := norm_inner_mul_sub_le_variance hΩ Wᴴ U
  have h2 := norm_inner_mul_sub_le_variance hΩ U Wᴴ
  rw [conjTranspose_conjTranspose, mul_comm (√_)] at h1
  rw [vectorVariance_conjTranspose hΩ hU, vectorVariance_conjTranspose hΩ hW,
    mul_comm ⟪Ω, T U Ω⟫_ℂ] at h2
  have hu {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) : ‖T V Ω‖ ≤ 1 := by
    rw [norm_apply_of_mem_unitaryGroup hV, hΩ]
  have he {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) : ‖⟪Ω, T V Ω⟫_ℂ‖ ≤ 1 := by
    simpa only [hΩ, one_mul, norm_apply_of_mem_unitaryGroup hV] using
      norm_inner_le_norm (𝕜 := ℂ) Ω (T V Ω)
  have hv {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) :
      ‖⟪Ω, T V Ω⟫_ℂ‖ = √(1 - vectorVariance Ω V) := by
    rw [vectorVariance_eq_of_mem_unitaryGroup hΩ hV, sub_sub_cancel, Real.sqrt_sq (norm_nonneg _)]
  have hc : ‖⟪Ω, T Wᴴ Ω⟫_ℂ * ⟪Ω, T U Ω⟫_ℂ‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (he hW')).trans (he hU)
  have h := norm_inner_sub_one_le_of_disk hΩ (hu (mul_mem hW' hU)) (hu (mul_mem hU hW')) hc h1 h2
  rw [inner_toEuclideanCLM_left, ← mul_apply_eq_comp, ← map_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, ← mul_assoc, norm_mul, hv hW', hv hU,
    vectorVariance_conjTranspose hΩ hW, mul_comm (√(1 - vectorVariance Ω W))] at h
  exact h

/-- At fixed sum, the worst case occurs at equal variances. -/
theorem unitaryCommutatorBound_le_sum {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    unitaryCommutatorBound x y ≤ 2 * (1 - (max 0 (1 - (x + y))) ^ 2) := by
  let a := √(1 - x) * √(1 - y)
  let b := √x * √y
  have h1 : a ^ 2 - b ^ 2 = 1 - (x + y) := by
    unfold a b
    rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hx.2),
      Real.sq_sqrt (sub_nonneg.mpr hy.2), Real.sq_sqrt hx.1, Real.sq_sqrt hy.1]
    ring
  have h2 : a + b ≤ 1 := by
    have hu := sq_nonneg (√(1 - x) - √(1 - y))
    have hv := sq_nonneg (√x - √y)
    rw [sub_sq, Real.sq_sqrt (sub_nonneg.mpr hx.2), Real.sq_sqrt (sub_nonneg.mpr hy.2)] at hu
    rw [sub_sq, Real.sq_sqrt hx.1, Real.sq_sqrt hy.1] at hv
    unfold a b
    linarith
  have h3 : max 0 (1 - (x + y)) ≤ max 0 (a - b) := by
    rw [← h1, sq_sub_sq, mul_comm (a + b)]
    exact max_le (le_max_left _ _) ((mul_le_mul (le_max_right _ _) h2
      (by unfold a b; positivity) (le_max_left _ _)).trans_eq (mul_one _))
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (pow_le_pow_left₀ (le_max_left _ _) h3 2) _) zero_le_two

theorem unitaryCommutatorBound_le_four_mul {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : unitaryCommutatorBound x y ≤ 4 * (x + y) := by
  refine (unitaryCommutatorBound_le_sum hx hy).trans ?_
  rcases le_total 0 (1 - (x + y)) with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (x + y)]
  rw [max_eq_left h]
  linarith

/-- The expectation error is quadratic in the residuals on the
state. No operator norm of a commutator is needed. -/
theorem norm_groupCommutator_sub_one_le_variance (hΩ : ‖Ω‖ = 1)
    (hU : U ∈ unitaryGroup n ℂ) (hW : W ∈ unitaryGroup n ℂ) :
    ‖⟪Ω, T (Uᴴ * W * U * Wᴴ) Ω⟫_ℂ - 1‖ ≤
      4 * (vectorVariance Ω U + vectorVariance Ω W) :=
  (norm_groupCommutator_sub_one_le hΩ hU hW).trans (unitaryCommutatorBound_le_four_mul
    ⟨vectorVariance_nonneg _ _, vectorVariance_le_one hΩ hU⟩
    ⟨vectorVariance_nonneg _ _, vectorVariance_le_one hΩ hW⟩)

end Matrix
