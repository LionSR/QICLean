/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.UnitaryCovariance
import QICLean.Analysis.Norm.MatrixToEuclidean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centered observables in an approximately invariant state

Work with the expectation itself as the coefficient of the
approximate eigenvector. This avoids choosing a phase and uses
the standard deviation once per occurrence of the unitary.
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
  {Ω : EuclideanSpace ℂ n} {U W A B : Matrix n n ℂ} {ν η : ℝ}

local notation "T" => toEuclideanCLM (n := n) (𝕜 := ℂ)
variable {P D F : Matrix n n ℂ} {κ ε ζ : ℝ} {c : ℂ}

theorem sqrt_vectorVariance_le_norm (hΩ : ‖Ω‖ = 1) (A : Matrix n n ℂ) :
    √(vectorVariance Ω A) ≤ ‖A‖ := by
  have h := vectorVariance_le hΩ A 0
  rw [zero_smul, sub_zero] at h
  refine (Real.sqrt_le_sqrt h).trans ?_
  rw [Real.sqrt_sq (norm_nonneg _)]
  simpa only [hΩ, mul_one] using norm_toEuclideanCLM_apply_le A Ω

theorem norm_inner_le_of_unit (hΩ : ‖Ω‖ = 1) (A : Matrix n n ℂ) :
    ‖⟪Ω, T A Ω⟫_ℂ‖ ≤ ‖A‖ := by
  simpa only [hΩ, mul_one] using norm_inner_toEuclideanCLM_le A Ω Ω

theorem norm_sub_inner_smul_le (hΩ : ‖Ω‖ = 1) (A : Matrix n n ℂ) :
    ‖A - ⟪Ω, T A Ω⟫_ℂ • (1 : Matrix n n ℂ)‖ ≤ 2 * ‖A‖ := by
  rw [two_mul]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (CStarRing.norm_le_one_of_mem_unitary (one_mem _))).trans (norm_inner_le_of_unit hΩ _)

/-- The change in an expectation is a difference of two
covariances. This gives the pure-state trace distance constant. -/
theorem norm_inner_conj_sub_le_variance (hΩ : ‖Ω‖ = 1) (hU : U ∈ unitaryGroup n ℂ)
    (A : Matrix n n ℂ) :
    ‖⟪Ω, T (Uᴴ * A * U) Ω⟫_ℂ - ⟪Ω, T A Ω⟫_ℂ‖ ≤ 2 * ‖A‖ * √(vectorVariance Ω U) := by
  have h1 := norm_inner_mul_sub_le_variance hΩ Uᴴ (A * U)
  have h2 := norm_inner_mul_sub_le_variance hΩ (A * U) Uᴴ
  rw [conjTranspose_conjTranspose, ← mul_assoc, mul_comm (√_)] at h1
  rw [vectorVariance_conjTranspose hΩ hU, mul_assoc A U, ← star_eq_conjTranspose U,
    mem_unitaryGroup_iff.mp hU, mul_one, mul_comm ⟪Ω, T (A * U) Ω⟫_ℂ] at h2
  have h3 := (norm_mul_le A U).trans (mul_le_of_le_one_right (norm_nonneg _)
    (CStarRing.norm_le_one_of_mem_unitary hU))
  have h4 := (sqrt_vectorVariance_le_norm hΩ (A * U)).trans h3
  have h5 := sqrt_vectorVariance_le_norm hΩ (A * U)ᴴ
  rw [← star_eq_conjTranspose, norm_star] at h5
  have h6 := h1.trans (mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _))
  have h7 := h2.trans (mul_le_mul_of_nonneg_right (h5.trans h3) (Real.sqrt_nonneg _))
  rw [norm_sub_rev] at h7
  rw [mul_assoc 2, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h6 h7)

/-- The cost of conjugating an approximate eigenvector relation
depends on the centered norm of the observable. -/
theorem norm_conj_apply_sub_le_variance (hΩ : ‖Ω‖ = 1) (hU : U ∈ unitaryGroup n ℂ)
    (A : Matrix n n ℂ) (c : ℂ) :
    ‖T (Uᴴ * A * U) Ω - c • Ω‖ ≤
      ‖T A Ω - c • Ω‖ + ‖A - c • (1 : Matrix n n ℂ)‖ * √(vectorVariance Ω U) := by
  let u := ⟪Ω, T U Ω⟫_ℂ
  have hu : ‖u‖ ≤ 1 := (norm_inner_le_of_unit hΩ U).trans
    (CStarRing.norm_le_one_of_mem_unitary hU)
  have h0 : T Uᴴ (T U Ω) = Ω := by
    rw [← mul_apply_eq_comp, ← map_mul, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU,
      map_one, one_apply_eq_self]
  have h1 : T (Uᴴ * A * U) Ω - c • Ω =
      T Uᴴ (u • (T A Ω - c • Ω) +
        T (A - c • (1 : Matrix n n ℂ)) (T U Ω - u • Ω)) := by
    have h2 : u • (T A Ω - c • Ω) + T (A - c • (1 : Matrix n n ℂ)) (T U Ω - u • Ω) =
        T A (T U Ω) - c • T U Ω := by
      rw [map_sub T, _root_.sub_apply, map_smul T, _root_.smul_apply, map_one,
        one_apply_eq_self, map_sub, map_smul]
      module
    rw [h2, map_sub, map_smul, h0, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  rw [h1, norm_apply_of_mem_unitaryGroup (show Uᴴ ∈ unitaryGroup n ℂ from Unitary.star_mem hU),
    sqrt_vectorVariance]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_toEuclideanCLM_apply_le _ _))
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hu

/-- A small fluctuation of the sum and a small covariance suffice.
The estimate is one-sided and only the first summand needs to
be Hermitian. -/
theorem sqrt_vectorVariance_le_of_add (hΩ : ‖Ω‖ = 1) (hD : D.IsHermitian)
    (h : √(vectorVariance Ω (D + F)) ≤ ε)
    (hc : ‖⟪Ω, T (D * F) Ω⟫_ℂ - ⟪Ω, T D Ω⟫_ℂ * ⟪Ω, T F Ω⟫_ℂ‖ ≤ ζ) :
    √(vectorVariance Ω D) ≤ ε + √ζ := by
  let v := T D Ω - ⟪Ω, T D Ω⟫_ℂ • Ω
  let w := T F Ω - ⟪Ω, T F Ω⟫_ℂ • Ω
  have hc' : ‖⟪v, w⟫_ℂ‖ ≤ ζ := by
    unfold v w
    rw [inner_sub_left, inner_smul_left, inner_sub_right, inner_sub_right, inner_smul_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ, inner_toEuclideanCLM_left,
      inner_toEuclideanCLM_left, hD.eq, RCLike.ofReal_one, one_pow, mul_one, sub_self, mul_zero,
      sub_zero, mul_comm ⟪Ω, T F Ω⟫_ℂ]
    rwa [map_mul, mul_apply_eq_comp] at hc
  have h1 : ‖v + w‖ ≤ ε := by
    rw [sqrt_vectorVariance, map_add, _root_.add_apply, inner_add_right, add_smul] at h
    unfold v w
    rwa [show T D Ω - ⟪Ω, T D Ω⟫_ℂ • Ω + (T F Ω - ⟪Ω, T F Ω⟫_ℂ • Ω) =
      T D Ω + T F Ω - (⟪Ω, T D Ω⟫_ℂ • Ω + ⟪Ω, T F Ω⟫_ℂ • Ω) by abel]
  have h2 : ‖v‖ ^ 2 ≤ ‖v‖ * ε + ζ := by
    have h3 : ‖⟪v, v + w⟫_ℂ - ⟪v, w⟫_ℂ‖ ≤ ‖v‖ * ε + ζ :=
      (norm_sub_le _ _).trans (add_le_add
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) hc')
    rw [inner_add_right, add_sub_cancel_right, inner_self_eq_norm_sq_to_K, norm_pow] at h3
    simpa using h3
  rw [sqrt_vectorVariance]
  change ‖v‖ ≤ _
  have hζ := (norm_nonneg _).trans hc'
  have hε := (norm_nonneg _).trans h1
  by_contra! h3
  nlinarith [Real.sq_sqrt hζ, Real.sqrt_nonneg ζ, mul_nonneg hε (Real.sqrt_nonneg ζ)]

/-- Transport of an approximately conserved quantity has a small
standard deviation. A shift by a scalar is free of cost. -/
theorem sqrt_vectorVariance_le_of_conj_sub (hΩ : ‖Ω‖ = 1)
    (hU : U ∈ unitaryGroup n ℂ) (hν : 0 ≤ ν) (hinv : vectorVariance Ω U ≤ ν ^ 2)
    (hκ : 0 ≤ κ) (hP : vectorVariance Ω P ≤ κ ^ 2)
    (h : ‖D - (Uᴴ * P * U - P)‖ ≤ ε) :
    √(vectorVariance Ω D) ≤ ε + 2 * κ + 2 * ‖P‖ * ν := by
  let l := ⟪Ω, T P Ω⟫_ℂ
  have h1 := norm_apply_sub_le_of_vectorVariance_le hκ hP
  have h2 : ‖T (Uᴴ * P * U) Ω - l • Ω‖ ≤ κ + 2 * ‖P‖ * ν := by
    refine (norm_conj_apply_sub_le_variance hΩ hU P l).trans (add_le_add h1 ?_)
    refine mul_le_mul (norm_sub_inner_smul_le hΩ P) ?_ (Real.sqrt_nonneg _) (by positivity)
    rw [sqrt_vectorVariance]
    exact norm_apply_sub_le_of_vectorVariance_le hν hinv
  have h3 : ‖T (D - (Uᴴ * P * U - P)) Ω‖ ≤ ε := by
    refine (norm_toEuclideanCLM_apply_le _ _).trans ?_
    rwa [hΩ, mul_one]
  have h4 : T D Ω = T (D - (Uᴴ * P * U - P)) Ω +
      (T (Uᴴ * P * U) Ω - l • Ω) + -(T P Ω - l • Ω) := by
    rw [map_sub, map_sub, _root_.sub_apply, _root_.sub_apply]
    abel
  have h5 := vectorVariance_le hΩ D 0
  rw [zero_smul, sub_zero] at h5
  refine (Real.sqrt_le_sqrt h5).trans ?_
  rw [Real.sqrt_sq (norm_nonneg _), h4]
  refine norm_add₃_le.trans ?_
  rw [norm_neg]
  linarith

end Matrix
