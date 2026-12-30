/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Convexity.LogExpectation
import QICLean.Analysis.TraceInequality.NormalizedTrace
import QICLean.Analysis.Exponential.CubicRemainder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Global cubic error for the logarithm of an averaged exponential

For a positive unital linear map between arbitrary finite matrix
algebras,
`‖log T(exp A) - T A - (T(A²) - (T A)²)/2‖ ≤ ‖A‖³`.
The proof uses order bounds on both remainders of the ordinary
exponential. Neither a smallness assumption nor an exponential
prefactor is necessary.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace IsPositiveMap

private theorem sub_interval {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} {a b : ℝ} (ha : a ≤ b)
    (hp : P ∈ Set.Icc (a • 1) (b • 1)) (hq : Q ∈ Set.Icc (a • 1) (b • 1)) :
    ‖P - Q‖ ≤ b - a := by
  refine norm_le_of_abs_le (sub_nonneg.mpr ha) ?_ ?_
  · rw [sub_smul]
    exact sub_le_sub hp.2 hq.1
  · rw [sub_smul, neg_sub]
    exact sub_le_sub hp.1 hq.2

private theorem quadratic_error {n : Type*} [Fintype n] [DecidableEq n]
    {Y U : Matrix n n ℂ} {r : ℝ} (hy : ‖Y‖ ≤ r) (hu : ‖U‖ ≤ r)
    (hd : ‖Y - U‖ ≤ 19 / 30 * r ^ 2) :
    ‖(2 : ℝ)⁻¹ • (Y ^ 2 - U ^ 2)‖ ≤ 19 / 30 * r ^ 3 := by
  have hr := (norm_nonneg _).trans hy
  rw [show Y ^ 2 - U ^ 2 = Y * (Y - U) + (Y - U) * U by noncomm_ring,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (by positivity : 0 ≤ (2 : ℝ)⁻¹)).trans ?_
  calc
    _ ≤ (2 : ℝ)⁻¹ * (r * (19 / 30 * r ^ 2) + (19 / 30 * r ^ 2) * r) := by gcongr
    _ = _ := by ring

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} {A : Matrix m m ℂ}
    (hT : IsPositiveMap T) (hu : T 1 = 1) (hA : A.IsHermitian)

include hT hu hA

/-- The variance of a Hermitian observable under a positive unital
map is positive and bounded by the square of its norm. -/
theorem variance_bounds :
    T (A ^ 2) - T A ^ 2 ∈ Set.Icc 0 ((‖A‖ ^ 2) • 1) := by
  have he := hT.map_le_map ((hA.pow 2).le_smul_one_of_norm_le
    (show ‖A ^ 2‖ ≤ ‖A‖ ^ 2 by rw [sq, sq]; exact norm_mul_le _ _))
  rw [map_real_smul_one hu] at he
  exact ⟨sub_nonneg.mpr (hT.sq_map_le_map_sq hu hA),
    (sub_le_self _ (hT.map_isHermitian hA).isSelfAdjoint.sq_nonneg).trans he⟩

private theorem small_difference [Nonempty m] (hs : ‖A‖ ≤ 2 / 3) :
    ‖CFC.log (T (exp A)) - T A‖ ≤ 19 / 30 * ‖A‖ ^ 2 := by
  have he := hT.map_le_map (hA.exp_sub_linear_le_small le_rfl hs)
  rw [map_real_smul_one hu] at he
  have hd := hT.log_map_exp_sub_bounds hu hA
  exact norm_le_of_abs_le (by positivity) (hd.2.trans he)
    ((neg_nonpos.mpr (smul_nonneg (by positivity) zero_le_one)).trans hd.1)

private theorem small_cubic [Nonempty m] [Nonempty n] (hs : ‖A‖ ≤ 2 / 3) :
    ‖CFC.log (T (exp A)) - T A - (2 : ℝ)⁻¹ • (T (A ^ 2) - T A ^ 2)‖ ≤ ‖A‖ ^ 3 := by
  let Y := CFC.log (T (exp A))
  have hy : Y.IsHermitian := IsSelfAdjoint.log
  have hyn : ‖Y‖ ≤ ‖A‖ := hT.norm_log_map_exp_le hu hA
  have h₁ := hA.exp_sub_quadratic_bounds le_rfl hs
  have h₂ := hy.exp_sub_quadratic_bounds hyn hs
  have h₃ : T (exp A - (1 + A + (2 : ℝ)⁻¹ • A ^ 2)) ∈
      Set.Icc ((-(‖A‖ ^ 3 / 6)) • 1) ((‖A‖ ^ 3 / 5) • 1) := by
    simpa only [Set.mem_Icc, map_real_smul_one hu] using
      And.intro (hT.map_le_map h₁.1) (hT.map_le_map h₁.2)
  have h₄ := sub_interval (le_trans (neg_nonpos.mpr (by positivity : 0 ≤ ‖A‖ ^ 3 / 6))
    (by positivity : 0 ≤ ‖A‖ ^ 3 / 5)) h₃ h₂
  have h₅ := quadratic_error hyn (hT.norm_map_le_of_unital hu hA)
    (hT.small_difference hu hA hs)
  have ht : T ((2 : ℝ)⁻¹ • A ^ 2) = (2 : ℝ)⁻¹ • T (A ^ 2) := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  have he : exp Y = T (exp A) := hT.exp_log_map_exp hu hA
  rw [he, map_sub, map_add, map_add, hu, ht] at h₄
  have hi : Y - T A - (2 : ℝ)⁻¹ • (T (A ^ 2) - T A ^ 2) =
      (T (exp A) - (1 + T A + (2 : ℝ)⁻¹ • T (A ^ 2)) -
       (T (exp A) - (1 + Y + (2 : ℝ)⁻¹ • Y ^ 2))) -
      (2 : ℝ)⁻¹ • (Y ^ 2 - T A ^ 2) := by
    simp only [smul_sub]
    abel
  change ‖Y - _ - _‖ ≤ _
  rw [hi]
  exact ((norm_sub_le ..).trans (add_le_add h₄ h₅)).trans_eq (by ring)

private theorem large_difference [Nonempty m] (hs : 2 / 3 ≤ ‖A‖) :
    CFC.log (T (exp A)) - T A ∈ Set.Icc 0 ((‖A‖ ^ 3) • 1) := by
  have hd := hT.log_map_exp_sub_bounds hu hA
  refine ⟨hd.1, ?_⟩
  rcases le_total ‖A‖ 2 with ha | ha
  · have he := hT.map_le_map (hA.exp_sub_linear_le_middle hs ha)
    rw [map_real_smul_one hu] at he
    exact hd.2.trans he
  have hy : (CFC.log (T (exp A))).IsHermitian := IsSelfAdjoint.log
  refine (hy.sub (hT.map_isHermitian hA)).le_smul_one_of_norm_le
    (((norm_sub_le ..).trans (add_le_add (hT.norm_log_map_exp_le hu hA)
      (hT.norm_map_le_of_unital hu hA))).trans ?_)
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg ‖A‖)]

/-- **Cubic cumulant bound for positive unital maps.** The error in
the operator variance expansion has no matrix-size or temperature
prefactor. -/
theorem norm_log_map_exp_sub_variance_le [Nonempty m] [Nonempty n] :
    ‖CFC.log (T (exp A)) - T A - (2 : ℝ)⁻¹ • (T (A ^ 2) - T A ^ 2)‖ ≤ ‖A‖ ^ 3 := by
  rcases le_total ‖A‖ (2 / 3) with hs | hs
  · exact hT.small_cubic hu hA hs
  have hv := hT.variance_bounds hu hA
  have hb : (2 : ℝ)⁻¹ • (T (A ^ 2) - T A ^ 2) ∈
      Set.Icc ((0 : ℝ) • (1 : Matrix n n ℂ)) ((‖A‖ ^ 3) • 1) := by
    rw [zero_smul]
    refine ⟨smul_nonneg (by norm_num) hv.1, ?_⟩
    refine (smul_le_smul_of_nonneg_left hv.2 (by norm_num : 0 ≤ (2 : ℝ)⁻¹)).trans ?_
    rw [smul_smul]
    exact smul_le_smul_of_nonneg_right
      (by nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg ‖A‖)]) zero_le_one
  have hd := hT.large_difference hu hA hs
  simpa using sub_interval (show (0 : ℝ) ≤ ‖A‖ ^ 3 by positivity)
    (by simpa using hd) hb

end IsPositiveMap
