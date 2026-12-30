/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.CauchyTransform

/-!
# Locality profile for a regularized Cauchy filter

The zero of the Lieb–Robinson estimate cancels the singularity of the Cauchy kernel.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace GaussianFilter

/-- The Cauchy pole away from zero admits a regularizer-independent bound. -/
theorem norm_inv_cauchyDenominator_le_abs_time (ε : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ‖((ε : ℂ) - Complex.I * t)⁻¹‖ ≤ |t|⁻¹ := by
  have hnorm : |t| ≤ ‖(ε : ℂ) - Complex.I * t‖ := by
    simpa using Complex.abs_im_le_norm ((ε : ℂ) - Complex.I * t)
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le (abs_pos.mpr ht) hnorm

private theorem exp_sub_one_le_mul_exp (x : ℝ) :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith

/-- The pointwise cost of the regularized Cauchy pole against a Lieb–Robinson estimate. -/
noncomputable def cauchyProfile (ε v t : ℝ) : ℝ :=
  ‖((ε : ℂ) - Complex.I * t)⁻¹‖ * (Real.exp (v * |t|) - 1)

theorem continuous_cauchyProfile {ε : ℝ} (hε : 0 < ε) (v : ℝ) :
    Continuous (cauchyProfile ε v) := by
  have h : Continuous fun t : ℝ ↦ ((ε : ℂ) - Complex.I * t)⁻¹ :=
    (by fun_prop : Continuous fun t : ℝ ↦ (ε : ℂ) - Complex.I * t).inv₀
      (cauchyDenominator_ne_zero hε)
  exact h.norm.mul (by fun_prop)

theorem cauchyProfile_le {v : ℝ} (hv : 0 ≤ v) (ε t : ℝ) :
    cauchyProfile ε v t ≤ v * Real.exp (v * |t|) := by
  by_cases ht : t = 0
  · simpa [cauchyProfile, ht] using hv
  have h0 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hv (abs_nonneg t)))
  refine (mul_le_mul (norm_inv_cauchyDenominator_le_abs_time ε ht)
    (exp_sub_one_le_mul_exp _) h0 (by positivity)).trans_eq ?_
  field_simp

/-- The elementary cutoff bound, valid also for a point mass at zero. -/
theorem integral_cauchyProfile_le (h : ℝ≥0) {T v : ℝ} (hv : 0 ≤ v) (ε : ℝ) :
    (∫ t in Icc (-T) T, cauchyProfile ε v t ∂gaussianReal 0 h) ≤ v * Real.exp (v * T) := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := v * Real.exp (v * T))
    (by finiteness) ?_).trans (mul_le_of_le_one_right (by positivity) measureReal_le_one)
  intro t ht
  have h0 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hv (abs_nonneg t)))
  rw [Real.norm_of_nonneg (show 0 ≤ cauchyProfile ε v t from mul_nonneg (norm_nonneg _) h0)]
  exact (cauchyProfile_le hv _ _).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hv)) hv)

end GaussianFilter
