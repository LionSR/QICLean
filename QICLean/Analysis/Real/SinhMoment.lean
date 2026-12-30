/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues

/-!
# Exact absolute moments of the hyperbolic kernel

Expanding `1 / sinh²` as a sum of exponentials reduces each moment to
a Gamma integral and a p-series. The normalization appearing in the
strip interpolation formula has second moment `1/3`.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace Real

private noncomputable def sinhSummand (a : ℝ) (m n : ℕ) (x : ℝ) : ℝ :=
  4 * π * n * (|x| ^ m * exp (-(2 * a * n * |x|)))

private theorem integral_sinhSummand {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ∫ x : ℝ, sinhSummand a m n x =
      (4 * π / a * m.factorial / (2 * a) ^ m) * (1 / (n : ℝ) ^ m) := by
  by_cases hn : n = 0
  · subst n
    simp [sinhSummand, show m ≠ 0 by omega]
  have h := integral_rpow_mul_exp_neg_mul_Ioi
    (a := (m : ℝ) + 1) (r := 2 * a * n) (by positivity) (by positivity)
  rw [add_sub_cancel_right, Gamma_nat_eq_factorial, rpow_add_one (by positivity),
    rpow_natCast] at h
  simp_rw [rpow_natCast] at h
  unfold sinhSummand
  rw [integral_const_mul, integral_comp_abs (f := fun t ↦ t ^ m * exp (-(2 * a * n * t))), h]
  rw [div_pow, one_pow, mul_pow (2 * a)]
  field_simp

private theorem tsum_sinhSummand (a : ℝ) (ha : 0 < a) {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    ∑' n, sinhSummand a m n x = π * |x| ^ m / sinh (a * x) ^ 2 := by
  by_cases hx : x = 0
  · subst x
    simp [sinhSummand, show m ≠ 0 by omega]
  have hz : 0 < a * |x| := by positivity
  have hlt : ‖exp (-(2 * (a * |x|)))‖ < 1 := by
    rw [norm_of_nonneg (exp_pos _).le, exp_lt_one_iff]
    linarith
  have hterm (n : ℕ) : sinhSummand a m n x =
      (4 * π * |x| ^ m) * (n * exp (-(2 * (a * |x|))) ^ n) := by
    rw [sinhSummand, ← exp_natCast_mul, show (n : ℝ) * -(2 * (a * |x|)) =
      -(2 * a * n * |x|) by ring]
    ring
  have he : sinh (a * x) ^ 2 = sinh (a * |x|) ^ 2 := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, mul_neg, sinh_neg, neg_sq]
  simp_rw [hterm]
  rw [((hasSum_coe_mul_geometric_of_norm_lt_one hlt).mul_left _).tsum_eq, he,
    sinh_eq, exp_neg, exp_neg, two_mul, exp_add, ← sq]
  have heq : 1 - (exp (a * |x|) ^ 2)⁻¹ =
      (exp (a * |x|) - (exp (a * |x|))⁻¹) / exp (a * |x|) := by field_simp
  rw [heq, div_pow, div_div_eq_mul_div, inv_mul_cancel₀ (by positivity), div_pow,
    div_div_eq_mul_div]
  ring

/-- **Absolute moments of the hyperbolic strip kernel at all scales.**
For `m ≥ 2` the p-series is the real zeta value `ζ(m)`. -/
theorem integral_abs_pow_div_sinh_sq {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 2 ≤ m) :
    ∫ t : ℝ, π * |t| ^ m / sinh (a * t) ^ 2 =
      (4 * π / a * m.factorial / (2 * a) ^ m) * ∑' n : ℕ, 1 / (n : ℝ) ^ m := by
  have hi (n : ℕ) : Integrable (sinhSummand a m n) := by
    by_cases hn : n = 0
    · subst n
      unfold sinhSummand
      simp
    by_contra h
    have h0 := integral_undef h
    rw [integral_sinhSummand ha hm] at h0
    exact (by positivity : 0 < 4 * π / a * (m.factorial : ℝ) / (2 * a) ^ m *
      (1 / (n : ℝ) ^ m)).ne' h0
  have hs := (Real.summable_one_div_nat_pow.mpr hm).mul_left
    (4 * π / a * m.factorial / (2 * a) ^ m)
  have hn (n : ℕ) (x : ℝ) : ‖sinhSummand a m n x‖ = sinhSummand a m n x :=
    norm_of_nonneg (by unfold sinhSummand; positivity)
  have hsum : Summable fun n ↦ ∫ x : ℝ, ‖sinhSummand a m n x‖ := by
    simp_rw [hn, integral_sinhSummand ha hm]
    exact hs
  simp_rw [← tsum_sinhSummand a ha hm]
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  simp_rw [integral_sinhSummand ha hm, tsum_mul_left]

/-- The second moment is elementary by the Basel identity. -/
theorem integral_pi_mul_sq_div_sinh_sq_eq {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, π * t ^ 2 / sinh (a * t) ^ 2 = (π / a) ^ 3 / 3 := by
  have h := integral_abs_pow_div_sinh_sq ha (m := 2) le_rfl
  simp_rw [sq_abs] at h
  rw [h, hasSum_zeta_two.tsum_eq]
  norm_num [Nat.factorial]
  ring

theorem integrable_pi_mul_sq_div_sinh_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ π * t ^ 2 / sinh (a * t) ^ 2) := by
  by_contra h
  exact (by positivity : 0 < (π / a) ^ 3 / 3).ne'
    ((integral_pi_mul_sq_div_sinh_sq_eq ha).symm.trans (integral_undef h))

/-- The moment formula has a finite, strictly positive value. -/
theorem integrable_abs_pow_div_sinh_sq {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 2 ≤ m) :
    Integrable (fun t : ℝ ↦ π * |t| ^ m / sinh (a * t) ^ 2) := by
  have hsum : 0 < ∑' n : ℕ, 1 / (n : ℝ) ^ m :=
    (summable_one_div_nat_pow.mpr hm).tsum_pos (fun _ ↦ by positivity) 1 (by simp)
  by_contra h
  have hzero := (integral_abs_pow_div_sinh_sq ha hm).symm.trans (integral_undef h)
  exact (by positivity : 0 < 4 * π / a * (m.factorial : ℝ) / (2 * a) ^ m *
    ∑' n : ℕ, 1 / (n : ℝ) ^ m).ne' hzero

/-- Trading an exponential weight for part of the strip width. -/
theorem exp_mul_sinh_sq_le {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (t : ℝ) :
    exp (2 * d * |t|) * sinh (a * t) ^ 2 ≤ sinh ((a + d) * t) ^ 2 := by
  have h (c : ℝ) : sinh (c * t) ^ 2 = sinh (c * |t|) ^ 2 := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    rw [abs_of_nonpos ht, mul_neg, sinh_neg, neg_sq]
  rw [h a, h (a + d), mul_assoc, two_mul, exp_add, ← sq, ← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (exp_pos _).le
    (sinh_nonneg_iff.mpr (by positivity))) ?_ 2
  rw [sinh_eq, sinh_eq, mul_div_assoc', mul_sub, ← exp_add, ← exp_add,
    add_mul, add_comm (a * |t|)]
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (exp_le_exp.mpr (by linarith [mul_nonneg hd (abs_nonneg t)])) _) (by norm_num)

/-- A pointwise integrable majorant for every subcritical exponential
weight on the second moment. -/
theorem sinh_moment_weight_le {d : ℝ} (hd : 0 ≤ d) (hlt : d < π) (t : ℝ) :
    π * t ^ 2 / sinh (π * t) ^ 2 * exp (2 * d * |t|) ≤
      π * t ^ 2 / sinh ((π - d) * t) ^ 2 := by
  by_cases ht : t = 0
  · subst t
    simp
  have hp : 0 < π - d := sub_pos.mpr hlt
  have h := exp_mul_sinh_sq_le hp.le hd t
  rw [sub_add_cancel] at h
  rw [div_mul_eq_mul_div, div_le_div_iff₀
    (sq_pos_of_ne_zero (sinh_ne_zero.mpr (mul_ne_zero pi_pos.ne' ht)))
    (sq_pos_of_ne_zero (sinh_ne_zero.mpr (mul_ne_zero hp.ne' ht))), mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Uniform second moment after exponential tilting. -/
theorem integral_sinh_moment_weight_le {d : ℝ} (hd : 0 ≤ d) (hlt : d < π) :
    ∫ t : ℝ, π * t ^ 2 / sinh (π * t) ^ 2 * exp (2 * d * |t|) ≤
      (π / (π - d)) ^ 3 / 3 := by
  rw [← integral_pi_mul_sq_div_sinh_sq_eq (sub_pos.mpr hlt)]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun t ↦ by positivity)
    (integrable_pi_mul_sq_div_sinh_sq (sub_pos.mpr hlt))
    (Filter.Eventually.of_forall (sinh_moment_weight_le hd hlt))

end Real
