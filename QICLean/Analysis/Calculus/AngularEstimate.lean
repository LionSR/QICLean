/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A Gaussian majorant for an angular Cauchy integral

For time length `T`, the exponential on the real edge will be
`exp (p cos x + q sin x)` with `p = η T` and `q = v T`. Measuring the drop from
its maximum in the angular variable pays for the factor `(exp (q sin x) - 1)/x`.
The estimate stays uniform when the maximum approaches the origin.
-/

@[expose] public section

open Real Set

namespace SineStrip

variable {p q r x u : ℝ}

/-- Direction of the maximum of the combined exponent. -/
theorem exists_angle (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < r) (he : r ^ 2 = p ^ 2 + q ^ 2) :
    ∃ u ∈ Icc 0 (π / 2), r * cos u = p ∧ r * sin u = q := by
  have h : q / r ≤ 1 := (div_le_one hr).mpr (by nlinarith [sq_nonneg p])
  have h₀ : 0 ≤ q / r := by positivity
  refine ⟨arcsin (q / r), ⟨arcsin_nonneg.mpr h₀, arcsin_le_pi_div_two _⟩, ?_, ?_⟩
  · rw [cos_arcsin, show 1 - (q / r) ^ 2 = (p / r) ^ 2 by
        field_simp
        linarith, sqrt_sq (by positivity : 0 ≤ p / r)]
    field_simp
  rw [sin_arcsin ((by norm_num : (-1 : ℝ) ≤ 0).trans h₀) h]
  field_simp

private theorem cos_drop (hx : x ∈ Icc 0 (π / 2)) (hu : u ∈ Icc 0 (π / 2)) :
    cos (x - u) ≤ 1 - 3 / 8 * (x - u) ^ 2 := by
  have hb : (x - u) ^ 2 ≤ 3 := by
    have := abs_le.mpr (show -(π / 2) ≤ x - u ∧ x - u ≤ π / 2 from
      ⟨by linarith [hu.2, hx.1], by linarith [hu.1, hx.2]⟩)
    nlinarith [sq_le_sq.mpr (this.trans (le_abs_self _)), pi_lt_d2, pi_pos]
  nlinarith [cos_le_one_sub_sq_div_two_add_pow_four (x - u),
    mul_le_mul_of_nonneg_right hb (sq_nonneg (x - u))]

private theorem min_le (hx : 0 < x) (hu : 0 ≤ u) (hr : 0 < r) (he : r * sin u = q) :
    min q (1 / x) ≤ 2 * √r * exp (r * (x - u) ^ 2 / 8) := by
  have hr' := sq_sqrt hr.le
  have hs : min q (1 / x) ≤ √r + r * |x - u| := by
    rcases le_total (√r * x) 1 with h | h
    · have h' : r * x ≤ √r := by
        nlinarith [mul_le_mul_of_nonneg_left h (sqrt_nonneg r),
          congrArg (fun s ↦ s * x) hr']
      have ht := mul_le_mul_of_nonneg_left (sin_le hu) hr.le
      linarith [min_le_left q (1 / x), mul_le_mul_of_nonneg_left
        (neg_le_abs (x - u)) hr.le]
    refine (min_le_right _ _).trans ((div_le_iff₀ hx).mpr ?_)
    nlinarith [mul_nonneg (by positivity : 0 ≤ r * |x - u|) hx.le]
  have hsq : (√r * |x - u|) ^ 2 = r * (x - u) ^ 2 := by
    rw [mul_pow, sq_abs, hr']
  have ht : 1 + √r * |x - u| ≤ 2 * exp (r * (x - u) ^ 2 / 8) := by
    nlinarith [sq_nonneg (√r * |x - u| - 2), add_one_le_exp (r * (x - u) ^ 2 / 8)]
  refine hs.trans ?_
  have heq : √r + r * |x - u| = √r * (1 + √r * |x - u|) := by
    rw [mul_add, mul_one, ← mul_assoc, ← pow_two, hr']
  rw [heq, mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (sqrt_nonneg _)

private theorem exp_diff_le (hx : 0 < x) (hq : 0 ≤ q) :
    (exp (q * sin x) - 1) / x ≤ min q (1 / x) * exp (q * sin x) := by
  let z := q * sin x
  have hb : exp z - 1 ≤ z * exp z := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-z)) (exp_pos z).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h
    linarith
  rw [min_mul_of_nonneg _ _ (exp_pos _).le]
  apply le_min
  · rw [div_le_iff₀ hx]
    exact hb.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sin_le hx.le) hq) (exp_pos z).le).trans_eq (by dsimp [z]; ring))
  rw [div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hx.le

/-- The square root in the height cancels the width of the angular Gaussian. -/
theorem angular_le (hx : x ∈ Ioc 0 (π / 2)) (hu : u ∈ Icc 0 (π / 2))
    (hr : 0 < r) (hq : 0 ≤ q) (hp' : r * cos u = p) (hq' : r * sin u = q) :
    exp (p * cos x) * ((exp (q * sin x) - 1) / x) ≤
      2 * √r * exp r * exp (-(r / 4) * (x - u) ^ 2) := by
  have hd : p * cos x + q * sin x ≤ r - 3 / 8 * (r * (x - u) ^ 2) := by
    have h := mul_le_mul_of_nonneg_left (cos_drop (Ioc_subset_Icc_self hx) hu) hr.le
    rw [cos_sub] at h
    rw [← hp', ← hq']
    linarith
  refine (mul_le_mul_of_nonneg_left ((exp_diff_le hx.1 hq).trans
    (mul_le_mul_of_nonneg_right (min_le hx.1 hu.1 hr hq') (exp_pos _).le))
    (exp_pos (p * cos x)).le).trans ?_
  rw [mul_assoc (2 * √r), mul_left_comm (exp (p * cos x)), ← exp_add, ← exp_add,
    mul_assoc (2 * √r), ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

end SineStrip
