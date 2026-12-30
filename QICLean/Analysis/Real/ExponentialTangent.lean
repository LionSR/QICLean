/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import QICLean.Init.EmptyIndex
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Error of the supporting line of the exponential

For an exponential based at `x` and tested at `t` the tangent error is at least
the square of the change in the half exponential. An upper bound uses the
squared displacement with endpoint weights one third and one sixth. The
weights match the quadratic and cubic coefficients at the point of tangency.
-/

@[expose] public section

namespace Real

/-- A square root bound on the error of the supporting line. -/
theorem exp_half_sub_sq_le_tangent_error (x t : ℝ) :
    (exp (x / 2) - exp (t / 2)) ^ 2 ≤ exp x * x - (1 + t) * exp x + exp t := by
  have hd := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t / 2 - x / 2)) (exp_pos x).le
  rw [← exp_add, show t / 2 - x / 2 + x = x / 2 + t / 2 by ring, exp_add] at hd
  rw [sub_sq, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
  norm_num [mul_div_cancel₀]
  linarith

private theorem exp_tangent_error_le_at_zero (x : ℝ) :
    0 ≤ x ^ 2 + exp x * (2 * x ^ 2 - 6 * x + 6) - 6 := by
  let f := fun y : ℝ ↦ y ^ 2 + exp y * (2 * y ^ 2 - 6 * y + 6) - 6
  have hd (y : ℝ) : HasDerivAt f (2 * y * (exp y * (y - 1) + 1)) y := by
    have hq := (((hasDerivAt_pow 2 y).const_mul 2).fun_sub
      ((hasDerivAt_id' y).const_mul 6)).add_const 6
    refine (((hasDerivAt_pow 2 y).fun_add
      ((Real.hasDerivAt_exp y).fun_mul hq)).sub_const 6).congr_deriv ?_
    norm_num
    ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hd y).continuousAt
  have h (y : ℝ) : 0 ≤ exp y * (y - 1) + 1 := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (exp_pos y).le
    rw [← exp_add, neg_add_cancel, exp_zero] at hh
    linarith
  change 0 ≤ f x
  rw [← show f 0 = 0 by norm_num [f]]
  rcases le_total x 0 with hx | hx
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0) hc.continuousOn
      (fun y _ ↦ (hd y).hasDerivWithinAt) ?_ hx Set.self_mem_Iic hx
    exact fun y hy ↦ mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (interior_subset hy)) (h y)
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hc.continuousOn
      (fun y _ ↦ (hd y).hasDerivWithinAt) ?_ Set.self_mem_Ici hx hx
    exact fun y hy ↦ mul_nonneg (mul_nonneg (by norm_num) (interior_subset hy)) (h y)

/-- The weighted endpoint estimate for the exponential tangent error holds
on both sides of the point of tangency. -/
theorem exp_tangent_error_le (x t : ℝ) :
    exp x * x - (1 + t) * exp x + exp t ≤
      (x - t) * ((1 / 3) * exp x + exp t / 6) * (x - t) := by
  have h := mul_nonneg (exp_tangent_error_le_at_zero (x - t)) (exp_pos t).le
  rw [sub_mul, add_mul, mul_right_comm (exp (x - t)), ← exp_add, sub_add_cancel] at h
  linarith

end Real
