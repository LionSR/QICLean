/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.BernsteinScalar
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Cubic minorant of the exponential

The third Taylor polynomial bounds the real exponential from below
on the entire line. This controls the negative part of the error
after truncation at degree two.
-/

@[expose] public section

namespace Real

/-- Global third-order lower support at zero. -/
theorem cubic_le_exp (x : ℝ) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ exp x := by
  let f := fun t : ℝ ↦ exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)
  have hd (t : ℝ) : HasDerivAt f (exp t - (1 + t + t ^ 2 / 2)) t := by
    refine ((Real.hasDerivAt_exp t).fun_sub ((((hasDerivAt_id' t).const_add 1).fun_add
      ((hasDerivAt_pow 2 t).div_const 2)).fun_add
      ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv ?_
    norm_num
    ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have hz : f 0 = 0 := by norm_num [f]
  rw [← sub_nonneg]
  change 0 ≤ f x
  rw [← hz]
  rcases le_total x 0 with hx | hx
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0) hc.continuousOn
      (fun t _ ↦ (hd t).hasDerivWithinAt) ?_ hx Set.self_mem_Iic hx
    exact fun _ ht ↦ sub_nonpos.mpr
      (exp_le_one_add_add_sq_div_two_of_nonpos (interior_subset ht))
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hc.continuousOn
      (fun t _ ↦ (hd t).hasDerivWithinAt) ?_ Set.self_mem_Ici hx hx
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    linarith [sq_div_two_le_exp_sub_sub_one ht']

end Real
