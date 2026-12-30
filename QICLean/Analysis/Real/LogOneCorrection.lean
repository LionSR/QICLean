/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# One-sided remainders for logarithms and exponentials

The alternating logarithm bounds hold on the entire nonnegative
axis. The lower exponential bound holds uniformly in the argument
with a freely chosen nonnegative tangent parameter.
-/

@[expose] public section

open Set

namespace Real

variable {x t : ℝ}

private theorem grows {f d : ℝ → ℝ} (hf : f 0 = 0)
    (hd : ∀ y, 0 ≤ y → HasDerivAt f (d y) y)
    (hn : ∀ y, 0 ≤ y → 0 ≤ d y) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    intro y hy
    have hy' : 0 ≤ y := interior_subset hy
    rw [(hd y hy').deriv]
    exact hn y hy'
  exact hf.symm.trans_le (hm (by simp) hx hx)

/-- Explicit alternating upper and lower bounds, also for arguments
beyond the radius of convergence of the Taylor series. -/
theorem log_one_add_two_sided (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ log (1 + x) ∧ log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  have h₁ (y : ℝ) (hy : 0 ≤ y) : HasDerivAt (fun y ↦ log (1 + y) - (y - y ^ 2 / 2))
      (y ^ 2 / (1 + y)) y := by
    have h := hasDerivAt_id' y
    convert (((h.const_add 1).log (by positivity)).sub (h.sub ((h.pow 2).div_const 2))) using 1
    norm_num
    field_simp
    ring
  have h₂ (y : ℝ) (hy : 0 ≤ y) :
      HasDerivAt (fun y ↦ y - y ^ 2 / 2 + y ^ 3 / 3 - log (1 + y)) (y ^ 3 / (1 + y)) y := by
    have h := hasDerivAt_id' y
    convert (((h.sub ((h.pow 2).div_const 2)).add ((h.pow 3).div_const 3)).sub
      ((h.const_add 1).log (by positivity))) using 1
    norm_num
    field_simp
    ring
  have hl := grows (by simp) h₁ (fun y hy ↦ by positivity) hx
  have hu := grows (by simp) h₂ (fun y hy ↦ by positivity) hx
  exact ⟨sub_nonneg.mp hl, sub_nonneg.mp hu⟩

/-- Affine minorant obtained by moving the exponential tangent
from zero to `log(1+t)` and bounding the intercept. -/
theorem exp_shifted_minorant (ht : 0 ≤ t) (x : ℝ) :
    1 + x + t * x - t ^ 2 ≤ exp x := by
  have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (x - log (1 + t)))
    (exp_pos (log (1 + t))).le
  rw [← exp_add, sub_add_cancel, exp_log (by positivity)] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_right (log_one_add_le_self
    (by linarith : -1 < t)) (by positivity : 0 ≤ 1 + t)]

/-- A small-argument upper bound retaining a coefficient near one half. -/
theorem exp_quadratic_small (hx : |x| ≤ 3 / 20) :
    exp x ≤ 1 + x + 8 / 15 * x ^ 2 := by
  have h := (abs_le.mp (exp_bound (by linarith : |x| ≤ 1) (by decide : 0 < 3))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [pow_succ |x| 2, sq_abs] at h
  linarith only [h, mul_le_mul_of_nonneg_left hx (sq_nonneg x)]

end Real
