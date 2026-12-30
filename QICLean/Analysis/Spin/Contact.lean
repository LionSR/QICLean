/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.FrontConstant
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic remainder at the point of contact

Applying concavity in the opposite direction gives a rational lower
bound on a power. This controls the error of the shared tangent
line by a quadratic, without differentiating a fractional power.
-/

@[expose] public section

open Real

namespace SpinRotation

variable {a α x y b : ℝ}

private theorem reverse_tangent (ha : 0 < a) (hα : 0 < α) (hα' : α ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (hb : 0 < b) (hs : a * y ^ α * α = b * y) :
    a * y ^ α + b * (x - y) - a * x ^ α ≤ b / (α * y) * (x - y) ^ 2 := by
  have h := rpow_one_add_le_one_add_mul_self (show -1 ≤ y / x - 1 by
    linarith [div_pos hy hx]) hα.le hα'
  rw [add_sub_cancel, div_rpow hy.le hx.le] at h
  let D := (1 - α) * x + α * y
  have hd : α * y ≤ D := le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hα') hx.le)
  have hd' := (mul_pos hα hy).trans_le hd
  have h₁ : a * y ^ α * x / D ≤ a * x ^ α := by
    rw [div_le_iff₀ hd']
    have hxp := rpow_pos_of_pos hx α
    field_simp at h
    unfold D
    nlinarith only [mul_le_mul_of_nonneg_left h ha.le]
  calc
    _ ≤ a * y ^ α + b * (x - y) - a * y ^ α * x / D := sub_le_sub le_rfl h₁
    _ = b * (1 - α) * (x - y) ^ 2 / D := by
      rw [eq_div_iff hd'.ne', sub_mul, div_mul_cancel₀ _ hd'.ne']
      unfold D
      linarith only [congrArg (fun u ↦ u * (x - y)) hs]
    _ ≤ b * (x - y) ^ 2 / (α * y) := by
      refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        (by positivity) hd
      exact mul_le_of_le_one_right hb.le (sub_le_self _ hα.le)
    _ = _ := by ring

/-- The tangent defect at a positive argument has a global quadratic
upper bound about the contact point. -/
theorem front_tangent_defect (ha : 0 < a) (hα : 0 < α) (hα' : α ≤ 1) (hx : 0 < x) :
    let b := criticalTilt a α
    let y := b ^ 2 - criticalWidth a α
    b * (x + criticalWidth a α) - b ^ 3 / 3 - a * x ^ α ≤ b / (α * y) * (x - y) ^ 2 := by
  let b := criticalTilt a α
  let y := b ^ 2 - criticalWidth a α
  have hb : 0 < b := criticalTilt_pos ha hα
  have he : y = 2 * α / 3 * b ^ 2 := contact_distance a α
  have hy : 0 < y := by rw [he]; positivity
  have hc : a * y ^ α = 2 / 3 * b ^ 3 := contact_value ha hα hα'
  have hs : a * y ^ α * α = b * y := by rw [hc, he]; ring
  refine le_trans (le_of_eq ?_) (reverse_tangent ha hα hα' hx hy hb hs)
  rw [hc]
  unfold b
  ring

end SpinRotation
