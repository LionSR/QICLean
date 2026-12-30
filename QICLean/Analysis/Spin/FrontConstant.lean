/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.FrontScale
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Critical coefficient of the stretched-exponential front

A tangent to `a x^α` of slope `b` matches the cubic exponent at
the unique transition between admissible and inadmissible radius
coefficients. We use the contact point `2 α b² / 3`.
-/

@[expose] public section

open Real

namespace SpinRotation

variable {a α C x : ℝ}

/-- Tilt multiplier where the profiles are tangent. -/
noncomputable def criticalTilt (a α : ℝ) : ℝ :=
  (3 * a / 2 * (2 * α / 3) ^ α) ^ widthPower α

/-- Threshold coefficient of `t^(1/(3-2α))` beyond radius `2t`. -/
noncomputable def criticalWidth (a α : ℝ) : ℝ :=
  (1 - 2 * α / 3) * criticalTilt a α ^ 2

theorem criticalTilt_pos (ha : 0 < a) (hα : 0 < α) : 0 < criticalTilt a α := by
  unfold criticalTilt
  positivity

theorem criticalWidth_pos (ha : 0 < a) (hα : 0 < α) (hα' : α ≤ 1) :
    0 < criticalWidth a α :=
  mul_pos (by linarith) (sq_pos_of_pos (criticalTilt_pos ha hα))

theorem contact_distance (a α : ℝ) :
    criticalTilt a α ^ 2 - criticalWidth a α = 2 * α / 3 * criticalTilt a α ^ 2 := by
  unfold criticalWidth
  ring

/-- The critical stretched profile and the cubic rate agree here. -/
theorem contact_value (ha : 0 < a) (hα : 0 < α) (hα' : α ≤ 1) :
    a * (criticalTilt a α ^ 2 - criticalWidth a α) ^ α =
      2 / 3 * criticalTilt a α ^ 3 := by
  let b := criticalTilt a α
  have hb : 0 < b := criticalTilt_pos ha hα
  have he : b ^ (3 - 2 * α) = 3 * a / 2 * (2 * α / 3) ^ α := by
    unfold b criticalTilt
    rw [← rpow_mul (by positivity), widthPower,
      div_mul_cancel₀ _ (by linarith : 3 - 2 * α ≠ 0), rpow_one]
  have hp : b ^ 3 = 3 * a / 2 * (2 * α / 3) ^ α * (b ^ 2) ^ α := by
    rw [← he, ← rpow_natCast_mul hb.le, ← rpow_add hb]
    norm_num
  rw [contact_distance, mul_rpow (by positivity) (by positivity)]
  change a * (_ * (b ^ 2) ^ α) = 2 / 3 * b ^ 3
  rw [hp]
  ring

/-- A tangent line majorizes the entire required decay exponent. -/
theorem front_tangent (ha : 0 < a) (hα : 0 < α) (hα' : α ≤ 1) (hx : 0 ≤ x) :
    a * x ^ α ≤ criticalTilt a α * (x + criticalWidth a α) - criticalTilt a α ^ 3 / 3 := by
  let b := criticalTilt a α
  let y := b ^ 2 - criticalWidth a α
  have hb : 0 < b := criticalTilt_pos ha hα
  have hy : 0 < y := by
    unfold y b
    rw [contact_distance]
    positivity
  have hh := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ x / y - 1 by linarith [div_nonneg hx hy.le]) hα.le hα'
  rw [add_sub_cancel] at hh
  have he : a * y ^ α = 2 / 3 * b ^ 3 := contact_value ha hα hα'
  calc
    _ = a * y ^ α * (x / y) ^ α := by
      rw [mul_assoc, ← mul_rpow hy.le (div_nonneg hx hy.le), mul_div_cancel₀ _ hy.ne']
    _ ≤ a * y ^ α * (1 + α * (x / y - 1)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by
      rw [he]
      field_simp
      unfold y b criticalWidth
      ring

/-- A smaller radius violates the limiting inequality at the contact site. -/
theorem beyond_contact (ha : 0 < a) (hα : 0 < α) (hα' : α ≤ 1) (hC : C < criticalWidth a α) :
    2 / 3 * criticalTilt a α ^ 3 < a * (criticalTilt a α ^ 2 - C) ^ α := by
  rw [← contact_value ha hα hα']
  refine mul_lt_mul_of_pos_left (rpow_lt_rpow ?_ (sub_lt_sub_left hC _) hα) ha
  rw [contact_distance]
  positivity

end SpinRotation
