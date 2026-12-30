/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.Correction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact comparison with the shifted profile

The tilt bound decomposes into the prescribed stretched-exponential
term, a fifth-order correction and a nonnegative tangent defect.
This identity is useful for both directions of the sharpness proof.
-/

@[expose] public section

open Real Filter Topology

namespace SpinRotation

variable {s b α t a d : ℝ}

/-- Difference between the tangent and stretched decay exponents. -/
noncomputable def tangentDefect (a α x : ℝ) : ℝ :=
  let b := criticalTilt a α
  b * (x + criticalWidth a α) - b ^ 3 / 3 - a * x ^ α

theorem tangentDefect_nonneg (ha : 0 < a) (hα : 0 < α) (hα' : α ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tangentDefect a α x :=
  sub_nonneg.mpr (front_tangent ha hα hα' hx)

/-- Every crossing outside the front can be written in this form by
taking `x` to be the excess distance divided by `R`. -/
theorem fifth_identity (a d : ℝ) (hα : α ≤ 1) (ht : 0 < t)
    {l x : ℝ} (hx : 0 ≤ x) (hl : l - secondSpeed a α d t * t = x * width α t) :
    let u := frontTilt α t
    let b := criticalTilt a α
    excess (b * u) * t - b * u * (l - 2 * t) + a * (l - secondSpeed a α d t * t) ^ α =
      fifth (b * u) * t - b * d * (t * u ^ 5) - tangentDefect a α x * width α t ^ α := by
  dsimp only
  rw [hl, mul_rpow hx (width_pos _ ht).le]
  have he : l - 2 * t = (x + criticalWidth a α) * width α t + d * (t * frontTilt α t ^ 4) := by
    rw [secondSpeed_mul a hα d ht, correction] at hl
    linarith
  rw [he, tangentDefect, fifth]
  have h₁ := congrArg (fun w ↦ criticalTilt a α ^ 3 / 3 * w) (time_mul_frontTilt_cube hα ht)
  have h₂ := congrArg (fun w ↦ criticalTilt a α * (x + criticalWidth a α) * w)
    (frontTilt_mul_width α ht)
  linarith only [h₁, h₂]

theorem fifth_comparison (ha : 0 < a) (hα : 0 < α) (hα' : α ≤ 1) (ht : 0 < t)
    {l : ℝ} (hl : secondSpeed a α d t * t ≤ l) :
    let u := frontTilt α t
    let b := criticalTilt a α
    2 * sinh (b * u) * t - b * u * l + a * (l - secondSpeed a α d t * t) ^ α ≤
      fifth (b * u) * t - b * d * (t * u ^ 5) := by
  let x := (l - secondSpeed a α d t * t) / width α t
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) (width_pos _ ht).le
  have he := fifth_identity a d hα' ht hx (l := l) (div_mul_cancel₀ _ (width_pos _ ht).ne').symm
  have hh := mul_nonneg (tangentDefect_nonneg ha hα hα' hx)
    (rpow_pos_of_pos (width_pos α ht) α).le
  dsimp only at he ⊢
  unfold excess at he
  linarith only [he, hh]

/-- A constant times the target profile follows when the fifth-order
remainder plus the logarithmic prefactor is bounded. -/
theorem min_le_second_profile (ha : 0 < a) (hα : 0 < α) (hα' : α ≤ 1) (ht : 0 < t)
    {K B : ℝ} (hK : 0 < K) (hB : 0 ≤ B)
    (h : log K + fifth (criticalTilt a α * frontTilt α t) * t -
      criticalTilt a α * d * (t * frontTilt α t ^ 5) ≤ B) (l : ℝ) :
    let s := criticalTilt a α * frontTilt α t
    min 1 (K * exp (2 * sinh s * t - s * l)) ≤
      exp B * LinearCone.profile a α (secondSpeed a α d t * t) l := by
  rcases le_total l (secondSpeed a α d t * t) with hi | ho
  · rw [LinearCone.profile_of_le _ hα hi, mul_one]
    exact (min_le_left _ _).trans (one_le_exp hB)
  refine (min_le_right _ _).trans ?_
  rw [LinearCone.profile, max_eq_left (sub_nonneg.mpr ho), ← exp_log hK, ← exp_add, ← exp_add,
    exp_le_exp]
  have he := fifth_comparison ha hα hα' ht ho
  dsimp only at he
  linarith only [h, he]

end SpinRotation
