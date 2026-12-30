/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.PeakCenter
public import QICLean.Analysis.Spin.QuinticProfile
import QICLean.Analysis.Spin.Contact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fifth-order comparison at the critical site

For the selected peak the tangent defect is of strictly smaller
order than the fifth-order term. The limiting ratio detects
whether the second radius correction is large enough.
-/

@[expose] public section

open Real Filter Topology

namespace SpinRotation

variable {s b α t a d : ℝ}

/-- Excess distance above the corrected front, in units of the first width. -/
noncomputable def shiftedPosition (a α d t : ℝ) : ℝ :=
  displacement (frontTilt α) (criticalTilt a α) t - criticalWidth a α - d * frontTilt α t ^ 2

local notation "u" => frontTilt α
local notation "b₀" => criticalTilt a α
local notation "c₀" => criticalWidth a α
local notation "j₀" => frontSite (frontTilt α) (criticalTilt a α)

theorem shiftedPosition_eq (a d : ℝ) (hα : α ≤ 1) (ht : 0 < t) :
    (frontSite (frontTilt α) (criticalTilt a α) t).val - secondSpeed a α d t * t =
      shiftedPosition a α d t * width α t := by
  rw [secondSpeed, frontSpeed_mul hα, shiftedPosition, displacement, time_mul_frontTilt_sq hα ht]
  have hw := width_pos α ht
  field_simp
  ring

theorem tendsto_shiftedPosition (ha : 0 < a) (hα : 0 < α) (hα' : α < 1) (d : ℝ) :
    Tendsto (shiftedPosition a α d) atTop (𝓝 (b₀ ^ 2 - c₀)) := by
  have hm := moderateTilt_frontTilt hα hα'
  have hh := ((hm.position (criticalTilt_pos ha hα)).sub_const c₀).sub
    ((hm.small.pow 2).const_mul d)
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hh
  exact hh

theorem shiftedPosition_pos (ha : 0 < a) (hα : 0 < α) (hα' : α < 1) (d : ℝ) :
    ∀ᶠ t in atTop, 0 < shiftedPosition a α d t := by
  apply (tendsto_shiftedPosition ha hα hα' d).eventually
  apply lt_mem_nhds
  rw [contact_distance]
  have := criticalTilt_pos ha hα
  positivity

private theorem tendsto_defect (ha : 0 < a) (hα : 2 / 3 < α) (hα' : α < 1) (d : ℝ) :
    Tendsto (fun t ↦ tangentDefect a α (shiftedPosition a α d t) / u t ^ 2)
      atTop (𝓝 0) := by
  have hp : 0 < α := by linarith
  have hb := criticalTilt_pos ha hp
  let y := b₀ ^ 2 - c₀
  have hx : Tendsto (fun t ↦ (shiftedPosition a α d t - y) / u t) atTop (𝓝 0) := by
    have h := (tendsto_centered_displacement hα hα' hb).sub
      ((tendsto_frontTilt hα').const_mul d)
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hu := frontTilt_pos α ht
    unfold y shiftedPosition
    field_simp
    ring
  have hh := (hx.pow 2).const_mul (b₀ / (α * y))
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [shiftedPosition_pos ha hp hα' d] with t ht
    exact div_nonneg (tangentDefect_nonneg ha hp hα'.le ht.le) (sq_nonneg _)
  filter_upwards [shiftedPosition_pos ha hp hα' d] with t ht
  rw [div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (front_tangent_defect ha hp hα'.le ht) (sq_nonneg _)

/-- Scaled excess of the tilted logarithmic upper bound over the
target profile at the peak, including the exact second coefficient. -/
theorem tendsto_fifth_comparison (ha : 0 < a) (hα : 2 / 3 < α) (hα' : α < 1) (d : ℝ) :
    Tendsto (fun t ↦ (excess (b₀ * u t) * t - b₀ * u t * ((j₀ t).val - 2 * t) +
      a * ((j₀ t).val - secondSpeed a α d t * t) ^ α) / (t * u t ^ 5))
      atTop (𝓝 (b₀ * (secondWidth a α - d))) := by
  have hp : 0 < α := by linarith
  have hm := moderateTilt_frontTilt hp hα'
  have h := ((tendsto_fifth hm.small hm.pos tendsto_const_nhds (criticalTilt_pos ha hp)).sub_const
    (b₀ * d)).sub (tendsto_defect ha hα hα' d)
  rw [sub_zero, show b₀ ^ 5 / 60 - b₀ * d = b₀ * (secondWidth a α - d) by
    unfold secondWidth
    ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, shiftedPosition_pos ha hp hα' d] with t ht hx
  rw [fifth_identity a d hα'.le ht hx.le (shiftedPosition_eq a d hα'.le ht),
    ← time_mul_frontTilt_cube hα'.le ht]
  have hu := frontTilt_pos α ht
  field_simp

end SpinRotation
