/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scale of the front at the limiting velocity

At time `t` write `R=t^(1/(3-2α))`. Then `s=R^(α-1)` satisfies
`t s²=R` and `t s³=R^α`. Thus the cubic growth correction has
the same order as the prescribed decay exponent at distance `R`.
-/

@[expose] public section

open Real Topology Filter

namespace SpinRotation

variable {α t R : ℝ}

/-- Exponent of the excess width required by a stretched-exponential tail. -/
noncomputable def widthPower (α : ℝ) : ℝ := 1 / (3 - 2 * α)

/-- Spatial correction to the ballistic radius. -/
noncomputable def width (α t : ℝ) : ℝ := t ^ widthPower α

/-- Tilt balancing cubic growth against the tail. -/
noncomputable def frontTilt (α t : ℝ) : ℝ := width α t ^ (α - 1)

theorem widthPower_pos (hα : α ≤ 1) : 0 < widthPower α :=
  one_div_pos.mpr (by linarith)

theorem widthPower_lt_one (hα : α < 1) : widthPower α < 1 := by
  rw [widthPower, div_lt_iff₀ (by linarith : 0 < 3 - 2 * α)]
  linarith

theorem one_third_lt_widthPower (hα : 0 < α) (hα' : α ≤ 1) : 1 / 3 < widthPower α := by
  rw [widthPower, div_lt_div_iff₀ (by norm_num) (by linarith : 0 < 3 - 2 * α)]
  linarith

theorem width_pos (α : ℝ) (ht : 0 < t) : 0 < width α t := rpow_pos_of_pos ht _

theorem width_ge_one (hα : α ≤ 1) (ht : 1 ≤ t) : 1 ≤ width α t :=
  one_le_rpow ht (widthPower_pos hα).le

theorem width_mono (hα : α ≤ 1) (ht : 0 ≤ t) (h : t ≤ R) : width α t ≤ width α R :=
  rpow_le_rpow ht h (widthPower_pos hα).le

theorem frontTilt_pos (α : ℝ) (ht : 0 < t) : 0 < frontTilt α t :=
  rpow_pos_of_pos (width_pos _ ht) _

theorem frontTilt_le_one (hα : α ≤ 1) (ht : 1 ≤ t) : frontTilt α t ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos (width_ge_one hα ht) (sub_nonpos.mpr hα)

theorem frontTilt_mul_width (α : ℝ) (ht : 0 < t) :
    frontTilt α t * width α t = width α t ^ α := by
  rw [frontTilt, rpow_sub (width_pos _ ht), rpow_one, div_mul_cancel₀ _ (width_pos _ ht).ne']

theorem time_mul_frontTilt_sq (hα : α ≤ 1) (ht : 0 < t) :
    t * frontTilt α t ^ 2 = width α t := by
  have he : width α t ^ (3 - 2 * α) = t := by
    rw [width, ← rpow_mul ht.le, widthPower, div_mul_cancel₀ _ (by linarith : 3 - 2 * α ≠ 0),
      rpow_one]
  calc
    _ = width α t ^ (3 - 2 * α) * frontTilt α t ^ 2 := by rw [he]
    _ = _ := by
      rw [frontTilt, ← Real.rpow_mul_natCast (width_pos _ ht).le,
        ← rpow_add (width_pos _ ht)]
      push_cast
      rw [show 3 - 2 * α + (α - 1) * 2 = 1 by ring, rpow_one]

theorem time_mul_frontTilt_cube (hα : α ≤ 1) (ht : 0 < t) :
    t * frontTilt α t ^ 3 = width α t ^ α := by
  rw [pow_succ, ← mul_assoc, time_mul_frontTilt_sq hα ht, mul_comm, frontTilt_mul_width α ht]

theorem tendsto_width (hα : α ≤ 1) : Tendsto (width α) atTop atTop :=
  tendsto_rpow_atTop (widthPower_pos hα)

theorem tendsto_width_div (hα : α < 1) : Tendsto (fun t ↦ width α t / t) atTop (𝓝 0) := by
  apply (tendsto_rpow_neg_atTop (sub_pos.mpr (widthPower_lt_one hα))).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [neg_sub, rpow_sub hu, rpow_one, width]

/-- Fixed polynomial losses are negligible compared with the tail
exponent at this scale, even after reducing the tilt by a constant. -/
theorem tendsto_log_div_width (hα : 0 < α) (hα' : α ≤ 1) :
    Tendsto (fun t ↦ log t / width α t ^ α) atTop (𝓝 0) := by
  refine (isLittleO_log_rpow_atTop (mul_pos (widthPower_pos hα') hα)).tendsto_div_nhds_zero.congr'
    ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [width, ← rpow_mul ht]

theorem tendsto_frontTilt (hα : α < 1) : Tendsto (frontTilt α) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp (tendsto_width hα.le)
  rw [neg_sub] at h
  exact h

end SpinRotation
