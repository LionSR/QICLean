/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.CriticalProfile
public import QICLean.Analysis.Spin.ModerateTilt
public import QICLean.Analysis.Spin.QuinticGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scale at which fifth-order growth becomes visible

At the leading front the fifth power of the tilt contributes
`R^(3α-2)` to the exponent. For `α>2/3` this dominates every logarithmic
loss. Below and at the threshold it remains bounded.
-/

@[expose] public section

open Real Filter Topology

namespace SpinRotation

variable {s b α t a d : ℝ}

/-- Second width scale, equal to `R^(2α-1)`. -/
noncomputable def correction (α t : ℝ) : ℝ := t * frontTilt α t ^ 4

/-- Second width coefficient. -/
noncomputable def secondWidth (a α : ℝ) : ℝ := criticalTilt a α ^ 4 / 60

/-- Speed giving the first two corrections to the radius. -/
noncomputable def secondSpeed (a α d t : ℝ) : ℝ :=
  frontSpeed α (criticalWidth a α + d * frontTilt α t ^ 2) t

theorem secondWidth_pos (ha : 0 < a) (hα : 0 < α) : 0 < secondWidth a α :=
  div_pos (pow_pos (criticalTilt_pos ha hα) 4) (by norm_num)

theorem correction_pos (α : ℝ) (ht : 0 < t) : 0 < correction α t :=
  mul_pos ht (pow_pos (frontTilt_pos _ ht) _)

theorem correction_eq (hα : α ≤ 1) (ht : 0 < t) :
    correction α t = width α t * frontTilt α t ^ 2 := by
  rw [correction, ← time_mul_frontTilt_sq hα ht]
  ring

theorem secondSpeed_mul (a : ℝ) (hα : α ≤ 1) (d : ℝ) (ht : 0 < t) :
    secondSpeed a α d t * t = 2 * t + criticalWidth a α * width α t + d * correction α t := by
  rw [secondSpeed, frontSpeed_mul hα, correction_eq hα ht]
  ring

theorem correction_rpow (hα : α ≤ 1) (ht : 0 < t) :
    correction α t = width α t ^ (2 * α - 1) := by
  rw [correction_eq hα ht, frontTilt, ← rpow_mul_natCast (width_pos _ ht).le, mul_comm,
    ← rpow_add_one (width_pos _ ht).ne']
  push_cast
  rw [show (α - 1) * 2 + 1 = 2 * α - 1 by ring]

theorem time_mul_frontTilt_fifth (hα : α ≤ 1) (ht : 0 < t) :
    t * frontTilt α t ^ 5 = width α t ^ (3 * α - 2) := by
  rw [pow_succ, ← mul_assoc, ← correction, correction_rpow hα ht, frontTilt,
    ← rpow_add (width_pos _ ht), show 2 * α - 1 + (α - 1) = 3 * α - 2 by ring]

theorem time_mul_frontTilt_fifth_le (hα : α ≤ 2 / 3) (ht : 1 ≤ t) :
    t * frontTilt α t ^ 5 ≤ 1 := by
  have hα' : α ≤ 1 := by linarith
  rw [time_mul_frontTilt_fifth hα' (zero_lt_one.trans_le ht)]
  exact rpow_le_one_of_one_le_of_nonpos (width_ge_one hα' ht) (by linarith)

/-- The two corrections have strictly different orders. -/
theorem tendsto_correction_div (hα : α < 1) :
    Tendsto (fun t ↦ correction α t / width α t) atTop (𝓝 0) := by
  have h := (tendsto_frontTilt hα).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [correction_eq hα.le ht, mul_div_cancel_left₀ _ (width_pos _ ht).ne']

theorem tendsto_time_mul_fifth (hα : 2 / 3 < α) (hα' : α ≤ 1) :
    Tendsto (fun t ↦ t * frontTilt α t ^ 5) atTop atTop := by
  refine ((tendsto_rpow_atTop (show 0 < 3 * α - 2 by linarith)).comp (tendsto_width hα')).congr'
    ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (time_mul_frontTilt_fifth hα' ht).symm

theorem tendsto_log_div_fifth (hα : 2 / 3 < α) (hα' : α ≤ 1) :
    Tendsto (fun t ↦ log t / (t * frontTilt α t ^ 5)) atTop (𝓝 0) := by
  refine (isLittleO_log_rpow_atTop (mul_pos (widthPower_pos hα')
    (show 0 < 3 * α - 2 by linarith))).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [time_mul_frontTilt_fifth hα' ht, width, ← rpow_mul ht.le]

theorem tendsto_polynomial_div_fifth (hα : 2 / 3 < α) (hα' : α ≤ 1) {K : ℝ} (hK : 0 < K)
    (p : ℕ) :
    Tendsto (fun t ↦ log (K * t ^ p) / (t * frontTilt α t ^ 5)) atTop (𝓝 0) := by
  have hm := (tendsto_const_nhds (x := log K)).div_atTop (tendsto_time_mul_fifth hα hα')
  have h := hm.add ((tendsto_log_div_fifth hα hα').const_mul (p : ℝ))
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [log_mul hK.ne' (by positivity), log_pow, add_div, mul_div_assoc]

theorem tendsto_volume_div_fifth (hα : 2 / 3 < α) (hα' : α ≤ 1) :
    Tendsto (fun t ↦ volumeLog (testSize t) / (t * frontTilt α t ^ 5)) atTop (𝓝 0) := by
  have h := tendsto_polynomial_div_fifth hα hα' (show 0 < (64 : ℝ) by norm_num) 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have hv := log_nonneg (show (1 : ℝ) ≤ 4 * (testSize t + 1 : ℝ) by
      linarith [Nat.cast_nonneg (α := ℝ) (testSize t)])
    exact div_nonneg hv (mul_pos ht (pow_pos (frontTilt_pos _ ht) _)).le
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht' := zero_lt_one.trans_le ht
  rw [pow_one, volumeLog]
  exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by linarith [testSize_le ht]))
    (mul_pos ht' (pow_pos (frontTilt_pos _ ht') _)).le

end SpinRotation
