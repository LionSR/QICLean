/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.FrontConstant
public import QICLean.Analysis.Spin.CubicGrowth
public import QICLean.Analysis.Real.LinearCone.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform comparison at the critical front

Above the threshold coefficient, a fixed multiple of the balanced
tilt pays for any polynomial prefactor. The result holds uniformly
at every distance, including inside the shifted cone.
-/

@[expose] public section

open Real Filter Topology Real.LinearCone

namespace SpinRotation

variable {a α b C K t x : ℝ}

/-- Velocity expressing the shifted radius in the linear cone API. -/
noncomputable def frontSpeed (α C t : ℝ) : ℝ := 2 + C * (width α t / t)

theorem frontSpeed_mul (hα : α ≤ 1) (C t : ℝ) :
    frontSpeed α C t * t = 2 * t + C * width α t := by
  by_cases ht : t = 0
  · simp [frontSpeed, ht, width, zero_rpow (widthPower_pos hα).ne']
  rw [frontSpeed, add_mul, mul_assoc, div_mul_cancel₀ _ ht]

theorem tendsto_frontSpeed (hα : α < 1) (C : ℝ) :
    Tendsto (frontSpeed α C) atTop (𝓝 2) := by
  unfold frontSpeed
  simpa only [mul_zero, add_zero] using ((tendsto_width_div hα).const_mul C).const_add 2

theorem log_polynomial_div_width (hα : 0 < α) (hα' : α ≤ 1) (hK : 0 < K) (p : ℕ) :
    Tendsto (fun t ↦ log (K * t ^ p) / width α t ^ α) atTop (𝓝 0) := by
  have hl := (tendsto_rpow_atTop hα).comp (tendsto_width hα')
  have hm := (tendsto_const_nhds (x := log K)).div_atTop hl
  have hp := (tendsto_log_div_width hα hα').const_mul (p : ℝ)
  have h := hm.add hp
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [log_mul hK.ne' (by positivity), log_pow, add_div, mul_div_assoc]
  rfl

/-- Leading growth above the ballistic line under the balanced tilt. -/
theorem tendsto_tilted_excess (hα : α < 1) (hb : 0 ≤ b) :
    Tendsto (fun t ↦ excess (b * frontTilt α t) * t / width α t ^ α) atTop (𝓝 (b ^ 3 / 3)) := by
  refine (tendsto_excess (tendsto_frontTilt hα)
    ((eventually_gt_atTop _).mono (fun _ ht ↦ frontTilt_pos _ ht)) hb).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← time_mul_frontTilt_cube hα.le ht]
  have hu := frontTilt_pos α ht
  field_simp

private theorem tilted_growth_le (ha : 0 < a) (hα : 0 < α) (hα' : α < 1)
    (hC : criticalWidth a α < C) (hK : 0 < K) (p : ℕ) :
    let b := criticalTilt a α
    ∀ᶠ t in atTop, log (K * t ^ p) + excess (b * frontTilt α t) * t ≤
      (b ^ 3 / 3 + b * (C - criticalWidth a α)) * width α t ^ α := by
  have hb := criticalTilt_pos ha hα
  have h := (log_polynomial_div_width hα hα'.le hK p).add (tendsto_tilted_excess hα' hb.le)
  rw [zero_add] at h
  filter_upwards [eventually_gt_atTop 0,
    h.eventually (gt_mem_nhds (lt_add_of_pos_right _ (mul_pos hb (sub_pos.mpr hC))))]
    with t ht he
  rw [← add_div] at he
  exact (div_lt_iff₀ (rpow_pos_of_pos (width_pos α ht) _)).mp he |>.le

private theorem scaled_tangent (ha : 0 < a) (hα : 0 < α) (hα' : α ≤ 1)
    (ht : 0 < t) (hx : 0 ≤ x) :
    let b := criticalTilt a α
    a * x ^ α ≤ b * frontTilt α t * x + (b * criticalWidth a α - b ^ 3 / 3) * width α t ^ α := by
  have hw := width_pos α ht
  have h := mul_le_mul_of_nonneg_right
    (front_tangent ha hα hα' (div_nonneg hx hw.le)) (rpow_pos_of_pos hw α).le
  rw [div_rpow hx hw.le] at h
  dsimp only
  rw [frontTilt, rpow_sub hw, rpow_one]
  have hp := rpow_pos_of_pos hw α
  field_simp at h ⊢
  linarith

/-- Above the critical width coefficient every polynomial prefactor
is absorbed for all sufficiently large times. -/
theorem critical_profile (ha : 0 < a) (hα : 0 < α) (hα' : α < 1)
    (hC : criticalWidth a α < C) (hK : 0 < K) (p : ℕ) :
    ∀ᶠ t in atTop, ∀ r : ℝ,
      let s := criticalTilt a α * frontTilt α t
      min 1 (K * t ^ p * exp (2 * sinh s * t - s * r)) ≤
        profile a α (2 * t + C * width α t) r := by
  filter_upwards [eventually_gt_atTop 0, tilted_growth_le ha hα hα' hC hK p] with t ht he
  intro r
  dsimp only
  rcases le_total r (2 * t + C * width α t) with h | h
  · rw [profile_of_le _ hα h]
    exact min_le_left _ _
  refine (min_le_right _ _).trans ?_
  rw [profile, max_eq_left (sub_nonneg.mpr h), ← exp_log (show 0 < K * t ^ p by positivity),
    ← exp_add, exp_le_exp]
  have hh := scaled_tangent ha hα hα'.le ht (sub_nonneg.mpr h)
  dsimp only at hh
  have h₁ := congrArg (fun u ↦ criticalTilt a α * C * u) (frontTilt_mul_width α ht)
  unfold excess at he
  linarith only [hh, he, h₁]

end SpinRotation
