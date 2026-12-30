/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.LinearCone.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A decay rate compatible with doubling

Decrease the rate from `a + s^(-α/4)` to `a + (2s)^(-α/4)`.
Half the difference is used for the radial margin. The rest supplies
summable weights separately for the two factors.
-/

@[expose] public section

open Filter Topology

namespace Real.LinearCone

variable {r r₁ r₂ a α s : ℝ}

/-- Rate at scale `s` with prescribed limiting rate `a`. -/
noncomputable def rate (a α s : ℝ) : ℝ := a + (s ^ (α / 4))⁻¹

/-- Decay profile used at the intermediate scales of the induction. -/
noncomputable def weight (a α s r : ℝ) : ℝ := profile (rate a α s) α (radius s) r

/-- Half the normalized drop in rate when the scale doubles. -/
noncomputable def drop (α : ℝ) : ℝ := (1 - ((2 : ℝ) ^ (α / 4))⁻¹) / 2

theorem drop_pos (hα : 0 < α) : 0 < drop α := by
  have h := one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by positivity : 0 < α / 4)
  exact half_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ h))

theorem le_rate (a α : ℝ) (hs : 0 ≤ s) : a ≤ rate a α s :=
  le_add_of_nonneg_right (by positivity)

theorem tendsto_rate (a : ℝ) (hα : 0 < α) :
    Tendsto (rate a α) atTop (𝓝 a) := by
  unfold rate
  simpa only [add_zero, Pi.inv_apply] using
    ((tendsto_rpow_atTop (by positivity : 0 < α / 4)).inv_tendsto_atTop.const_add a)

theorem rate_eq (a α : ℝ) (hs : 0 ≤ s) :
    rate a α s = rate a α (2 * s) + 2 * (drop α / s ^ (α / 4)) := by
  rw [rate, rate, drop, mul_rpow zero_le_two hs]
  ring

/-- Additional exponential decay paid for by the width of the new cone. -/
noncomputable def gain (α : ℝ) : ℝ := drop α * (2 - √(2 : ℝ)) ^ α

theorem gain_pos (hα : 0 < α) : 0 < gain α :=
  mul_pos (drop_pos hα) (rpow_pos_of_pos margin_pos _)

private theorem rate_mul_excess (ha : 0 ≤ a) (hα : 0 < α) (hα' : α ≤ 1)
    (hs : 0 < s) (hr : r ≤ r₁ + r₂) (hout : radius (2 * s) ≤ r) :
    rate a α (2 * s) * (max (r - radius (2 * s)) 0) ^ α +
      gain α * s ^ (α / 4) + drop α / s ^ (α / 4) * excess α s r₁ r₂ ≤
      rate a α s * excess α s r₁ r₂ := by
  have h₁ := mul_le_mul_of_nonneg_left (excess_ge_target hα hα' hr (s := s))
    (ha.trans (le_rate a α (by positivity : 0 ≤ 2 * s)))
  have h₂ := mul_le_mul_of_nonneg_left (excess_ge_margin hs.le hα hα' (hout.trans hr))
    (div_nonneg (drop_pos hα).le (by positivity : 0 ≤ s ^ (α / 4)))
  rw [show drop α / s ^ (α / 4) * ((2 - √(2 : ℝ)) ^ α * (s ^ (α / 4) * s ^ (α / 4))) =
    gain α * s ^ (α / 4) by unfold gain; field_simp] at h₂
  rw [rate_eq a α hs.le]
  linarith

/-- Pointwise doubling estimate. The two residual profiles have the same
radius as the inputs and are available to absorb spatial summation. -/
theorem weight_mul_le (ha : 0 ≤ a) (hα : 0 < α) (hα' : α ≤ 1)
    (hs : 0 < s) (hr : r ≤ r₁ + r₂) (hout : radius (2 * s) ≤ r) :
    weight a α s r₁ * weight a α s r₂ ≤
      weight a α (2 * s) r * exp (-(gain α * s ^ (α / 4))) *
        (profile (drop α / s ^ (α / 4)) α (radius s) r₁ *
          profile (drop α / s ^ (α / 4)) α (radius s) r₂) := by
  simp only [weight, profile, ← exp_add, exp_le_exp]
  have h := rate_mul_excess ha hα hα' hs hr hout
  unfold excess at h
  linarith

end Real.LinearCone
