/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.LinearCone.Schedule
import QICLean.Analysis.Real.PowerIncrement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorbing the two spatial sums

Outside four times the scale, the unused rate gives decay of order
`exp(-const r^(3α/4))`. Inside, the cost of a summable radial majorant
is polynomial in the scale. The margin from doubling pays this twice.
-/

@[expose] public section

open Filter Topology

namespace Real.LinearCone

variable {a α s r m : ℝ}

private theorem far_profile (hα : 0 < α) (hs : 0 < s) (hr : 4 * s ≤ r) :
    profile (drop α / s ^ (α / 4)) α (radius s) r ≤
      exp (-(drop α * (1 / 2 : ℝ) ^ α * r ^ (α - α / 4))) := by
  have hr₀ : 0 < r := by linarith
  have h₁ : (1 / 2 : ℝ) * r ≤ max (r - radius s) 0 :=
    le_trans (by linarith [radius_le s]) (le_max_left _ _)
  have h₂ := rpow_le_rpow (by positivity) h₁ hα.le
  rw [mul_rpow (by positivity) hr₀.le] at h₂
  rw [profile, exp_le_exp, neg_le_neg_iff, rpow_sub hr₀]
  have h₃ := rpow_le_rpow hs.le (show s ≤ r by linarith) (by positivity : 0 ≤ α / 4)
  have h₄ := drop_pos hα
  calc
    _ = drop α / r ^ (α / 4) * ((1 / 2 : ℝ) ^ α * r ^ α) := by ring
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_left h₄.le (by positivity) h₃)
      h₂ (by positivity) (by positivity)

/-- A uniform summable radial majorant at all sufficiently large scales. -/
theorem eventually_profile_le_power (hα : 0 < α) (hm : 0 ≤ m) :
    ∀ᶠ s : ℝ in atTop, ∀ r : ℝ, 0 ≤ r →
      profile (drop α / s ^ (α / 4)) α (radius s) r ≤
        (5 * s) ^ m * (1 / (r + 1) ^ m) := by
  have hd := drop_pos hα
  have h := tendsto_stretchedPower_zero
    (by positivity : 0 < drop α * (1 / 2 : ℝ) ^ α) (by linarith : 0 < α - α / 4) m
  obtain ⟨R, hR⟩ := eventually_atTop.mp (h.eventually_le_const zero_lt_one)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop R] with s hs hs' r hr
  have hs₀ : 0 < s := by linarith
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  rcases le_total r (4 * s) with h₁ | h₁
  · exact le_trans (mul_le_of_le_one_left (by positivity)
      (profile_le_one (by positivity) _ _ _))
      (rpow_le_rpow (by positivity) (by linarith) hm)
  have h₂ : (r + 1) ^ m ≤ (2 * r) ^ m :=
    rpow_le_rpow (by positivity) (by linarith) hm
  refine le_trans (mul_le_mul (far_profile hα hs₀ h₁) h₂ (by positivity) (by positivity)) ?_
  rw [mul_rpow zero_le_two hr, mul_comm, mul_assoc]
  exact le_trans (mul_le_of_le_one_right (by positivity) (hR r (by linarith)))
    (rpow_le_rpow zero_le_two (by linarith) hm)

/-- The margin absorbs any fixed polynomial and multiplicative constant. -/
theorem eventually_gain_le (hα : 0 < α) (m : ℝ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ s : ℝ in atTop, exp (-(gain α * s ^ (α / 4))) *
      ((5 * s) ^ m * (5 * s) ^ m) ≤ C := by
  have h := (tendsto_stretchedPower_zero (gain_pos hα)
    (by positivity : 0 < α / 4) (m + m)).const_mul ((5 : ℝ) ^ (m + m))
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const hC, eventually_gt_atTop 0] with s hs hs₀
  rw [← rpow_add (by positivity), mul_rpow (by positivity) hs₀.le, mul_comm, mul_assoc]
  exact hs

/-- Uniform two-leg estimate with any prescribed summable power and constant.
The only geometric premise on the two distances is that their sum reaches
the target separation outside the new cone. -/
theorem eventually_weight_mul_le (ha : 0 ≤ a) (hα : 0 < α) (hα' : α ≤ 1)
    (hm : 0 ≤ m) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ s : ℝ in atTop, ∀ r r₁ r₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ →
      r ≤ r₁ + r₂ → radius (2 * s) ≤ r →
      weight a α s r₁ * weight a α s r₂ ≤
        weight a α (2 * s) r * C * (1 / (r₁ + 1) ^ m) * (1 / (r₂ + 1) ^ m) := by
  filter_upwards [eventually_profile_le_power hα hm, eventually_gain_le hα m hC,
    eventually_gt_atTop 0] with s hp hg hs r r₁ r₂ h₁ h₂ hr hout
  have hw : 0 < weight a α (2 * s) r := exp_pos _
  refine (weight_mul_le ha hα hα' hs hr hout).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (hp _ h₁) (hp _ h₂) (profile_pos _ _ _ _).le (by positivity))
    (by positivity)) ?_
  calc
    _ = weight a α (2 * s) r * (exp (-(gain α * s ^ (α / 4))) *
        ((5 * s) ^ m * (5 * s) ^ m)) * (1 / (r₁ + 1) ^ m) * (1 / (r₂ + 1) ^ m) := by ring
    _ ≤ _ := by gcongr

end Real.LinearCone
