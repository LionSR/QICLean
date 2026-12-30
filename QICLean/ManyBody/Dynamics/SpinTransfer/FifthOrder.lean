/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.Homogeneous
public import QICLean.Analysis.Spin.QuinticFront
import QICLean.Analysis.Spin.FrontWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second coefficient of the observable signal

Compare the actual single-site signal on linear-size homogeneous
chains to the target at the shifted distance. Above the transition
in the decay exponent, the scaled logarithm has a nonzero limit
unless the second width coefficient has precisely its critical value.
-/

@[expose] public section

open SpinRotation SimpleGraph Filter Topology Real

namespace ManyBody.SpinTransfer

variable {a α d t K : ℝ}

local notation "u" => frontTilt α
local notation "b₀" => criticalTilt a α
local notation "c₀" => criticalWidth a α
local notation "j₀" => frontSite (frontTilt α) (criticalTilt a α)
local notation "S₀" => (fun v : ℝ ↦ signal (uniformWeights (testSize v))
  (frontSite (frontTilt α) (criticalTilt a α) v) v)

private theorem signal_pos (ha : 0 < a) (hα : 0 < α) (hα' : α < 1) :
    ∀ᶠ t in atTop, 0 < S₀ t := by
  filter_upwards [(moderateTilt_frontTilt hα hα').amplitude_pos (criticalTilt_pos ha hα)]
    with t ht
  exact ht.trans_le (edgeAmplitude_le_signal _ _)

private theorem log_le (ha : 0 < a) (hα : 0 < α) (ht : 0 < t) (hs : 0 < S₀ t) :
    log (S₀ t) ≤ excess (b₀ * u t) * t - b₀ * u t * ((j₀ t).val - 2 * t) := by
  have h := (hasBudget_uniform (testSize t)).signal_le
    (mul_pos (criticalTilt_pos ha hα) (frontTilt_pos α ht)).le (j₀ t) t
  rw [one_mul, abs_of_pos ht] at h
  have he := log_le_log hs h
  rw [log_exp] at he
  unfold excess
  linarith

/-- Limit for half the physical commutator norm and, equivalently, for
the optimal approximation error. The denominator tends to infinity. -/
theorem tendsto_signal_correction (ha : 0 < a) (hα : 2 / 3 < α) (hα' : α < 1) (d : ℝ) :
    Tendsto (fun t ↦ (log (S₀ t) + a * ((j₀ t).val - secondSpeed a α d t * t) ^ α) /
      (t * u t ^ 5)) atTop (𝓝 (b₀ * (secondWidth a α - d))) := by
  have hp : 0 < α := by linarith
  have hm := moderateTilt_frontTilt hp hα'
  have hb := criticalTilt_pos ha hp
  have hu := tendsto_fifth_comparison ha hα hα' d
  have hl := hu.sub (tendsto_volume_div_fifth hα hα'.le)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hm.eventually b₀] with t ht
    obtain ⟨ht, hs, hn⟩ := ht
    have h := (peak_lower (mul_pos hb hs).le ht hn).trans (edgeAmplitude_le_signal _ _)
    have he := log_le_log (exp_pos _) h
    rw [log_exp] at he
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (mul_nonneg (zero_le_one.trans ht) (pow_pos hs _).le)
    rw [add_sub_right_comm]
    exact add_le_add_left he _
  filter_upwards [eventually_gt_atTop 0, signal_pos ha hp hα'] with t ht hs
  exact div_le_div_of_nonneg_right (add_le_add_left (log_le ha hp ht hs) _)
    (mul_pos ht (pow_pos (frontTilt_pos α ht) _)).le

/-- A smaller second coefficient fails at every sufficiently late
time, even with polynomial slack in the prefactor. -/
theorem signal_beyond_second (ha : 0 < a) (hα : 2 / 3 < α) (hα' : α < 1)
    (hd : d < secondWidth a α) (hK : 0 < K) (p : ℕ) :
    ∀ᶠ t in atTop, 0 < (j₀ t).val ∧ secondSpeed a α d t * t < (j₀ t).val ∧
      K * t ^ p * LinearCone.profile a α (secondSpeed a α d t * t) (j₀ t).val < S₀ t := by
  have hp : 0 < α := by linarith
  have hb := criticalTilt_pos ha hp
  have h := (tendsto_polynomial_div_fifth hα hα'.le hK p).eventually_lt
    (tendsto_signal_correction ha hα hα' d) (mul_pos hb (sub_pos.mpr hd))
  filter_upwards [eventually_gt_atTop 0, h, signal_pos ha hp hα',
    shiftedPosition_pos ha hp hα' d, (frontSite_limit hp hα' hb).eventually
      (lt_mem_nhds (sq_pos_of_pos hb))] with t ht he hs hx hj
  have hw := width_pos α ht
  have hj' : 0 < ((j₀ t).val : ℝ) := by rw [lt_div_iff₀ hw] at hj; linarith
  have hr : secondSpeed a α d t * t < (j₀ t).val := by
    apply sub_pos.mp
    rw [shiftedPosition_eq a d hα'.le ht]
    exact mul_pos hx hw
  refine ⟨by exact_mod_cast hj', hr, ?_⟩
  rw [LinearCone.profile, max_eq_left (sub_nonneg.mpr hr.le)]
  apply (log_lt_log_iff (by positivity) hs).mp
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp]
  have h₁ := (div_lt_div_iff_of_pos_right (mul_pos ht (pow_pos (frontTilt_pos α ht) 5))).mp he
  linarith

end ManyBody.SpinTransfer
