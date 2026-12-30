/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.LinearCone.Schedule
import QICLean.Analysis.Real.PowerIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Starting and ending the scale induction
-/

@[expose] public section

open Filter Topology

namespace Real.LinearCone

/-- Any short-time prefactor is absorbed outside the first cone by a
strict decrease of the rate. -/
theorem eventually_initial {a c α : ℝ} (ha : 0 < a) (hc : a < c) (hα : 0 < α) (K : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∀ r : ℝ, radius s ≤ r →
      K * exp (-(c * r ^ α)) ≤ weight a α s r := by
  obtain ⟨b, hab, hbc⟩ := exists_between hc
  have hb := ha.trans hab
  have h := (tendsto_stretchedPower_zero (sub_pos.mpr hbc) hα 0).const_mul K
  simp only [stretchedPower, rpow_zero, one_mul, mul_zero] at h
  obtain ⟨R, hR⟩ := eventually_atTop.mp (h.eventually_le_const zero_lt_one)
  filter_upwards [(tendsto_rate a hα).eventually_le_const hab,
    eventually_ge_atTop R, eventually_ge_atTop 1] with s hsb hs hs₁ r hr
  have hr₀ := hs.trans ((le_radius hs₁).trans hr)
  calc
    _ = K * exp (-((c - b) * r ^ α)) * exp (-(b * r ^ α)) := by
      rw [mul_assoc, ← exp_add]
      ring_nf
    _ ≤ exp (-(b * r ^ α)) :=
      mul_le_of_le_one_left (exp_pos _).le (hR _ hr₀)
    _ ≤ _ := by
      have h₀ := (show 0 ≤ s by linarith).trans (le_radius hs₁)
      exact exp_le_exp.mpr (neg_le_neg (mul_le_mul hsb
        (rpow_le_rpow (by positivity) (max_le (sub_le_self _ h₀) (h₀.trans hr)) hα.le)
        (by positivity) hb.le))

/-- The least dyadic time covering a long drive is at most twice its length. -/
theorem exists_dyadic_cover {t : ℝ} (ht : 1 ≤ t) :
    ∃ n : ℕ, t ≤ 2 ^ n ∧ (2 : ℝ) ^ n ≤ 2 * t := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ht one_lt_two
  exact ⟨n + 1, hn'.le, by rw [pow_succ', mul_le_mul_iff_right₀ zero_lt_two]; exact hn⟩

end Real.LinearCone
