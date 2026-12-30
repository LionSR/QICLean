/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CappedCycles

/-!
# Rational tests for the maximizing cycle

A trial pair with the required total gives a closed interval for
the odd candidate. Comparing that interval with the two explicit
even candidates can certify the global optimizer at any order.
-/

@[expose] public section

namespace Real

variable {n m k : ℕ} {u v a b : ℝ}

/-- Reciprocal of twice a trial matching value. -/
noncomputable def trialLoss (m : ℕ) (x : ℝ) : ℝ := 1 / (2 * (2 * m + 1 + x))

theorem trialLoss_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    trialLoss m y ≤ trialLoss m x := by
  unfold trialLoss
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

/-- Certify the middle candidate to arbitrary precision by trial
heights. All quantities in the bounds are rational for rational
input. -/
theorem cycleLoss_trial (hm : 0 < m) (hk : 0 < k) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ht : (m + 1 : ℝ) * u + m * v = 2 * m + 2) :
    let L := (m + 1 : ℝ) * (u ^ k - 1)
    let R := (m : ℝ) * (v ^ k - 1)
    trialLoss m (max L R) ≤ cycleLoss (2 * m + 1) k ∧
    cycleLoss (2 * m + 1) k ≤ trialLoss m (min L R) := by
  obtain ⟨q⟩ := exists_oddSlopes hm hk
  rw [cycleLoss_odd hm hk q]
  obtain ⟨hl, hr⟩ := q.calibrate (zero_le_one.trans hu) (zero_le_one.trans hv) ht
  exact ⟨trialLoss_anti q.bonus_nonneg hr, trialLoss_anti (le_min
    (mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ hu)))
    (mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ hv)))) hl⟩

/-- Test the two endpoint candidates against a rational upper
certificate for the middle one. -/
theorem threeCycleValue_eq_of_trial (hm : 0 < m) (hk : 0 < k) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ht : (m + 1 : ℝ) * u + m * v = 2 * m + 2)
    (he : max (cycleExcess (2 * m) k) (cycleExcess (2 * (m + 1)) k) = a)
    (ha : trialLoss m (min ((m + 1 : ℝ) * (u ^ k - 1)) (m * (v ^ k - 1))) ≤ a) :
    threeCycleValue m k = a := by
  rw [threeCycleValue, he, max_eq_left ((cycleLoss_trial hm hk hu hv ht).2.trans ha)]

/-- If a lower certificate beats both endpoints, the middle ring
attains the maximum, with a certified interval for its excess. -/
theorem threeCycleValue_middle (hm : 0 < m) (hk : 0 < k) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ht : (m + 1 : ℝ) * u + m * v = 2 * m + 2)
    (he : max (cycleExcess (2 * m) k) (cycleExcess (2 * (m + 1)) k) < a)
    (ha : a ≤ trialLoss m (max ((m + 1 : ℝ) * (u ^ k - 1)) (m * (v ^ k - 1))))
    (hb : trialLoss m (min ((m + 1 : ℝ) * (u ^ k - 1)) (m * (v ^ k - 1))) ≤ b) :
    threeCycleValue m k = cycleLoss (2 * m + 1) k ∧
      a ≤ threeCycleValue m k ∧ threeCycleValue m k ≤ b := by
  obtain ⟨hl, hr⟩ := cycleLoss_trial hm hk hu hv ht
  have h := ha.trans hl
  rw [threeCycleValue, max_eq_right (he.le.trans h)]
  exact ⟨rfl, h, hr.trans hb⟩

end Real
