/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.LinearCone.SmallTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summable weights outside a linear cone

A slightly larger velocity and a slightly smaller rate provide
arbitrarily many additional inverse powers of the distance.
-/

@[expose] public section

open Real Real.LinearCone

namespace ManyBody

variable {a b α m v t l : ℝ}

private theorem profile_le_product (ha : 0 ≤ a) (hab : a < b) (hα : 0 < α)
    {r : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ v * t) (hl : 2 * v * t ≤ l) (hd : l ≤ r) :
    profile b α (v * t) r ≤
      profile a α (2 * v * t) l * exp (-((b - a) * (1 / 2 : ℝ) ^ α * r ^ α)) := by
  have h₁ : max (l - 2 * v * t) 0 ≤ max (r - v * t) 0 := by
    exact max_le_max (by linarith) le_rfl
  have h₂ : (1 / 2 : ℝ) * r ≤ max (r - v * t) 0 := by
    exact le_trans (by linarith) (le_max_left _ _)
  have h₃ := mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) h₁ hα.le) ha
  have h₄ := mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) h₂ hα.le)
    (sub_nonneg.mpr hab.le)
  rw [mul_rpow (by positivity) hr] at h₄
  rw [profile, profile, ← exp_add, exp_le_exp]
  linarith

/-- Beyond twice the smaller radius, the larger cone pays for a radial
weight of any fixed power. Infinite distance is included. -/
theorem exists_coneProfile_le_weight (ha : 0 < a) (hab : a < b) (hα : 0 < α)
    (hα' : α ≤ 1) (m : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ v t l : ℝ, 0 ≤ v * t → 2 * v * t ≤ l →
      ∀ d : ℕ∞, (∃ r : ℕ, d = r ∧ l ≤ (r : ℝ)) ∨ d = ⊤ →
        coneProfile b α (v * t) d ≤
          M * profile a α (2 * v * t) l * stretchedDecayFunction 0 1 m d := by
  let c := (b - a) * (1 / 2 : ℝ) ^ α
  have hc : 0 < c := mul_pos (sub_pos.mpr hab) (by positivity)
  obtain ⟨M, hM, h⟩ := exists_stretchedDecayFunction_le_mul_of_lt hc hα hα' m
  refine ⟨M, hM, fun v t l ht hl d hd ↦ ?_⟩
  rcases hd with ⟨r, rfl, hr⟩ | rfl
  · rw [coneProfile_natCast]
    refine (profile_le_product ha.le hab hα (Nat.cast_nonneg _) ht hl hr).trans ?_
    have hh : exp (-(c * (r : ℝ) ^ α)) ≤ M * stretchedDecayFunction 0 1 m r := by
      simpa only [stretchedDecayFunction_natCast, zero_mul, neg_zero, exp_zero, rpow_zero,
        div_one] using h r
    rw [mul_comm M, mul_assoc _ M]
    exact mul_le_mul_of_nonneg_left hh (profile_pos _ _ _ _).le
  simp

end ManyBody
