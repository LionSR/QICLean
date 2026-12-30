/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.LinearCone.Geometry
public import QICLean.Analysis.Spin.SinhBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passing from exponential to stretched-exponential profiles

Any velocity strictly above two allows a fixed positive exponential
rate and consequently every stretched rate with smaller exponent.
-/

@[expose] public section

open Real Real.LinearCone Filter Topology

namespace SpinRotation

variable {a α s v : ℝ}

/-- Uniform additive constant for a sublinear power. -/
theorem exists_power_le_linear (ha : 0 < a) (hα : 0 < α) (hα' : α < 1) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → a * x ^ α ≤ s * x + C := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hα')).const_mul a
  rw [mul_zero] at h
  obtain ⟨r, hr⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hs))
  let R := max 1 r
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨a * R ^ α, by positivity, fun x hx ↦ ?_⟩
  rcases le_total x R with he | he
  · exact (mul_le_mul_of_nonneg_left (rpow_le_rpow hx he hα.le) ha.le).trans
      (le_add_of_nonneg_left (mul_nonneg hs.le hx))
  have hx' := hR.trans_le he
  have hm : a * x ^ (-(1 - α)) < s := hr x ((le_max_right _ _).trans he)
  rw [neg_sub, rpow_sub hx', rpow_one, ← mul_div_assoc, div_lt_iff₀ hx'] at hm
  exact hm.le.trans (le_add_of_nonneg_right (by positivity))

/-- Exponential propagation at a small positive rate implies every
strictly stretched profile at all larger speeds. -/
theorem exists_exponential_profile (ha : 0 < a) (hα : 0 < α) (hα' : α < 1) (hv : 2 < v) :
    ∃ s C : ℝ, 0 < s ∧ 0 < C ∧ ∀ L : ℝ, 0 ≤ L → ∀ l : ℝ,
      profile s 1 (speed s * L) l ≤ C * profile a α (v * L) l := by
  obtain ⟨s, hs, hv'⟩ := exists_speed_lt hv
  obtain ⟨C, _, hc⟩ := exists_power_le_linear ha hα hα' hs
  refine ⟨s, exp C, hs, exp_pos _, fun L hL l ↦ ?_⟩
  refine (profile_mono hs.le le_rfl zero_le_one
    (mul_le_mul_of_nonneg_right hv'.le hL) l).trans ?_
  rw [profile, profile, Real.rpow_one, ← exp_add, exp_le_exp]
  linarith only [hc (max (l - v * L) 0) (le_max_right _ _)]

end SpinRotation
