/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.Peak
public import QICLean.Analysis.Spin.FrontScale
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time scales for moderate deviations

The tilt goes to zero and the cubic exponent grows faster than
`log t`. This condition allows the finite-volume error and arbitrary
fixed polynomial prefactors. We use paths of linear length.
-/

@[expose] public section

open Real Filter Topology

namespace SpinRotation

variable {u : ℝ → ℝ} {b t α : ℝ}

/-- Conditions on a time-dependent tilt at the edge of the cone. -/
structure ModerateTilt (u : ℝ → ℝ) : Prop where
  pos : ∀ᶠ t in atTop, 0 < u t
  small : Tendsto u atTop (𝓝 0)
  growth : Tendsto (fun t ↦ log t / (t * u t ^ 3)) atTop (𝓝 0)

/-- Paths with fourteen edges per unit time suffice for the lower bound. -/
noncomputable def testSize (t : ℝ) : ℕ := ⌈14 * t⌉₊

theorem horizon_le_testSize (hb : b ≤ 1) (ht : 0 ≤ t) : horizon b * t ≤ testSize t := by
  refine (mul_le_mul_of_nonneg_right ((horizon_mono hb).trans ?_) ht).trans (Nat.le_ceil _)
  change horizon 1 ≤ 14
  rw [horizon, sinh_eq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  refine (add_le_add le_rfl (sub_le_self _ (exp_pos _).le)).trans ?_
  rw [exp_add]
  have he : exp 1 * exp 1 ≤ 3 * 3 := mul_self_le_mul_self (exp_pos 1).le (exp_le_three le_rfl)
  exact (add_le_add le_rfl he).trans (by norm_num)

theorem testSize_le (ht : 1 ≤ t) : (testSize t : ℝ) + 1 ≤ 16 * t := by
  unfold testSize
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 14 * t by linarith)]

theorem ModerateTilt.eventually (h : ModerateTilt u) (b : ℝ) :
    ∀ᶠ t in atTop, 1 ≤ t ∧ 0 < u t ∧ horizon (b * u t) * t ≤ testSize t := by
  have hs := h.small.const_mul b
  rw [mul_zero] at hs
  filter_upwards [eventually_ge_atTop 1, h.pos, hs.eventually (gt_mem_nhds zero_lt_one)]
    with t ht hp he
  exact ⟨ht, hp, horizon_le_testSize he.le (zero_le_one.trans ht)⟩

theorem ModerateTilt.volume (h : ModerateTilt u) :
    Tendsto (fun t ↦ volumeLog (testSize t) / (t * u t ^ 3)) atTop (𝓝 0) := by
  have hh := h.growth.const_mul 2
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, h.pos] with t ht hp
    have hv := log_nonneg (show (1 : ℝ) ≤ 4 * (testSize t + 1 : ℝ) by
      linarith [Nat.cast_nonneg (α := ℝ) (testSize t)])
    exact div_nonneg hv (by positivity)
  filter_upwards [eventually_ge_atTop 64, h.pos] with t ht hp
  have ht' : 0 < t := by linarith
  rw [← mul_div_assoc, show 2 * log t = log (t ^ 2) by rw [log_pow]; norm_num]
  unfold volumeLog
  exact div_le_div_of_nonneg_right (log_le_log (by positivity)
    (show 4 * (testSize t + 1 : ℝ) ≤ t ^ 2 by
      nlinarith [testSize_le (show 1 ≤ t by linarith)])) (by positivity)

/-- The balanced tilt satisfies the moderate-deviation hypotheses at
every strictly stretched exponent. -/
theorem moderateTilt_frontTilt (hα : 0 < α) (hα' : α < 1) : ModerateTilt (frontTilt α) where
  pos := (eventually_gt_atTop 0).mono fun _ ht ↦ frontTilt_pos _ ht
  small := tendsto_frontTilt hα'
  growth := by
    refine (tendsto_log_div_width hα hα'.le).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [time_mul_frontTilt_cube hα'.le ht]

end SpinRotation
