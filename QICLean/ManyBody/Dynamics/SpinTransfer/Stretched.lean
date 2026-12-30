/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.Exponential
public import QICLean.Analysis.Spin.CriticalProfile
import QICLean.Analysis.Spin.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Capped commutator bound at speed two

The prefactor in the open-boundary estimate grows only as the
reciprocal of the tilt. The leading exponent absorbs this cost.
For bounded integrated strength a fixed unit tilt suffices.
-/

@[expose] public section

open SpinRotation Real Real.LinearCone Filter Topology

namespace ManyBody.SpinTransfer

variable {a α s L T C b : ℝ}

private theorem amplification_le (hs : 0 < s) (hs' : s ≤ 1) (L l : ℝ) :
    amplification s L l ≤ 4 / s * exp (2 * sinh s * L - s * l) := by
  have h₁ : (1 + exp s) / sinh s ≤ 4 / s := by
    have h := self_le_sinh_iff.mpr hs.le
    rw [div_le_div_iff₀ (hs.trans_le h) hs]
    nlinarith [exp_le_three hs']
  unfold amplification
  calc
    _ ≤ (1 + exp s) * exp (-(s * l)) * exp (2 * sinh s * L) / sinh s := by
      gcongr
      exact sub_le_self _ zero_le_one
    _ = (1 + exp s) / sinh s * exp (2 * sinh s * L - s * l) := by
      rw [sub_eq_add_neg, exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (exp_pos _).le

private theorem amplification_tilt (hα : α ≤ 1) (hL : 1 ≤ L) (hb : 0 < b)
    (hs : b * frontTilt α L ≤ 1) (l : ℝ) :
    let s := b * frontTilt α L
    amplification s L l ≤ 4 / b * L * exp (2 * sinh s * L - s * l) := by
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hu := frontTilt_pos α hL'
  refine (amplification_le (mul_pos hb hu) hs L l).trans
    (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  have h : 1 ≤ L * frontTilt α L := by
    refine (width_ge_one hα hL).trans ?_
    rw [← time_mul_frontTilt_sq hα hL']
    exact mul_le_mul_of_nonneg_left (by
      nlinarith [frontTilt_le_one hα hL]) hL'.le
  field_simp
  linarith

private theorem short_profile (ha : 0 < a) (hα : 0 < α) (hα' : α < 1)
    (T : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 0 ≤ L → L ≤ T → ∀ r : ℝ, 0 ≤ r →
      ∀ l : ℝ, 0 ≤ l → min 1 (amplification 1 L l) ≤ K * min 1 L * profile a α r l := by
  obtain ⟨K, _, hk⟩ := exists_power_le_linear ha hα hα' zero_lt_one
  have hp := zero_lt_one.trans_le (one_le_coneConstant zero_lt_one)
  refine ⟨coneConstant 1 * exp (K + speed 1 * T), by positivity,
    fun L hL hT r hr l hl ↦ ?_⟩
  refine (min_amplification_le zero_lt_one hL hl).trans ?_
  rw [mul_right_comm (coneConstant 1) _ (min 1 L), mul_assoc _ (exp _) _]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [profile, profile, rpow_one, ← exp_add, exp_le_exp]
  have hx : max (l - r) 0 ≤ l := max_le (sub_le_self _ hr) hl
  have ht := mul_le_mul_of_nonneg_left hT (zero_le_two.trans (two_le_speed zero_lt_one))
  linarith only [hk _ (show 0 ≤ max (l - r) 0 from le_max_right _ _), hx, ht,
    le_max_left (l - speed 1 * L) 0]

/-- A large-time comparison with a single linear loss in time
suffices for a uniform estimate with the correct short-time factor. -/
theorem exists_amplification_of_eventual (ha : 0 < a) (hα : 0 < α) (hα' : α < 1)
    (hb : 0 < b) {R : ℝ → ℝ} (hR : ∀ L : ℝ, 0 ≤ L → 0 ≤ R L)
    (h : ∀ᶠ L in atTop, ∀ l : ℝ,
        let s := b * frontTilt α L
        min 1 (4 / b * L * exp (2 * sinh s * L - s * l)) ≤ profile a α (R L) l) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 0 ≤ L → ∀ l : ℝ, 0 ≤ l → ∃ s : ℝ, 0 < s ∧
      min 1 (amplification s L l) ≤ K * min 1 L * profile a α (R L) l := by
  have hu := (tendsto_frontTilt hα').const_mul b
  rw [mul_zero] at hu
  obtain ⟨T, ht⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    ((hu.eventually (gt_mem_nhds zero_lt_one)).and h))
  obtain ⟨K, hK, hk⟩ := short_profile ha hα hα' T
  refine ⟨max 1 K, by positivity, fun L hL l hl ↦ ?_⟩
  have hp := profile_pos a α (R L) l
  rcases le_total L T with h | h
  · refine ⟨1, zero_lt_one, (hk L hL h (R L) ?_ l hl).trans ?_⟩
    · exact hR L hL
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) hp.le
  obtain ⟨ht', hs, he⟩ := ht L h
  refine ⟨b * frontTilt α L, mul_pos hb (frontTilt_pos _ (zero_lt_one.trans_le ht')), ?_⟩
  specialize he l
  dsimp only at he
  rw [min_eq_left ht', mul_one]
  exact (min_le_min_left _ (amplification_tilt hα'.le ht' hb hs.le l)).trans
    (he.trans (le_mul_of_one_le_left hp.le (le_max_left _ _)))

/-- At any radius coefficient above the threshold, the shifted
stretched tail holds with a uniform constant and the short-time gain. -/
theorem exists_stretched_amplification (ha : 0 < a) (hα : 0 < α) (hα' : α < 1)
    (hC : criticalWidth a α < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 0 ≤ L → ∀ l : ℝ, 0 ≤ l → ∃ s : ℝ, 0 < s ∧
      min 1 (amplification s L l) ≤ K * min 1 L * profile a α (2 * L + C * width α L) l := by
  let b := criticalTilt a α
  have hb : 0 < b := criticalTilt_pos ha hα
  have hc := (criticalWidth_pos ha hα hα'.le).trans hC
  refine exists_amplification_of_eventual ha hα hα' hb (R := fun L ↦ 2 * L + C * width α L)
    (fun L hL ↦ by unfold width; positivity) ?_
  simpa only [pow_one] using
    critical_profile ha hα hα' hC (show 0 < 4 / b by positivity) 1

end ManyBody.SpinTransfer
