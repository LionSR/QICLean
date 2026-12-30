/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ResponseThreshold

/-!
# Necessary and sufficient site budgets at second order

Compare the given budget to rounded test budgets on both sides
of a proposed coefficient. Monotonicity recovers the normalized
squared shortfall from the response limit, including divergence.
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace ManyBody.Wire

variable {S : ℕ → ℕ} {d : ℝ} {M N k : ℕ}

private theorem shortfall_of_correction
    (h : responseCorrection M k < responseCorrection N k) :
    shortfallCost N k ≤ shortfallCost M k :=
  shortfallCost_anti k (le_of_not_ge fun h' ↦ h.not_ge (responseCorrection_mono k h'))

private theorem correction_of_shortfall (h : shortfallCost M k < shortfallCost N k) :
    responseCorrection N k ≤ responseCorrection M k :=
  responseCorrection_mono k (le_of_not_ge fun h' ↦ h.not_ge (shortfallCost_anti k h'))

/-- **Exact second-order criterion**, valid without any regularity
or monotonicity hypothesis on the input sequence of budgets. -/
theorem tendsto_responseCorrection_iff (hd : 0 ≤ d) :
    Tendsto (fun k ↦ responseCorrection (S k) k) atTop (𝓝 (cycleSecond d)) ↔
    Tendsto (fun k ↦ shortfallCost (S k) k) atTop (𝓝 d) := by
  refine ⟨fun h ↦ tendsto_order.mpr ⟨?_, ?_⟩, tendsto_finiteWorst_boundary⟩
  · intro b hb
    by_cases hs : b < 0
    · exact Eventually.of_forall fun k ↦ hs.trans_le (shortfallCost_nonneg _ _)
    obtain ⟨e, hl, hu⟩ := exists_between hb
    have he : 0 ≤ e := (le_of_not_gt hs).trans hl.le
    filter_upwards [h.eventually_lt (tendsto_boundaryCap_correction he) (cycleSecond_anti hu),
      (tendsto_boundaryCap he).eventually_const_lt hl] with k hk h₀
    exact h₀.trans_le (shortfall_of_correction hk)
  intro b hb
  obtain ⟨e, hl, hu⟩ := exists_between hb
  have he := hd.trans hl.le
  filter_upwards [(tendsto_boundaryCap_correction he).eventually_lt h (cycleSecond_anti hl),
    (tendsto_boundaryCap he).eventually_lt_const hu] with k hk h₀
  exact (shortfall_of_correction hk).trans_lt h₀

/-- The universal second term is achieved precisely when the shortfall
is little-oh of the square root of the order. -/
theorem tendsto_optimal_correction_iff :
    Tendsto (fun k ↦ responseCorrection (S k) k) atTop (𝓝 (cycleRate * cycleConstant / 2)) ↔
    Tendsto (fun k : ℕ ↦ siteShortfall (S k) k / √(k : ℝ)) atTop (𝓝 0) := by
  rw [← show cycleSecond 0 = cycleRate * cycleConstant / 2 by simp [cycleSecond],
    tendsto_responseCorrection_iff le_rfl]
  constructor
  · intro h
    have hh := h.sqrt
    rw [sqrt_zero] at hh
    refine hh.congr fun k ↦ ?_
    rw [shortfallCost, sqrt_div (sq_nonneg _),
      sqrt_sq (show 0 ≤ siteShortfall (S k) k from le_max_left _ _)]
  intro h
  have hh := h.pow 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
  refine hh.congr fun k ↦ ?_
  rw [div_pow, sq_sqrt (Nat.cast_nonneg _)]
  rfl

private theorem exists_cycleSecond_lt (x : ℝ) : ∃ d, 0 ≤ d ∧ cycleSecond d < x := by
  let r := cycleRate * cycleConstant / 2
  have hr : 0 < r := half_pos (mul_pos cycleRate_pos cycleConstant_pos)
  refine ⟨max 0 (2 - x / r), le_max_left _ _, ?_⟩
  have h := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (2 - x / r)) hr.le
  rw [mul_sub, mul_div_cancel₀ _ hr.ne'] at h
  change r * (1 - max 0 (2 - x / r)) < x
  linarith

/-- Below the critical window the correction diverges to negative
infinity precisely as the squared shortfall diverges. -/
theorem tendsto_responseCorrection_atBot_iff :
    Tendsto (fun k ↦ responseCorrection (S k) k) atTop atBot ↔
    Tendsto (fun k ↦ shortfallCost (S k) k) atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop.2 fun b ↦ ?_
    let e := max 0 b + 1
    have he : 0 ≤ e := by unfold e; positivity
    have hl : b < e := (le_max_right (0 : ℝ) b).trans_lt (lt_add_one _)
    filter_upwards [h.eventually (eventually_le_atBot (cycleSecond e - 1)),
      (tendsto_boundaryCap_correction he).eventually_const_lt (sub_one_lt _),
      (tendsto_boundaryCap he).eventually_const_lt hl] with k hk ht hb
    exact hb.le.trans (shortfall_of_correction (hk.trans_lt ht))
  intro h
  refine tendsto_atBot.2 fun b ↦ ?_
  obtain ⟨e, he, hl⟩ := exists_cycleSecond_lt b
  filter_upwards [h.eventually (eventually_ge_atTop (e + 1)),
    (tendsto_boundaryCap he).eventually_lt_const (lt_add_one e),
    (tendsto_boundaryCap_correction he).eventually_lt_const hl] with k hk ht hb
  exact (correction_of_shortfall (ht.trans_le hk)).trans hb.le

end ManyBody.Wire
