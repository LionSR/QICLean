/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.OverlapExponent
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The large-width limit of the optimal overlap exponent

For an order in the open interval, the exact linear slope is
`2s(1-s)` and the constant correction is minus the binary entropy.
We give both an exponential remainder at fixed order and an
order-independent remainder `1/r`, including powers zero and one.
-/

@[expose] public section

open Set Filter Topology

namespace Real

variable {s r : ℝ}

private theorem logSinhc_large (hr : 0 < r) :
    logSinhc r = r - log (2 * r) + log (1 - exp (-(2 * r))) := by
  have ht : 0 < 1 - exp (-(2 * r)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have h : sinh r / r = exp r / (2 * r) * (1 - exp (-(2 * r))) := by
    rw [sinh_eq, div_mul_eq_mul_div, mul_sub, ← exp_add,
      show r + -(2 * r) = -r by ring]
    ring
  rw [logSinhc_eq hr, h, log_mul (by positivity) ht.ne',
    log_div (exp_pos _).ne' (by positivity), log_exp]

private theorem normalized_sinh_gap (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    let x := s * (logSinhc r - logSinhc (s * r))
    let y := s * (1 - s) * r
    x ≤ y ∧ x - y - s * log s ∈ Icc 0 (s / (exp (2 * (s * r)) - 1)) := by
  rcases hs.1.eq_or_lt with h | h
  · simp [← h]
  have hsr := mul_pos h hr
  have hn : 0 < 1 - exp (-(2 * (s * r))) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hm : 1 - exp (-(2 * (s * r))) ≤ 1 - exp (-(2 * r)) :=
    sub_le_sub_left (exp_le_exp.mpr (by linarith [mul_le_of_le_one_left hr.le hs.2])) _
  have hd := hn.trans_le hm
  have ha := log_le_log hn hm
  have hb : log (1 - exp (-(2 * r))) ≤ 0 :=
    log_nonpos hd.le (sub_le_self _ (exp_pos _).le)
  have hc : -log (1 - exp (-(2 * (s * r)))) ≤ 1 / (exp (2 * (s * r)) - 1) := by
    have ht := one_lt_exp_iff.mpr (show 0 < 2 * (s * r) by positivity)
    rw [← log_inv]
    refine (log_le_sub_one_of_pos (inv_pos.mpr hn)).trans_eq ?_
    rw [exp_neg, show 1 - (exp (2 * (s * r)))⁻¹ =
      (exp (2 * (s * r)) - 1) / exp (2 * (s * r)) by field_simp, inv_div]
    rw [div_sub_one (sub_pos.mpr ht).ne', sub_sub_cancel]
  have hl : log s + log (1 - exp (-(2 * r))) ≤ log (1 - exp (-(2 * (s * r)))) := by
    rw [← log_mul h.ne' hd.ne']
    refine log_le_log (mul_pos h hd) ?_
    have hch := convexOn_exp.2 (mem_univ (-(2 * r))) (mem_univ 0)
      hs.1 (sub_nonneg.mpr hs.2) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one,
      show s * -(2 * r) = -(2 * (s * r)) by ring] at hch
    linarith only [hch]
  dsimp only
  rw [logSinhc_large hr, logSinhc_large hsr, show 2 * (s * r) = s * (2 * r) by ring,
    log_mul h.ne' (by positivity)]
  rw [show s * (2 * r) = 2 * (s * r) by ring]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hl hs.1]
  · linarith only [mul_le_mul_of_nonneg_left ha hs.1]
  have hg := mul_le_mul_of_nonneg_left hc hs.1
  rw [mul_one_div] at hg
  linarith only [hg, mul_le_mul_of_nonneg_left hb hs.1]

/-- **Wide interval regime.** The entropy correction is optimal,
and the displayed remainder decays exponentially at fixed order. -/
theorem overlapExponent_wide (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    overlapExponent s r ≤ 2 * s * (1 - s) * r ∧
      overlapExponent s r - 2 * s * (1 - s) * r + binEntropy s ∈
        Icc 0 (s / (exp (2 * (s * r)) - 1) +
          (1 - s) / (exp (2 * ((1 - s) * r)) - 1)) := by
  obtain ⟨h₁, h₂, h₃⟩ := normalized_sinh_gap hs hr
  have h := normalized_sinh_gap (s := 1 - s) ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩ hr
  rw [sub_sub_cancel] at h
  rw [overlapExponent, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  exact ⟨by linarith only [h₁, h.1], by linarith only [h₂, h.2.1],
    by linarith only [h₃, h.2.2]⟩

/-- Uniform estimate even for powers depending on the radius. -/
theorem overlapExponent_wide_uniform (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    |overlapExponent s r - (2 * s * (1 - s) * r - binEntropy s)| ≤ 1 / r := by
  have h (a : ℝ) (ha : 0 ≤ a) : a / (exp (2 * (a * r)) - 1) ≤ 1 / (2 * r) := by
    rcases ha.eq_or_lt with rfl | ha
    · simp only [zero_div]
      positivity
    have ht := sub_pos.mpr (one_lt_exp_iff.mpr (show 0 < 2 * (a * r) by positivity))
    rw [div_le_div_iff₀ ht (by positivity)]
    linarith only [add_one_le_exp (2 * (a * r))]
  have ht := (overlapExponent_wide hs hr).2
  rw [sub_sub_eq_add_sub, add_sub_right_comm, abs_of_nonneg ht.1]
  exact ht.2.trans ((add_le_add (h s hs.1) (h _ (sub_nonneg.mpr hs.2))).trans_eq (by ring))

/-- The limiting intercept at every fixed order. -/
theorem tendsto_overlapExponent_sub_linear (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun r ↦ overlapExponent s r - 2 * s * (1 - s) * r)
      atTop (𝓝 (-binEntropy s)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ?_ (tendsto_inv_atTop_zero (𝕜 := ℝ))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [Real.norm_eq_abs, sub_right_comm, sub_neg_eq_add, ← sub_sub_eq_add_sub, ← one_div]
  exact overlapExponent_wide_uniform hs hr

end Real
