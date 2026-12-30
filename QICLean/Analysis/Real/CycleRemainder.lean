/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.SquaredOffset
public import QICLean.Analysis.Real.CycleDenom
public import QICLean.Analysis.Real.LogCycleCorrection

/-!
# Asymptotic quadratic loss from displacing a cycle

For perturbations of order `1/√k`, multiplication by the number
of edges keeps the quadratic exponential term. The cubic tail
vanishes, without requiring a limit of the signed perturbation.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Real

variable {P : ℕ → ℕ} {x : ℝ}

/-- Retain the quadratic term of a scaled exponential remainder.
The scaling may diverge. -/
theorem tendsto_scaled_exp_remainder {u v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0))
    (h : Tendsto (fun k ↦ u k * v k ^ 2) atTop (𝓝 x)) :
    Tendsto (fun k ↦ u k * (exp (v k) - 1 - v k)) atTop (𝓝 (x / 2)) := by
  have hz := (h.abs.mul hv.abs).mul_const (2 / 9)
  simp only [abs_zero, mul_zero, zero_mul] at hz
  have he : Tendsto (fun k ↦ u k * (exp (v k) - 1 - v k) - u k * v k ^ 2 / 2)
      atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hz
    filter_upwards [hv.abs.eventually_le_const (by simp : |(0 : ℝ)| < 1)] with k hk
    have ht := exp_bound hk (by decide : 0 < 3)
    norm_num [Finset.sum_range_succ, Nat.factorial] at ht
    rw [Real.dist_eq, sub_zero,
      show u k * (exp (v k) - 1 - v k) - u k * v k ^ 2 / 2 =
        u k * (exp (v k) - (1 + v k + v k ^ 2 / 2)) by ring,
      abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (v k))]
    rw [pow_succ |v k| 2, sq_abs] at ht
    exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans_eq (by ring)
  simpa only [sub_add_cancel, zero_add] using! he.add (h.div_const 2)

/-- At the critical ratio the logarithmic shift has a fixed limit. -/
theorem tendsto_cycleShift (hg : Tendsto (fun k ↦ (P k : ℝ)) atTop atTop)
    (h : Tendsto (fun k : ℕ ↦ (k : ℝ) / P k) atTop (𝓝 cycleRate)) :
    Tendsto (fun k ↦ cycleShift (P k) k) atTop (𝓝 (cycleRate / 2)) := by
  have ht := h.mul (tendsto_cycleRatio_error hg)
  rw [mul_one_div] at ht
  refine ht.congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with k hk
  unfold cycleShift
  field_simp

/-- Transfer a constant shift of the denominator to the second
coefficient of its reciprocal. -/
theorem tendsto_second_of_denom
    (h : Tendsto (fun k : ℕ ↦ (k : ℝ) - cycleConstant * cycleDenom (P k) k) atTop (𝓝 x)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * (k * cycleExcess (P k) k - cycleConstant))
      atTop (𝓝 (cycleConstant * x)) := by
  have hz := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (h.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [sub_zero] at hz
  have hd : Tendsto (fun k : ℕ ↦ cycleConstant * cycleDenom (P k) k / k)
      atTop (𝓝 1) := by
    refine hz.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [sub_div, div_self (by positivity), sub_sub_cancel]
  have ht := (h.const_mul cycleConstant).div hd one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hd.eventually (lt_mem_nhds zero_lt_one)] with k hhk hk
  have hc := cycleConstant_pos
  rw [Pi.div_apply, cycleExcess_eq]
  change 0 < cycleConstant * cycleDenom (P k) k / k at hk
  have hk' := (mul_pos_iff_of_pos_left hc).mp
    ((div_pos_iff_of_pos_right (by positivity : 0 < (k : ℝ))).mp hk)
  field_simp

end Real
