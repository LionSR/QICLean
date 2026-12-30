/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CycleRemainder

/-!
# Second-order law at a square-root offset

The relative gap is stationary at the optimal leading ratio.
Its second-order coefficient changes linearly with the squared
offset of the length from that ratio, divided by the order.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Real

variable {P : ℕ → ℕ} {d : ℝ}

/-- Second coefficient for a limiting squared shortfall `d`. -/
noncomputable def cycleSecond (d : ℝ) : ℝ := cycleRate * cycleConstant / 2 * (1 - d)

theorem cycleSecond_anti : StrictAnti cycleSecond := by
  intro d e h
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left h _)
    (half_pos (mul_pos cycleRate_pos cycleConstant_pos))

theorem tendsto_cycle_critical_ratio
    (h : Tendsto (fun k : ℕ ↦ ((k : ℝ) - P k * cycleRate) ^ 2 / k) atTop (𝓝 d)) :
    Tendsto (fun k : ℕ ↦ (P k : ℝ) / k) atTop (𝓝 (1 / cycleRate)) := by
  have hs := tendsto_div_of_sq_div h
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub hs).div_const cycleRate
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have := cycleRate_pos
  field_simp
  ring

private theorem tendsto_phase_remainder
    (hg : Tendsto (fun k ↦ (P k : ℝ)) atTop atTop)
    (hx : Tendsto (fun k : ℕ ↦ (k : ℝ) / P k) atTop (𝓝 cycleRate))
    (h : Tendsto (fun k : ℕ ↦ ((k : ℝ) - P k * cycleRate) ^ 2 / k) atTop (𝓝 d)) :
    Tendsto (fun k ↦ P k * (exp (cyclePhase (P k) k) - 1 - cyclePhase (P k) k))
      atTop (𝓝 (cycleRate * d / 2)) := by
  have hs := tendsto_cycleShift hg hx
  have hh : Tendsto (fun k : ℕ ↦ ((P k : ℝ) * cyclePhase (P k) k) ^ 2 / k)
      atTop (𝓝 d) := by
    refine tendsto_sq_div_of_offset (C := |cycleRate / 2| + 1) h ?_
    filter_upwards [hs.abs.eventually_le_const (lt_add_one _)] with k hk
    rw [cyclePhase_eq, sub_right_comm, sub_self, zero_sub, abs_neg]
    exact hk
  have hp : ∀ᶠ k in atTop, 0 < (P k : ℝ) := hg.eventually (eventually_gt_atTop 0)
  have hv : Tendsto (fun k ↦ cyclePhase (P k) k) atTop (𝓝 0) := by
    have hu := hx.mul (tendsto_div_of_sq_div hh)
    rw [mul_zero] at hu
    refine hu.congr' ?_
    filter_upwards [hp, eventually_gt_atTop 0] with k hk h₀
    field_simp
  refine tendsto_scaled_exp_remainder hv ((hx.mul hh).congr' ?_)
  filter_upwards [hp, eventually_gt_atTop 0] with k hk h₀
  field_simp

/-- Exact second-order correction for the power-mean candidate,
including displacements of either sign. -/
theorem tendsto_cycleExcess_second
    (h : Tendsto (fun k : ℕ ↦ ((k : ℝ) - P k * cycleRate) ^ 2 / k) atTop (𝓝 d)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * (k * cycleExcess (P k) k - cycleConstant))
      atTop (𝓝 (cycleSecond d)) := by
  have ht := tendsto_cycle_critical_ratio h
  have ha := cycleRate_pos
  have hg : Tendsto (fun k ↦ (P k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.num (by positivity) ht
  have hx := ht.inv₀ (by positivity)
  simp only [inv_div, div_one] at hx
  have hl := (tendsto_cycleShift hg hx).sub (tendsto_phase_remainder hg hx h)
  rw [show cycleSecond d = cycleConstant * (cycleRate / 2 - cycleRate * d / 2) by
    unfold cycleSecond; ring]
  refine tendsto_second_of_denom (hl.congr fun k ↦ ?_)
  rw [cycleDenom_eq]
  ring

end Real
