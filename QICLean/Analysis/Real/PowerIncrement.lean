/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.SpechtExpansion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Discrete increments of stretched exponentials

The final lattice step is visible when `α = 1`. For `0 < α < 1`
the increment tends to zero, and only the derivative survives.
-/

@[expose] public section

open Filter Topology

namespace Real

/-- Normalized one-step increment of any real power. -/
theorem tendsto_rpow_increment (α : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ (1 - α) * ((x + 1) ^ α - x ^ α)) atTop (𝓝 α) := by
  have h := (hasDerivAt_rpow_const (x := 1) (p := α) (.inl one_ne_zero)
    ).tendsto_slope_zero_right.comp tendsto_inv_atTop_nhdsGT_zero
  rw [one_rpow (α - 1), mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, smul_eq_mul, inv_inv, one_rpow]
  rw [rpow_sub hx, rpow_one, show 1 + x⁻¹ = (x + 1) / x by field_simp,
    div_rpow (by positivity) hx.le]
  have := rpow_pos_of_pos hx α
  field_simp

private theorem tendsto_log_increment :
    Tendsto (fun x : ℝ ↦ x * log ((x + 1) / x)) atTop (𝓝 1) := by
  have h := (hasDerivAt_log (x := 1) one_ne_zero
    ).tendsto_slope_zero_right.comp tendsto_inv_atTop_nhdsGT_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, smul_eq_mul, inv_inv, log_one, sub_zero]
  rw [show 1 + x⁻¹ = (x + 1) / x by field_simp]

/-- Limiting normalized fraction of the weight lost in a single step. -/
noncomputable def stretchStep (c α : ℝ) : ℝ :=
  if α = 1 then 1 - exp (-c) else c * α

theorem stretchStep_pos {c α : ℝ} (hc : 0 < c) (hα : 0 < α) : 0 < stretchStep c α := by
  unfold stretchStep
  split
  · exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  exact mul_pos hc hα

/-- A decaying exponential multiplied by any power, evaluated at positive radii. -/
noncomputable def stretchedPower (c α β x : ℝ) : ℝ := x ^ β * exp (-(c * x ^ α))

theorem stretchedPower_pos {x : ℝ} (hx : 0 < x) (c α β : ℝ) :
    0 < stretchedPower c α β x := by unfold stretchedPower; positivity

private noncomputable def cost (c α β x : ℝ) : ℝ :=
  c * ((x + 1) ^ α - x ^ α) - β * log ((x + 1) / x)

private theorem tendsto_scaled_cost (c β : ℝ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x ↦ x ^ (1 - α) * cost c α β x) atTop (𝓝 (c * α)) := by
  have h := ((tendsto_rpow_increment α).const_mul c).sub
    ((tendsto_log_increment.div_atTop (tendsto_rpow_atTop hα)).const_mul β)
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [cost, rpow_sub hx, rpow_one]
  ring

private theorem tendsto_cost (c β : ℝ) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1) :
    Tendsto (cost c α β) atTop (𝓝 (if α = 1 then c else 0)) := by
  rcases hα'.eq_or_lt with rfl | hlt
  · simpa using tendsto_scaled_cost c β hα
  rw [ite_eq_right hlt.ne]
  refine ((tendsto_scaled_cost c β hα).div_atTop
    (tendsto_rpow_atTop (sub_pos.mpr hlt))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact mul_div_cancel_left₀ _ (by positivity)

private theorem stretchedPower_succ (c α β : ℝ) {x : ℝ} (hx : 0 < x) :
    stretchedPower c α β (x + 1) = stretchedPower c α β x * exp (-cost c α β x) := by
  have hy : 0 < x + 1 := by positivity
  rw [stretchedPower, stretchedPower, rpow_def_of_pos hx, rpow_def_of_pos hy, cost,
    log_div hy.ne' hx.ne', ← exp_add, ← exp_add, ← exp_add]
  congr 1
  ring

private theorem mul_expSecant_neg (z : ℝ) : z * expSecant (-z) = 1 - exp (-z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rw [expSecant, ite_eq_right (neg_ne_zero.mpr hz)]
  field_simp
  ring

/-- Exact leading term of the discrete difference for any polynomial prefactor.
At the ordinary exponential endpoint the resulting constant is geometric. -/
theorem tendsto_stretchedPower_difference (c β : ℝ) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1) :
    Tendsto (fun x : ℝ ↦ (stretchedPower c α β x - stretchedPower c α β (x + 1)) /
      stretchedPower c α (β - (1 - α)) x) atTop (𝓝 (stretchStep c α)) := by
  have h := (tendsto_scaled_cost c β hα).mul
    ((continuous_expSecant.tendsto _).comp (tendsto_cost c β hα hα').neg)
  rw [show c * α * expSecant (-(if α = 1 then c else 0)) = stretchStep c α by
    by_cases ha : α = 1
    · simp [stretchStep, ha, mul_expSecant_neg]
    simp [stretchStep, ha, expSecant_zero]] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply]
  rw [mul_assoc, mul_expSecant_neg, stretchedPower_succ c α β hx, ← mul_one_sub,
    stretchedPower, stretchedPower, rpow_sub hx β (1 - α)]
  have := rpow_pos_of_pos hx β
  have := rpow_pos_of_pos hx (1 - α)
  field_simp

/-- Every fixed power is absorbed as the radius tends to infinity. -/
theorem tendsto_stretchedPower_zero {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (β : ℝ) :
    Tendsto (stretchedPower c α β) atTop (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (β / α) c hc).comp
    (tendsto_rpow_atTop hα)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, stretchedPower, ← rpow_mul hx.le, mul_div_cancel₀ _ hα.ne',
    neg_mul]

end Real
