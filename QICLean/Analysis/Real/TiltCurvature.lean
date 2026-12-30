/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.TiltMaximum
import QICLean.Analysis.Real.PolarizationBounds

/-!
# Optimal square-root sensitivity

At the complementary probability `1/(1+exp t)` the second-order
loss can be written as the binary Gibbs divergence. Its Hessian
at the origin coincides with the upper bound for the envelope.
-/

@[expose] public section

open Set Filter Topology

namespace Real

private theorem half_cosh (x : ℝ) :
    exp (2 * x) + 1 = 2 * exp x * cosh x := by
  rw [cosh_eq, exp_neg, two_mul, exp_add]
  field_simp

private theorem log_partition (t a : ℝ) :
    log (binaryPartition (exp t + 1)⁻¹ (2 * (t + a))) =
      t + a + log (cosh (t / 2 + a)) - log (cosh (t / 2)) := by
  have h : binaryPartition (exp t + 1)⁻¹ (2 * (t + a)) =
      exp (t + a) * cosh (t / 2 + a) / cosh (t / 2) := by
    have he : exp t + 1 = 2 * exp (t / 2) * cosh (t / 2) := by
      rw [← half_cosh, show 2 * (t / 2) = t by ring]
    unfold binaryPartition
    have := cosh_pos (t / 2)
    field_simp
    rw [show 2 * (t + a) = t + 2 * (t / 2 + a) by ring, exp_add t]
    have he' := half_cosh (t / 2 + a)
    rw [eq_sub_iff_add_eq.mpr he', exp_add, exp_add,
      show (t + 2 * a) / 2 = t / 2 + a by ring]
    linear_combination -exp t * exp a * cosh (t / 2 + a) * he
  rw [h, log_div (by positivity) (cosh_pos _).ne',
    log_mul (exp_pos _).ne' (cosh_pos _).ne', log_exp]

/-- Keeping the complementary prior fixed gives an explicit
test curve touching the optimum to second order. -/
theorem tiltPenalty_complementary (t a : ℝ) :
    tiltPenalty (exp t + 1)⁻¹ t a = 2 * tanh (t / 2) * a +
      binaryGibbsCost (t / 2 + a) (t / 2) := by
  have h := log_partition t 0
  rw [add_zero, add_zero, add_sub_cancel_right] at h
  rw [tiltPenalty, log_partition, h, binaryGibbsCost, tanh_half_eq_exp_sub_div]
  field_simp
  ring

/-- Matching lower bound on a positive field interval. -/
theorem div_cosh_sq_le_binaryGibbsCost {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    (x - y) ^ 2 / (2 * cosh x ^ 2) ≤ binaryGibbsCost x y := by
  obtain ⟨c, hc, he⟩ := binaryGibbsCost_mean_value x y
  have hu : y ≤ x + c * (y - x) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hc.2.le) (sub_nonneg.mpr hxy)]
  have hl := add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hc.1.le (sub_nonpos.mpr hxy)) (a := x)
  rw [he, div_mul_eq_div_div, div_eq_mul_one_div _ (cosh x ^ 2),
    ← one_sub_tanh_sq_eq_inv_cosh_sq]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (pow_le_pow_left₀ (tanh_nonneg (hy.trans hu)) (strictMono_tanh.monotone hl) 2) _)
    (by positivity)

variable {t a : ℝ}

/-- Two-sided control of the full envelope with identical curvature at zero. -/
theorem quadratic_le_tiltCost (ht : 0 ≤ t) (ha : 0 ≤ a) :
    2 * tanh (t / 2) * a + a ^ 2 / (2 * cosh (t / 2 + a) ^ 2) ≤ tiltCost t a := by
  have hp : (exp t + 1)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_left (exp_pos _).le)⟩
  refine le_trans ?_ (tiltPenalty_le_tiltCost hp ht ha)
  rw [tiltPenalty_complementary]
  have h := div_cosh_sq_le_binaryGibbsCost (show 0 ≤ t / 2 by positivity)
    (le_add_of_nonneg_right ha)
  rw [add_sub_cancel_left] at h
  exact add_le_add le_rfl h

/-- Exact one-sided curvature of the optimized penalty. -/
theorem tendsto_tiltCost_remainder (ht : 0 ≤ t) :
    Tendsto (fun a : ℝ ↦ (tiltCost t a - 2 * tanh (t / 2) * a) / a ^ 2)
      (𝓝[>] 0) (𝓝 (1 / (2 * cosh (t / 2) ^ 2))) := by
  have h : ContinuousAt (fun a : ℝ ↦ 1 / (2 * cosh (t / 2 + a) ^ 2)) 0 := by
    fun_prop (disch := positivity)
  have hl := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) h.tendsto
  simp only [add_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    rw [le_div_iff₀ (by positivity : 0 < a ^ 2), div_mul_eq_mul_div, one_mul]
    linarith only [quadratic_le_tiltCost ht ha.le]
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    rw [div_le_iff₀ (by positivity : 0 < a ^ 2), div_mul_eq_mul_div, one_mul]
    linarith only [tiltCost_le_quadratic ht ha.le]

/-- **Sharp quadratic majorant.** A nonnegative coefficient `b`
works simultaneously at all slopes exactly above the half-field sech. -/
theorem tiltCost_le_quadratic_iff (ht : 0 ≤ t) {b : ℝ} (hb : 0 ≤ b) :
    (∀ a : ℝ, 0 ≤ a → tiltCost t a ≤ 2 * tanh (t / 2) * a + b ^ 2 * a ^ 2 / 2) ↔
      1 / cosh (t / 2) ≤ b := by
  have hc := cosh_pos (t / 2)
  constructor
  · intro h
    have hu : 1 / (2 * cosh (t / 2) ^ 2) ≤ b ^ 2 / 2 := by
      apply le_of_tendsto (tendsto_tiltCost_remainder ht)
      filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      rw [div_le_iff₀ (by positivity : 0 < a ^ 2)]
      linarith only [h a ha.le]
    rw [← sq_le_sq₀ (by positivity) hb, div_pow, one_pow]
    rw [div_mul_eq_div_div, div_right_comm] at hu
    linarith
  · intro h a ha
    refine (tiltCost_le_quadratic ht ha).trans (add_le_add le_rfl ?_)
    rw [show a ^ 2 / (2 * cosh (t / 2) ^ 2) = (1 / cosh (t / 2)) ^ 2 * a ^ 2 / 2 by ring]
    gcongr

/-- Completing the square to pass from a distance estimate to a
bound on every supporting slope. -/
theorem mul_sub_le_of_le_sqrt {x y b E : ℝ} (ha : 0 ≤ a) (hE : 0 ≤ E)
    (h : x ≤ y + b * √(2 * E)) :
    x * a - E ≤ y * a + b ^ 2 * a ^ 2 / 2 := by
  linarith only [mul_le_mul_of_nonneg_right h ha, sq_nonneg (√(2 * E) - b * a),
    sq_sqrt (show 0 ≤ 2 * E by positivity)]

end Real
