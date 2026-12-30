/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.Tanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Information of an Ising pair

The exact quadratic and quartic coefficients follow from finite-field
inequalities. The two-sided remainder estimate is obtained by comparing
the derivative of the quadratic deficit with cubic polynomials on a
bounded interval.
-/

@[expose] public section

open Filter Topology

namespace Real

/-- Mutual information of a pair with signed dimensionless coupling `x`, in nats. -/
noncomputable def isingInformation (x : ℝ) := x * tanh x - log (cosh x)

@[simp]
theorem isingInformation_zero : isingInformation 0 = 0 := by simp [isingInformation]

@[simp]
theorem isingInformation_neg (x : ℝ) : isingInformation (-x) = isingInformation x := by
  simp [isingInformation]

/-- Derivative of the single-bond information. -/
theorem hasDerivAt_isingInformation (x : ℝ) :
    HasDerivAt isingInformation (x * (1 - tanh x ^ 2)) x := by
  convert ((hasDerivAt_id' x).fun_mul (hasDerivAt_tanh x)).fun_sub
    ((hasDerivAt_cosh x).log (cosh_pos x).ne') using 1
  · rfl
  rw [← tanh_eq_sinh_div_cosh]
  ring

/-- Compare with the value at zero using a prescribed derivative on a finite interval. -/
theorem nonneg_of_hasDerivAt_Icc {f d : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (h0 : f 0 = 0) (hd : ∀ y, HasDerivAt f (d y) y)
    (h : ∀ y, 0 ≤ y → y ≤ x → 0 ≤ d y) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [(hd y).deriv]
    exact h y (interior_subset hy).1 (interior_subset hy).2
  exact h0 ▸ hm (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx

/-- A dimensionless lower bound which remains positive at low temperature. -/
theorem tanh_sq_le_isingInformation (x : ℝ) : tanh x ^ 2 / 2 ≤ isingInformation x := by
  suffices ∀ y : ℝ, 0 ≤ y → tanh y ^ 2 / 2 ≤ isingInformation y by
    rcases le_total 0 x with h | h
    · exact this x h
    simpa only [isingInformation_neg, tanh_neg, neg_sq,
      show (-x) ^ 4 = x ^ 4 by ring] using this (-x) (neg_nonneg.mpr h)
  intro z hz
  refine sub_nonneg.mp (nonneg_of_hasDerivAt_Icc (f := fun x ↦ isingInformation x - tanh x ^ 2 / 2)
    hz (by simp) (fun y ↦ (hasDerivAt_isingInformation y).fun_sub
      (((hasDerivAt_tanh y).fun_pow 2).div_const 2)) ?_)
  intro y hy _
  convert mul_nonneg (sub_nonneg.mpr (tanh_le_self hy))
    (sub_nonneg.mpr (tanh_sq_lt_one y).le) using 1
  ring

private theorem fourth_bound {x c : ℝ} (hx : 0 ≤ x) :
    (∀ y, 0 ≤ y → y ≤ x → c * y ^ 2 ≤ tanh y ^ 2) →
    c * x ^ 4 / 4 ≤ x ^ 2 / 2 - isingInformation x := by
  intro h
  refine sub_nonneg.mp (nonneg_of_hasDerivAt_Icc
    (f := fun y ↦ y ^ 2 / 2 - isingInformation y - c * y ^ 4 / 4) hx (by simp)
    (fun y ↦ (((hasDerivAt_id' y).fun_pow 2).div_const 2 |>.fun_sub
      (hasDerivAt_isingInformation y)).fun_sub
        ((((hasDerivAt_id' y).fun_pow 4).const_mul c).div_const 4)) ?_)
  intro y hy hxy
  convert mul_nonneg hy (sub_nonneg.mpr (h y hy hxy)) using 1
  ring

/-- The quadratic deficit is at least a quartic with a rational damping factor. -/
theorem quartic_le_isingInformation_deficit (x : ℝ) :
    x ^ 4 / (4 * (1 + x ^ 2)) ≤ x ^ 2 / 2 - isingInformation x := by
  suffices ∀ y : ℝ, 0 ≤ y → y ^ 4 / (4 * (1 + y ^ 2)) ≤ y ^ 2 / 2 - isingInformation y by
    rcases le_total 0 x with h | h
    · exact this x h
    simpa only [isingInformation_neg, tanh_neg, neg_sq,
      show (-x) ^ 4 = x ^ 4 by ring] using this (-x) (neg_nonneg.mpr h)
  intro z hz
  rw [show z ^ 4 / (4 * (1 + z ^ 2)) = (1 + z ^ 2)⁻¹ * z ^ 4 / 4 by field_simp]
  apply fourth_bound hz
  intro y hy hyz
  rw [inv_mul_eq_div]
  exact (div_le_div_of_nonneg_left (sq_nonneg y) (by positivity)
    (add_le_add_right (pow_le_pow_left₀ hy hyz 2) 1)).trans (div_one_add_sq_le_tanh_sq y)

/-- The global quartic error bound has the exact coefficient at zero. -/
theorem isingInformation_deficit_le_quartic (x : ℝ) :
    x ^ 2 / 2 - isingInformation x ≤ x ^ 4 / 4 := by
  suffices ∀ y : ℝ, 0 ≤ y → y ^ 2 / 2 - isingInformation y ≤ y ^ 4 / 4 by
    rcases le_total 0 x with h | h
    · exact this x h
    simpa only [isingInformation_neg, tanh_neg, neg_sq,
      show (-x) ^ 4 = x ^ 4 by ring] using this (-x) (neg_nonneg.mpr h)
  intro z hz
  refine sub_nonneg.mp (nonneg_of_hasDerivAt_Icc
    (f := fun y ↦ y ^ 4 / 4 - (y ^ 2 / 2 - isingInformation y)) hz (by simp)
    (fun y ↦ (((hasDerivAt_id' y).fun_pow 4).div_const 4).fun_sub
      ((((hasDerivAt_id' y).fun_pow 2).div_const 2).fun_sub (hasDerivAt_isingInformation y))) ?_)
  intro y hy _
  have ht : 0 ≤ tanh y := by simpa using strictMono_tanh.monotone hy
  convert mul_nonneg hy (sub_nonneg.mpr (pow_le_pow_left₀ ht (tanh_le_self hy) 2)) using 1
  ring

/-- A global sixth-order estimate after the first two nonzero terms. -/
theorem isingInformation_remainder (x : ℝ) :
    isingInformation x - x ^ 2 / 2 + x ^ 4 / 4 ∈ Set.Icc 0 (x ^ 6 / (4 * (1 + x ^ 2))) := by
  constructor
  · linarith [isingInformation_deficit_le_quartic x]
  rw [show x ^ 6 / (4 * (1 + x ^ 2)) = x ^ 4 / 4 - x ^ 4 / (4 * (1 + x ^ 2)) by
    field_simp
    ring]
  linarith [quartic_le_isingInformation_deficit x]

/-- Exact high-temperature coefficient for a bond of strength `J`. -/
theorem tendsto_isingInformation_div_sq (J : ℝ) :
    Tendsto (fun β ↦ isingInformation (β * J) / β ^ 2) (𝓝[≠] 0) (𝓝 (J ^ 2 / 2)) := by
  have h : Continuous fun β : ℝ ↦ J ^ 2 / (1 + (β * J) ^ 2) / 2 := by
    fun_prop (disch := intros; positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using h.tendsto 0 :
      Tendsto (fun β ↦ J ^ 2 / (1 + (β * J) ^ 2) / 2) (𝓝 0) (𝓝 (J ^ 2 / 2))))
    tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    change β ≠ 0 at hβ
    rw [le_div_iff₀ (by positivity), show J ^ 2 / (1 + (β * J) ^ 2) / 2 * β ^ 2 =
      (β * J) ^ 2 / (1 + (β * J) ^ 2) / 2 by ring]
    exact (div_le_div_of_nonneg_right (div_one_add_sq_le_tanh_sq _) (by norm_num)).trans
      (tanh_sq_le_isingInformation _)
  filter_upwards [self_mem_nhdsWithin] with β hβ
  change β ≠ 0 at hβ
  rw [div_le_iff₀ (by positivity)]
  have hb := quartic_le_isingInformation_deficit (β * J)
  linarith [show 0 ≤ (β * J) ^ 4 / (4 * (1 + (β * J) ^ 2)) by positivity]

/-- Exact high-temperature coefficient of the deficit from the area bound. -/
theorem tendsto_isingInformation_deficit_div_fourth (J : ℝ) :
    Tendsto (fun β ↦ ((β * J) ^ 2 / 2 - isingInformation (β * J)) / β ^ 4)
      (𝓝[≠] 0) (𝓝 (J ^ 4 / 4)) := by
  have h : Continuous fun β : ℝ ↦ J ^ 4 / (4 * (1 + (β * J) ^ 2)) := by
    fun_prop (disch := intros; positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using h.tendsto 0 :
      Tendsto (fun β ↦ J ^ 4 / (4 * (1 + (β * J) ^ 2))) (𝓝 0) (𝓝 (J ^ 4 / 4))))
    tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    change β ≠ 0 at hβ
    rw [le_div_iff₀ (by positivity), show J ^ 4 / (4 * (1 + (β * J) ^ 2)) * β ^ 4 =
      (β * J) ^ 4 / (4 * (1 + (β * J) ^ 2)) by rw [mul_pow]; ring]
    exact quartic_le_isingInformation_deficit _
  filter_upwards [self_mem_nhdsWithin] with β hβ
  change β ≠ 0 at hβ
  rw [div_le_iff₀ (by positivity), show J ^ 4 / 4 * β ^ 4 = (β * J) ^ 4 / 4 by ring]
  exact isingInformation_deficit_le_quartic _

/-- Saturation at one bit. The estimate includes the leading exponential
and the linear correction in the low-temperature variable. -/
theorem isingInformation_low_temperature (x : ℝ) :
    log 2 - isingInformation x ∈ Set.Icc 0 ((1 + 2 * |x|) * exp (-2 * |x|)) := by
  suffices ∀ y : ℝ, 0 ≤ y → log 2 - isingInformation y ∈
      Set.Icc 0 ((1 + 2 * y) * exp (-2 * y)) by
    rcases le_total 0 x with h | h
    · simpa [abs_of_nonneg h] using this x h
    simpa [abs_of_nonpos h] using this (-x) (neg_nonneg.mpr h)
  intro y hy
  let q := exp (-2 * y)
  have hq : 0 < q := exp_pos _
  have hc : cosh y = exp y * (1 + q) / 2 := by
    rw [cosh_eq, mul_add, mul_one, show exp y * q = exp (-y) by
      rw [show q = exp (-2 * y) from rfl, ← exp_add]; ring_nf]
  have ht : tanh y = 1 - 2 * q / (1 + q) := by
    rw [tanh_eq_sinh_div_cosh, hc, sinh_eq, show exp (-y) = exp y * q by
      rw [show q = exp (-2 * y) from rfl, ← exp_add]; ring_nf]
    field_simp
    ring
  rw [isingInformation, ht, hc, log_div (by positivity) (by norm_num),
    log_mul (by positivity) (by positivity), log_exp, show
      log 2 - (y * (1 - 2 * q / (1 + q)) - (y + log (1 + q) - log 2)) =
      log (1 + q) + 2 * y * q / (1 + q) by ring]
  constructor
  · exact add_nonneg (log_nonneg (by linarith)) (by positivity)
  · change _ ≤ (1 + 2 * y) * q
    linarith [log_le_sub_one_of_pos (show 0 < 1 + q by positivity),
      div_le_self (show 0 ≤ 2 * y * q by positivity) (show 1 ≤ 1 + q by linarith)]

end Real
