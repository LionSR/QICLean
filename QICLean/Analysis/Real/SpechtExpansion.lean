/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.Specht
import QICLean.Analysis.Real.LogClipping
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A sharp fourth-order improvement to the quadratic thermal bound

The derivative of `logSpecht (2t)` is `t` times one minus the square
of the Langevin function. Two polynomial comparisons yield the
optimal fourth-order correction and a global sixth-order remainder.
-/

@[expose] public section

open Filter Topology Set

namespace Real

/-- The exponential chord extends continuously at a point. -/
theorem continuous_expSecant : Continuous expSecant := by
  have he : expSecant = dslope exp 0 := by
    funext t
    by_cases ht : t = 0
    · rw [ht, expSecant_zero, dslope_same, (hasDerivAt_exp 0).deriv, exp_zero]
    rw [expSecant, ite_eq_right ht, dslope_of_ne _ ht, slope_def_field, exp_zero, sub_zero]
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · rw [ht, continuousAt_dslope_same]
    exact (hasDerivAt_exp 0).differentiableAt
  exact (continuousAt_dslope_of_ne ht).mpr continuous_exp.continuousAt

variable {t : ℝ}

/-- Continuity also at infinite temperature. -/
theorem continuousAt_logSpecht (ht : 0 ≤ t) : ContinuousAt logSpecht t := by
  have h := (zero_lt_one.trans_le (expSecant_bounds ht).1).ne'
  exact ((continuous_expSecant.continuousAt.log h).add
    (continuous_expSecant.continuousAt.inv₀ h)).sub continuousAt_const

/-- Hyperbolic form of the spectral envelope. -/
theorem logSpecht_two_mul (ht : 0 < t) :
    logSpecht (2 * t) = log (sinh t / t) + t * (cosh t / sinh t) - 1 := by
  have hs := sinh_pos_iff.mpr ht
  have he : expSecant (2 * t) = exp t * (sinh t / t) := by
    rw [expSecant, ite_eq_right (by positivity), two_mul, exp_add, sinh_eq, exp_neg]
    field_simp
    ring
  have he' : (expSecant (2 * t))⁻¹ = t * (cosh t / sinh t - 1) := by
    rw [he, ← div_sub_same hs.ne']
    field_simp
    rw [← cosh_add_sinh t]
    nlinarith [cosh_sq t]
  rw [logSpecht, he', he, log_mul (exp_pos t).ne' (div_pos hs ht).ne', log_exp]
  ring

/-- Squared deviation of the derivative from the quadratic cost. -/
theorem hasDerivAt_logSpecht_two_mul (ht : 0 < t) :
    HasDerivAt (fun x ↦ logSpecht (2 * x))
      (t * (1 - (cosh t / sinh t - 1 / t) ^ 2)) t := by
  have hs := sinh_pos_iff.mpr ht
  have he : (fun x ↦ logSpecht (2 * x)) =ᶠ[𝓝 t]
      fun x ↦ log (sinh x / x) + x * (cosh x / sinh x) - 1 := by
    filter_upwards [lt_mem_nhds ht] with x hx using logSpecht_two_mul hx
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert ((((hasDerivAt_sinh t).div (hasDerivAt_id' t) ht.ne').log (div_pos hs ht).ne').fun_add
    ((hasDerivAt_id' t).fun_mul ((hasDerivAt_cosh t).div
      (hasDerivAt_sinh t) hs.ne'))).sub_const 1 using 1
  simp only [Pi.div_apply]
  field_simp
  ring

private theorem t_cosh_le (ht : 0 ≤ t) : t * cosh t ≤ (1 + t ^ 2 / 3) * sinh t := by
  refine sub_nonneg.mp (nonneg_of_hasDerivAt_Icc
    (f := fun x ↦ (1 + x ^ 2 / 3) * sinh x - x * cosh x) ht (by simp)
    (fun x ↦ (((((hasDerivAt_id' x).fun_pow 2).div_const 3).const_add 1).fun_mul
      (hasDerivAt_sinh x)).fun_sub ((hasDerivAt_id' x).fun_mul (hasDerivAt_cosh x))) ?_)
  intro x hx _
  norm_num
  linarith only [mul_le_mul_of_nonneg_left (Entropy.sinh_le_mul_cosh hx) hx]

private theorem le_t_cosh (ht : 0 ≤ t) :
    (1 + t ^ 2 / 3 - t ^ 4 / 45) * sinh t ≤ t * cosh t := by
  refine sub_nonneg.mp (nonneg_of_hasDerivAt_Icc
    (f := fun x ↦ x * cosh x - (1 + x ^ 2 / 3 - x ^ 4 / 45) * sinh x) ht (by simp)
    (fun x ↦ ((hasDerivAt_id' x).fun_mul (hasDerivAt_cosh x)).fun_sub
      ((((((hasDerivAt_id' x).fun_pow 2).div_const 3).const_add 1).fun_sub
        (((hasDerivAt_id' x).fun_pow 4).div_const 45)).fun_mul (hasDerivAt_sinh x))) ?_)
  intro x hx _
  norm_num
  linarith only [mul_le_mul_of_nonneg_left (t_cosh_le hx) hx,
    mul_le_mul_of_nonneg_left (Entropy.sinh_le_mul_cosh hx) (pow_nonneg hx 3)]

/-- A two-sided approximation to the Langevin function, at every positive argument. -/
theorem langevin_bounds (ht : 0 < t) :
    max 0 (t / 3 - t ^ 3 / 45) ≤ cosh t / sinh t - 1 / t ∧
      cosh t / sinh t - 1 / t ≤ t / 3 := by
  have hs := sinh_pos_iff.mpr ht
  rw [max_le_iff]
  constructor
  · constructor
    · field_simp
      linarith only [Entropy.sinh_le_mul_cosh ht.le]
    field_simp
    linarith only [le_t_cosh ht.le]
  field_simp
  linarith only [t_cosh_le ht.le]

/-- Uniform quadratic increment bound, including intervals
based away from the origin. -/
theorem logSpecht_sub_le_sq {a : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) :
    logSpecht (2 * t) - logSpecht (2 * a) ≤ (t ^ 2 - a ^ 2) / 2 := by
  let f (x : ℝ) := x ^ 2 / 2 - logSpecht (2 * x)
  have hc : ContinuousOn f (Icc a t) := by
    have hu : ContinuousOn (fun x : ℝ ↦ 2 * x) (Icc a t) := by fun_prop
    refine ContinuousOn.sub (by fun_prop) (fun x hx ↦ ?_)
    exact (continuousAt_logSpecht (mul_nonneg (by norm_num)
      (ha.trans hx.1))).comp_continuousWithinAt (hu x hx)
  have hd (x : ℝ) (hx : x ∈ interior (Icc a t)) :
      HasDerivAt f (x * (cosh x / sinh x - 1 / x) ^ 2) x := by
    rw [interior_Icc] at hx
    convert (((hasDerivAt_id' x).fun_pow 2).div_const 2).fun_sub
      (hasDerivAt_logSpecht_two_mul (ha.trans_lt hx.1)) using 1
    ring
  have h : MonotoneOn f (Icc a t) := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hd x hx).deriv.symm ▸ mul_nonneg (ha.trans (interior_subset hx).1) (sq_nonneg _))
  have he := h (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  unfold f at he
  linarith only [he]

/-- A sixth-order remainder for increments, vanishing also on the diagonal. -/
theorem logSpecht_remainder_sub {a : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) :
    logSpecht (2 * t) - t ^ 2 / 2 + t ^ 4 / 36 -
      (logSpecht (2 * a) - a ^ 2 / 2 + a ^ 4 / 36) ∈ Icc 0 ((t ^ 6 - a ^ 6) / 405) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  let f (x : ℝ) := logSpecht (2 * x) - x ^ 2 / 2 + x ^ 4 / 36
  let d (x : ℝ) := x * (x ^ 2 / 9 - (cosh x / sinh x - 1 / x) ^ 2)
  have hc : ContinuousOn f (Icc a t) := by
    have hu : ContinuousOn (fun x ↦ 2 * x) (Icc a t) := by fun_prop
    have hv : ContinuousOn (fun x ↦ logSpecht (2 * x)) (Icc a t) :=
      fun x hx ↦ (continuousAt_logSpecht (mul_nonneg (by norm_num) (ha.trans hx.1)))
        |>.comp_continuousWithinAt (hu x hx)
    exact (hv.sub (by fun_prop)).add (by fun_prop)
  have hd (x : ℝ) (hx : x ∈ Ioo a t) : HasDerivAt f (d x) x := by
    convert ((hasDerivAt_logSpecht_two_mul (ha.trans_lt hx.1)).fun_sub
      (((hasDerivAt_id' x).fun_pow 2).div_const 2)).fun_add
        (((hasDerivAt_id' x).fun_pow 4).div_const 36) using 1
    unfold d
    ring
  obtain ⟨x, hx, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f d ht hc hd
    (fun x ↦ x ^ 6) (fun x ↦ 6 * x ^ 5) (by fun_prop)
    (fun x _ ↦ by simpa using (hasDerivAt_id' x).fun_pow 6)
  have hx' := ha.trans_lt hx.1
  let L := cosh x / sinh x - 1 / x
  obtain ⟨hl, hu⟩ := langevin_bounds hx'
  obtain ⟨hn, hl'⟩ := max_le_iff.mp hl
  have hh : 0 ≤ d x := by
    apply mul_nonneg hx'.le
    rw [sub_nonneg]
    convert pow_le_pow_left₀ hn hu 2 using 1
    ring
  have hg : d x ≤ (6 * x ^ 5) / 405 := by
    have hh' : x ^ 2 / 9 - L ^ 2 ≤ x ^ 3 / 45 * (2 * x / 3) := by
      have h₁ : x / 3 - L ≤ x ^ 3 / 45 := by unfold L; linarith only [hl']
      have h₂ : 0 ≤ x / 3 + L := by unfold L; linarith only [hn, hx']
      have h₃ : x / 3 + L ≤ 2 * x / 3 := by unfold L; linarith only [hu]
      have := hx'
      linarith only [mul_le_mul h₁ h₃ h₂ (show 0 ≤ x ^ 3 / 45 by positivity)]
    exact (mul_le_mul_of_nonneg_left hh' hx'.le).trans_eq (by ring)
  have hp : 0 < 6 * x ^ 5 := by have := hx'; positivity
  have hdiff := sub_nonneg.mpr (pow_le_pow_left₀ ha ht.le 6)
  change 0 ≤ f t - f a ∧ f t - f a ≤ _
  constructor
  · exact nonneg_of_mul_nonneg_left (he ▸ mul_nonneg hdiff hh) hp
  apply le_of_mul_le_mul_right _ hp
  rw [← he]
  exact (mul_le_mul_of_nonneg_left hg hdiff).trans_eq (by ring)

/-- **Global sixth-order remainder.** The quadratic estimate overstates
the sharp information by `t⁴/36` to leading order. -/
theorem logSpecht_remainder (ht : 0 ≤ t) :
    0 ≤ logSpecht (2 * t) - t ^ 2 / 2 + t ^ 4 / 36 ∧
      logSpecht (2 * t) - t ^ 2 / 2 + t ^ 4 / 36 ≤ t ^ 6 / 405 := by
  simpa [mem_Icc] using logSpecht_remainder_sub le_rfl ht

/-- Optimal fourth-order correction to the unit-strength area constant. -/
theorem tendsto_logSpecht_deficit_div_fourth :
    Tendsto (fun t : ℝ ↦ (t ^ 2 / 2 - logSpecht (2 * |t|)) / t ^ 4)
      (𝓝[≠] 0) (𝓝 (1 / 36)) := by
  have ht : Tendsto (fun t : ℝ ↦ 1 / 36 - t ^ 2 / 405) (𝓝[≠] 0) (𝓝 (1 / 36)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      have h : Continuous fun t : ℝ ↦ 1 / 36 - t ^ 2 / 405 := by fun_prop
      simpa using h.tendsto 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht'
    change t ≠ 0 at ht'
    rw [le_div_iff₀ (by positivity)]
    have h := (logSpecht_remainder (abs_nonneg t)).2
    rw [sq_abs, show |t| ^ 4 = t ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)],
      show |t| ^ 6 = t ^ 6 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at h
    linarith only [h]
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change t ≠ 0 at ht'
  rw [div_le_iff₀ (by positivity)]
  have h := (logSpecht_remainder (abs_nonneg t)).1
  rw [sq_abs, show |t| ^ 4 = t ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at h
  linarith only [h]

end Real
