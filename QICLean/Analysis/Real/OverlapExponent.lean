/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.SpechtExpansion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The sharp overlap exponent

Let `ℓ(r) = log(sinh(r)/r)`, with value zero at zero. The optimal
negative log overlap at power `s` for a log likelihood of radius `r`
is the deficit `ℓ(r) - s ℓ(sr) - (1-s) ℓ((1-s)r)`. Its derivative
in the power is governed by the same Specht curve as the endpoint
relative entropy estimates.
-/

@[expose] public section

open Filter Topology Set

namespace Real

/-- Logarithm of the hyperbolic sine divided by its argument,
extended continuously at zero. -/
noncomputable def logSinhc (r : ℝ) := log (expSecant (2 * r)) - r

/-- Optimal uniform upper bound for minus the logarithm of the Petz
overlap of order `s` at log-likelihood radius `r`. -/
noncomputable def overlapExponent (s r : ℝ) :=
  logSinhc r - s * logSinhc (s * r) - (1 - s) * logSinhc ((1 - s) * r)

/-- Center of the log-likelihood interval of the extremizing binary pair. -/
noncomputable def overlapCenter (s r : ℝ) :=
  logSinhc (s * r) - logSinhc ((1 - s) * r)

variable {s r : ℝ}

@[simp]
theorem logSinhc_zero : logSinhc 0 = 0 := by simp [logSinhc]

theorem logSinhc_eq (hr : 0 < r) : logSinhc r = log (sinh r / r) := by
  have he : expSecant (2 * r) = exp r * (sinh r / r) := by
    rw [expSecant, ite_eq_right (by positivity), two_mul, exp_add, sinh_eq, exp_neg]
    field_simp
    ring
  rw [logSinhc, he, log_mul (exp_pos r).ne' (div_pos (sinh_pos_iff.mpr hr) hr).ne',
    log_exp, add_sub_cancel_left]

theorem continuousAt_logSinhc (hr : 0 ≤ r) : ContinuousAt logSinhc r := by
  have h := (zero_lt_one.trans_le (expSecant_bounds (show 0 ≤ 2 * r by positivity)).1).ne'
  exact ((continuous_expSecant.continuousAt.comp (f := fun x ↦ 2 * x)
    (continuousAt_const.mul continuousAt_id)).log h).sub continuousAt_id

theorem mul_exp_logSinhc (hr : 0 ≤ r) : r * exp (logSinhc r) = sinh r := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  rw [logSinhc_eq hr, exp_log (div_pos (sinh_pos_iff.mpr hr) hr), mul_div_cancel₀ _ hr.ne']

theorem logSinhc_nonneg (hr : 0 ≤ r) : 0 ≤ logSinhc r := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  rw [logSinhc_eq hr]
  exact log_nonneg ((one_le_div hr).mpr (self_le_sinh_iff.mpr hr.le))

theorem logSinhc_lt (hr : 0 < r) : logSinhc r < r := by
  apply exp_lt_exp.mp
  apply lt_of_mul_lt_mul_left _ hr.le
  rw [mul_exp_logSinhc hr.le, sinh_eq]
  have h := mul_lt_mul_of_pos_left (add_one_lt_exp (show -r - r ≠ 0 by linarith)) (exp_pos r)
  rw [← exp_add, show r + (-r - r) = -r by ring] at h
  linarith only [h]

/-- The optimal center always gives an interval straddling zero. -/
theorem abs_overlapCenter_lt (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    |overlapCenter s r| < r := by
  have h (t : ℝ) (h₁ : 0 ≤ t) (h₂ : t ≤ 1) : logSinhc (t * r) ∈ Ico (0 : ℝ) r := by
    refine ⟨logSinhc_nonneg (by positivity), ?_⟩
    rcases h₁.eq_or_lt with rfl | h₁
    · simpa
    exact (logSinhc_lt (by positivity)).trans_le (mul_le_of_le_one_left hr.le h₂)
  have hu := h s hs.1 hs.2
  have hv := h (1 - s) (sub_nonneg.mpr hs.2) (sub_le_self _ hs.1)
  unfold overlapCenter
  rw [abs_lt]
  constructor <;> linarith only [hu.1, hu.2, hv.1, hv.2]

/-- A primitive of the Specht envelope. -/
theorem hasDerivAt_mul_logSinhc (hr : 0 < r) :
    HasDerivAt (fun x ↦ x * logSinhc x) (logSpecht (2 * r)) r := by
  have he : logSinhc =ᶠ[𝓝 r] fun x ↦ log (sinh x / x) := by
    filter_upwards [lt_mem_nhds hr] with x hx using logSinhc_eq hx
  have hs := sinh_pos_iff.mpr hr
  have hd := ((hasDerivAt_sinh r).div (hasDerivAt_id' r) hr.ne').log (div_pos hs hr).ne'
  refine ((hasDerivAt_id' r).fun_mul (hd.congr_of_eventuallyEq he)).congr_deriv ?_
  simp only [Pi.div_apply, logSpecht_two_mul hr, logSinhc_eq hr]
  field_simp
  ring

/-- The primitive has derivative zero at the origin. -/
theorem hasDerivAt_mul_logSinhc_zero :
    HasDerivAt (fun x ↦ x * logSinhc x) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h : Tendsto logSinhc (𝓝[≠] 0) (𝓝 0) := by
    simpa only [logSinhc_zero] using tendsto_nhdsWithin_of_tendsto_nhds
      (s := ({0}ᶜ : Set ℝ)) (continuousAt_logSinhc le_rfl).tendsto
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x ≠ 0 at hx
  rw [slope_def_field, zero_mul, sub_zero, sub_zero, mul_div_cancel_left₀ _ hx]

private theorem hasDerivAt_scaled_logSinhc (hs : 0 ≤ s) (hr : 0 ≤ r) :
    HasDerivAt (fun x ↦ x * logSinhc (x * r)) (logSpecht (2 * (s * r))) s := by
  rcases hr.eq_or_lt with rfl | hr
  · simpa using hasDerivAt_const s (0 : ℝ)
  have h : HasDerivAt (fun x ↦ x * logSinhc x) (logSpecht (2 * (s * r))) (s * r) := by
    rcases (mul_nonneg hs hr.le).eq_or_lt with he | he
    · rw [← he, mul_zero, logSpecht_zero]
      exact hasDerivAt_mul_logSinhc_zero
    exact hasDerivAt_mul_logSinhc he
  have hd := (h.comp s ((hasDerivAt_id' s).mul_const r)).div_const r
  simpa only [Function.comp_def, mul_one, one_mul, mul_div_cancel_right₀ _ hr.ne',
    mul_right_comm _ r, mul_div_cancel_right₀ _ hr.ne'] using hd

/-- Endpoint slopes give the optimal relative entropy envelope.
The derivative vanishes at power `1/2`. -/
theorem hasDerivAt_overlapExponent (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) :
    HasDerivAt (fun x ↦ overlapExponent x r)
      (logSpecht (2 * ((1 - s) * r)) - logSpecht (2 * (s * r))) s := by
  have h := (hasDerivAt_scaled_logSinhc (sub_nonneg.mpr hs.2) hr).comp s
    ((hasDerivAt_id' s).const_sub 1)
  refine (((hasDerivAt_scaled_logSinhc hs.1 hr).const_sub (logSinhc r)).sub h).congr_deriv ?_
  ring

@[simp]
theorem overlapExponent_zero (s : ℝ) : overlapExponent s 0 = 0 := by
  simp [overlapExponent]

@[simp]
theorem overlapExponent_zero_left (r : ℝ) : overlapExponent 0 r = 0 := by
  simp [overlapExponent]

theorem overlapExponent_one_sub (s r : ℝ) :
    overlapExponent (1 - s) r = overlapExponent s r := by
  simp only [overlapExponent, sub_sub_cancel]
  ring

/-- The symmetric overlap exponent is exactly `log cosh (r / 2)`. -/
theorem overlapExponent_half (hr : 0 ≤ r) :
    overlapExponent (1 / 2) r = log (cosh (r / 2)) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have ha : 0 < r / 2 := by positivity
  have he : sinh r / r = (sinh (r / 2) / (r / 2)) * cosh (r / 2) := by
    rw [show sinh r = 2 * sinh (r / 2) * cosh (r / 2) by
      rw [← sinh_two_mul, show 2 * (r / 2) = r by ring]]
    ring
  rw [overlapExponent, show 1 - 1 / 2 = (1 / 2 : ℝ) by norm_num,
    show 1 / 2 * r = r / 2 by ring, logSinhc_eq hr, logSinhc_eq ha, he,
    log_mul (div_pos (sinh_pos_iff.mpr ha) ha).ne' (cosh_pos _).ne']
  ring

end Real
