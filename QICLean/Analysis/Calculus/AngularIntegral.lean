/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.AngularEstimate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A uniform bound at the angular maximum

Only `exp (sqrt (p² + q²))` survives integration, with no polynomial or logarithmic
factor in either parameter.
-/

@[expose] public section

open Real Set MeasureTheory

namespace SineStrip

variable {p q r : ℝ}

private theorem integral_gauss_le (hr : 0 < r) (u : ℝ) :
    (∫ x : ℝ in 0..π/2, 2 * √r * exp r * exp (-(r / 4) * (x - u) ^ 2)) ≤ 7.1 * exp r := by
  have hd : 0 < r / 4 := by positivity
  have hl : (∫ x : ℝ in 0..π/2, exp (-(r / 4) * (x - u) ^ 2)) ≤ √(π / (r / 4)) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    have h := integrable_exp_neg_mul_sq hd
    refine (setIntegral_le_integral (h.comp_sub_right u)
      (Filter.Eventually.of_forall fun t ↦ (exp_pos _).le)).trans_eq ?_
    rw [integral_sub_right_eq_self (fun t ↦ exp (-(r / 4) * t ^ 2)) u, integral_gaussian]
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 * √r * exp r)).trans ?_
  rw [mul_right_comm _ (exp r), mul_assoc 2, ← sqrt_mul hr.le,
    show r * (π / (r / 4)) = 4 * π by field_simp]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  nlinarith [sq_sqrt (by positivity : 0 ≤ 4 * π), pi_lt_d2]

/-- **Uniform angular bound** in a form suitable for integration of vector-valued
functions. A continuous majorant covers the removable endpoint at zero. -/
theorem exists_angular_majorant (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < r)
    (he : r ^ 2 = p ^ 2 + q ^ 2) :
    ∃ g : ℝ → ℝ, Continuous g ∧
      (∀ x ∈ Ioc 0 (π / 2), exp (p * cos x) * ((exp (q * sin x) - 1) / x) ≤ g x) ∧
      (∫ x in 0..π/2, g x) ≤ 7.1 * exp r := by
  obtain ⟨u, hu, hp', hq'⟩ := exists_angle hp hq hr he
  exact ⟨_, by fun_prop, fun _ hx ↦ angular_le hx hu hr hq hp' hq', integral_gauss_le hr u⟩

end SineStrip
