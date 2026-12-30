/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.RectangleJump
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Analytic continuation through a sine strip

The map `z ↦ sin z` sends the upper half of the strip `|Re z| ≤ π/2` into the
upper half-plane and its vertical edges onto the real rays. The multiplier
`exp (p cos z) / (1 + cos z)` grows at the midpoint and is integrable on the
two sides. It cancels the spectral decay on the top edge up to a bounded factor.
-/

@[expose] public section

open Real Set MeasureTheory

namespace SineStrip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : ℂ → E} {D p q r x y : ℝ}

private theorem cos_parts (z : ℂ) :
    (Complex.cos z).re = cos z.re * cosh z.im ∧
    (Complex.cos z).im = -(sin z.re * sinh z.im) := by
  rw [Complex.cos_eq]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sinh_ofReal_re]

private theorem sin_height (z : ℂ) : (Complex.sin z).im = cos z.re * sinh z.im := by
  rw [Complex.sin_eq]
  simp [Complex.cos_ofReal_re, Complex.sinh_ofReal_re]

private theorem den_norm (z : ℂ) (hx : |z.re| ≤ π / 2) :
    ‖1 + Complex.cos z‖ = cos z.re + cosh z.im := by
  have hc := cos_nonneg_of_mem_Icc (show z.re ∈ Icc (-(π / 2)) (π / 2) from abs_le.mp hx)
  refine (sq_eq_sq₀ (norm_nonneg _) (add_nonneg hc (cosh_pos _).le)).mp ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    (cos_parts z).1, (cos_parts z).2, zero_add]
  linear_combination (sinh z.im) ^ 2 * sin_sq_add_cos_sq z.re -
    (1 - (cos z.re) ^ 2) * cosh_sq_sub_sinh_sq z.im

private theorem denom (z : ℂ) (hx : |z.re| ≤ π / 2) : 1 ≤ ‖1 + Complex.cos z‖ := by
  rw [den_norm z hx]
  exact (one_le_cosh _).trans (le_add_of_nonneg_left
    (cos_nonneg_of_mem_Icc (by simpa [neg_div] using abs_le.mp hx)))

private noncomputable def lift (p : ℝ) (F : ℂ → E) (z : ℂ) : E :=
  (Complex.exp (p * Complex.cos z) / (1 + Complex.cos z)) • F (Complex.sin z)

omit [CompleteSpace E] in
private theorem lift_diff (hF : Differentiable ℂ F) (p : ℝ) (z : ℂ) (hz : |z.re| ≤ π / 2) :
    DifferentiableAt ℂ (lift p F) z := by
  have hn : 1 + Complex.cos z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (denom z hz))
  unfold lift
  fun_prop (disch := assumption)

omit [CompleteSpace E] in
private theorem norm_lift_zero (p : ℝ) (F : ℂ → E) : ‖lift p F 0‖ = exp p / 2 * ‖F 0‖ := by
  simp only [lift, Complex.cos_zero, Complex.sin_zero, norm_smul, norm_div, mul_one,
    Complex.norm_exp, Complex.ofReal_re, one_add_one_eq_two, Complex.norm_ofNat]

omit [CompleteSpace E] in
private theorem norm_lift (hdec : ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ D * exp (-p * z.im))
    {z : ℂ} (hx : |z.re| ≤ π / 2) (hy : 0 ≤ z.im) :
    ‖lift p F z‖ ≤ D * exp (p * cos z.re * exp (-z.im)) / (cos z.re + cosh z.im) := by
  have hc := cos_nonneg_of_mem_Icc (show z.re ∈ Icc (-(π / 2)) (π / 2) from abs_le.mp hx)
  have hi : 0 ≤ (Complex.sin z).im := by
    rw [sin_height]
    exact mul_nonneg hc (sinh_nonneg_iff.mpr hy)
  rw [lift, norm_smul]
  refine (mul_le_mul_of_nonneg_left (hdec _ hi) (norm_nonneg _)).trans_eq ?_
  rw [norm_div, den_norm z hx, Complex.norm_exp, Complex.re_ofReal_mul, (cos_parts z).1,
    sin_height, ← cosh_sub_sinh, show p * cos z.re * (cosh z.im - sinh z.im) =
      p * (cos z.re * cosh z.im) + -p * (cos z.re * sinh z.im) by ring, exp_add]
  ring

omit [CompleteSpace E] in
private theorem side_bound (hD : 0 ≤ D)
    (hdec : ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ D * exp (-p * z.im))
    (hx : |x| = π / 2) (hy : 0 ≤ y) :
    ‖lift p F (x + y * Complex.I)‖ ≤ 4 * D / π * exp (-y) * (π / 2) := by
  have hc : cos x = 0 := by rw [← cos_abs, hx, cos_pi_div_two]
  refine (norm_lift hdec (z := x + y * Complex.I) (by simpa using hx.le) (by simpa)).trans ?_
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add,
    hc, zero_mul, exp_zero]
  have hl : exp y / 2 ≤ cosh y := by
    rw [cosh_eq]
    linarith [exp_pos (-y)]
  refine (div_le_div_of_nonneg_left hD (by positivity) hl).trans_eq ?_
  rw [exp_neg]
  field_simp
  ring

omit [CompleteSpace E] in
private theorem top_bound (hD : 0 ≤ D) (hp : 0 ≤ p)
    (hdec : ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ D * exp (-p * z.im))
    (hx : |x| ≤ π / 2) (hy : y = 40 + p) :
    ‖lift p F (x + y * Complex.I)‖ ≤ 3 * D / 40 * y := by
  have hy' : 0 < y := by linarith
  refine (norm_lift hdec (z := x + y * Complex.I) (by simpa) (by simpa using hy'.le)).trans ?_
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  have h₁ : 1 ≤ cos x + cosh y := (one_le_cosh _).trans
    (le_add_of_nonneg_left (cos_nonneg_of_mem_Icc (by simpa [neg_div] using abs_le.mp hx)))
  have he : p * cos x * exp (-y) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul]
    linarith [mul_le_of_le_one_right hp (cos_le_one x), add_one_le_exp y]
  refine (div_le_self (by positivity) h₁).trans ?_
  have ht := (exp_le_exp.mpr he).trans exp_one_lt_three.le
  nlinarith [mul_le_mul_of_nonneg_left ht hD, mul_nonneg hp hD]

omit [CompleteSpace E] in
private theorem jump_bound (F : ℂ → E) (p : ℝ) (hx : x ∈ Ioc 0 (π / 2)) :
    ‖lift p F x - lift p F (-↑x)‖ / x ≤
      exp (p * cos x) * (‖F (sin x) - F (-↑(sin x))‖ / x) := by
  have hx' : |(x : ℂ).re| ≤ π / 2 := by simpa [abs_of_pos hx.1] using hx.2
  rw [lift, lift, Complex.cos_neg, Complex.sin_neg, ← smul_sub, norm_smul,
    norm_div, Complex.norm_exp, Complex.re_ofReal_mul, Complex.cos_ofReal_re,
    ← Complex.ofReal_sin, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_self (exp_pos _).le (denom _ hx')) (norm_nonneg _)) hx.1.le

/-- Spectral decay in the upper half-plane converts to localization of the value
at zero. Only the real jump on the segment `[-1,1]` enters. -/
theorem norm_le_of_jump (hF : Differentiable ℂ F) (hD : 0 ≤ D) (hp : 0 ≤ p)
    (hdec : ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ D * exp (-p * z.im))
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 (π / 2))
    (hj : ∀ x ∈ Ioc 0 (π / 2), exp (p * cos x) * (‖F (sin x) - F (-↑(sin x))‖ / x) ≤ g x) :
    π * (exp p / 2 * ‖F 0‖) ≤ (∫ x in 0..π/2, g x) + 3 * D := by
  have hk : Continuous (fun y : ℝ ↦ 4 * D / π * exp (-y)) := by fun_prop
  have h := Complex.norm_cauchy_upperEdges_le pi_div_two_pos (show 0 < 40 + p by positivity)
    (lift_diff hF p) (H := 3 * D / 40) hg (hk.intervalIntegrable _ _)
    (fun x hx ↦ (jump_bound F p hx).trans (hj x hx))
    (fun _ hx ↦ top_bound hD hp hdec hx rfl)
    (fun _ hx _ hy ↦ side_bound hD hdec hx hy.1.le)
  rw [norm_lift_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg exp, integral_exp, neg_zero, exp_zero] at h
  refine h.trans ?_
  have hπ : 4 * D / π ≤ 4 * D / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) pi_gt_three.le
  have hs := mul_le_of_le_one_right (by positivity : 0 ≤ 4 * D / π)
    (sub_le_self _ (exp_pos (-(40 + p))).le)
  linarith [mul_le_mul_of_nonneg_left pi_lt_four.le hD]

end SineStrip
