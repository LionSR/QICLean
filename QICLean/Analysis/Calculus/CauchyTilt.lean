/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.CauchyProfile
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# A uniform short-time estimate for Gaussian clustering

Split the window at one standard deviation. Near the pole, integrate the exponential
against the uniform bound on the normalized density. Elsewhere the Cauchy denominator
absorbs the normalization, so a Gaussian exponential moment suffices. The free tilt `u`
interpolates between the two estimates with no distance-dependent prefactor.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

namespace GaussianFilter

private theorem exp_abs_le_add (v t : ℝ) :
    exp (v * |t|) ≤ exp (v * t) + exp (-v * t) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos ht, mul_neg, ← neg_mul]
  exact le_add_of_nonneg_left (exp_pos _).le

private theorem integral_twosided_exp_le {b : ℝ} (hb : 0 ≤ b) (v : ℝ) :
    ∫ t in Icc (-b) b, v * (exp (v * t) + exp (-v * t)) ≤ 2 * exp (v * b) := by
  have hd (t : ℝ) : HasDerivAt (fun x ↦ exp (v * x) - exp (-v * x))
      (v * (exp (v * t) + exp (-v * t))) t := by
    convert! (((hasDerivAt_id' t).const_mul v).exp.sub
      ((hasDerivAt_id' t).const_mul (-v)).exp) using 1
    ring
  have hc : Continuous fun t : ℝ ↦ v * (exp (v * t) + exp (-v * t)) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hb),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hc.intervalIntegrable _ _),
    neg_mul_neg, mul_neg, neg_mul]
  linarith [exp_pos (-(v * b))]

private theorem kernel_mul_le {h : ℝ≥0} (hh : 0 < h) (t : ℝ) :
    kernel h⁻¹ 0 * kernel h t ≤ 1 / 6 := by
  rw [kernel_inv_zero_eq_sqrt, kernel_eq, sqrt_div (by positivity),
    sqrt_mul (by positivity : 0 ≤ 2 * π)]
  calc
    _ = exp (-t ^ 2 / (2 * h)) / (2 * π) := by
      have hp : √(2 * π) ^ 2 = 2 * π := sq_sqrt (by positivity)
      field_simp
      nlinarith
    _ ≤ 1 / 6 := by
      gcongr
      · exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      · linarith [pi_gt_three]

private theorem small_window {h : ℝ≥0} (hh : 0 < h) {b v : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ v) :
    kernel h⁻¹ 0 * (∫ t in Icc (-b) b, v * (exp (v * t) + exp (-v * t)) ∂gaussianReal 0 h) ≤
      1 / 3 * exp (v * b) := by
  let f := fun t : ℝ ↦ v * (exp (v * t) + exp (-v * t))
  change kernel h⁻¹ 0 * (∫ t in Icc (-b) b, f t ∂gaussianReal 0 h) ≤ _
  rw [← setIntegral_kernel_smul hh.ne' measurableSet_Icc, ← integral_const_mul]
  have hc : Continuous f := by unfold f; fun_prop
  have hk : Continuous (kernel h) := by
    rw [show kernel h = _ from funext (kernel_eq h)]
    fun_prop
  calc
    _ ≤ ∫ t in Icc (-b) b, 1 / 6 * f t := by
      simp only [smul_eq_mul]
      refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
        (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Icc fun t _ ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (kernel_mul_le hh t) (by unfold f; positivity)
    _ ≤ _ := by
      rw [integral_const_mul]
      unfold f
      linarith [integral_twosided_exp_le hb v]

/-- Integrating a two-sided exponential against the centered Gaussian costs
at most twice the one-sided moment, also at zero variance. -/
theorem integral_exp_abs_le (h : ℝ≥0) (a : ℝ) :
    ∫ t, exp (a * |t|) ∂gaussianReal 0 h ≤ 2 * exp ((h : ℝ) * a ^ 2 / 2) := by
  have hm (u : ℝ) : (∫ t, exp (u * t) ∂gaussianReal 0 h) = exp ((h : ℝ) * u ^ 2 / 2) := by
    change mgf id (gaussianReal 0 h) u = _
    simp only [mgf_id_gaussianReal, zero_mul, zero_add]
  have hx := integrable_exp_mul_gaussianReal (μ := 0) (v := h) a
  have hy := integrable_exp_mul_gaussianReal (μ := 0) (v := h) (-a)
  have hint : Integrable (fun t : ℝ ↦ exp (a * |t|)) (gaussianReal 0 h) :=
    integrable_exp_mul_abs (X := id) hx hy
  have hle := integral_mono hint (hx.add hy) (exp_abs_le_add a)
  simp only [Pi.add_apply] at hle
  rwa [integral_add hx hy, hm, hm, neg_sq, ← two_mul] at hle

private theorem large_window {h : ℝ≥0} (hh : 0 < h) (u z : ℝ) :
    kernel h⁻¹ 0 * (∫ t, (√(h : ℝ))⁻¹ * exp z * exp (u * |t|)
      ∂gaussianReal 0 h) ≤ exp (z + (h : ℝ) * u ^ 2 / 2) := by
  rw [integral_const_mul, kernel_inv_zero_eq_sqrt, sqrt_div (by positivity)]
  calc
    _ ≤ √(h : ℝ) / √(2 * π) *
        ((√(h : ℝ))⁻¹ * exp z * (2 * exp ((h : ℝ) * u ^ 2 / 2))) := by
      gcongr
      exact integral_exp_abs_le _ _
    _ = 2 / √(2 * π) * exp (z + (h : ℝ) * u ^ 2 / 2) := by
      rw [exp_add]
      field_simp
    _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le ((div_le_one (by positivity)).mpr
      (le_sqrt_of_sq_le (by linarith [pi_gt_three])))

private theorem window_exp_le {h : ℝ≥0} {T v u : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    exp (v * min T √(h : ℝ)) ≤ 2 * exp ((v - u) * T + (h : ℝ) * u ^ 2 / 2) := by
  have hh : exp (1 / 2) ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (-(1 / 2))) (exp_pos (1 / 2)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h1
    linarith
  have h2 : u * √(h : ℝ) ≤ (h : ℝ) * u ^ 2 / 2 + 1 / 2 := by
    have he : (u * √(h : ℝ)) ^ 2 = (h : ℝ) * u ^ 2 := by
      rw [mul_pow, sq_sqrt (by positivity), mul_comm]
    nlinarith [sq_nonneg (u * √(h : ℝ) - 1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (min_le_left T √(h : ℝ)) (sub_nonneg.mpr huv),
    mul_le_mul_of_nonneg_left (min_le_right T √(h : ℝ)) hu]

/-- A tilted Gaussian short-time estimate with an absolute prefactor, uniform in
the regularizer, the window length and the variance. -/
theorem integral_cauchyProfile_le_tilt {h : ℝ≥0} (hh : 0 < h)
    {ε T v u : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) (hu : 0 ≤ u) (huv : u ≤ v) :
    kernel h⁻¹ 0 * (∫ t in Icc (-T) T, cauchyProfile ε v t ∂gaussianReal 0 h) ≤
      5 / 3 * exp ((v - u) * T + (h : ℝ) * u ^ 2 / 2) := by
  let b := min T √(h : ℝ)
  let q := fun t : ℝ ↦ v * (exp (v * t) + exp (-v * t))
  let z := (v - u) * T
  let g := fun t : ℝ ↦ (√(h : ℝ))⁻¹ * exp z * exp (u * |t|)
  let ν := gaussianReal 0 h
  have hv := hu.trans huv
  have hb : 0 ≤ b := le_min hT (sqrt_nonneg _)
  have hq : IntegrableOn q (Icc (-b) b) ν :=
    Continuous.integrableOn_Icc (by unfold q; fun_prop)
  have hg : Integrable g ν :=
    (integrable_exp_mul_abs (X := id) (integrable_exp_mul_gaussianReal u)
      (integrable_exp_mul_gaussianReal (-u))).const_mul _
  have hmaj (t : ℝ) : (Icc (-T) T).indicator (cauchyProfile ε v) t ≤
      (Icc (-b) b).indicator q t + g t := by
    have hg0 : 0 ≤ g t := by unfold g; positivity
    by_cases ht : t ∈ Icc (-T) T
    · rw [indicator_of_mem ht]
      have htT := abs_le.mpr ht
      by_cases ht' : |t| ≤ √(h : ℝ)
      · rw [indicator_of_mem (abs_le.mp (le_min htT ht') : t ∈ Icc (-b) b)]
        exact (cauchyProfile_le hv ε t).trans ((mul_le_mul_of_nonneg_left
          (exp_abs_le_add v t) hv).trans (le_add_of_nonneg_right hg0))
      have ht0 : 0 < |t| := (sqrt_nonneg _).trans_lt (lt_of_not_ge ht')
      have hbt : t ∉ Icc (-b) b := fun h ↦ ht' ((abs_le.mpr h).trans (min_le_right _ _))
      rw [indicator_of_notMem hbt, zero_add]
      have hi : ‖((ε : ℂ) - Complex.I * t)⁻¹‖ ≤ (√(h : ℝ))⁻¹ :=
        (norm_inv_cauchyDenominator_le_abs_time ε (abs_pos.mp ht0)).trans
          (inv_anti₀ (by positivity) (le_of_not_ge ht'))
      have he : exp (v * |t|) - 1 ≤ exp z * exp (u * |t|) := by
        refine (sub_le_self _ zero_le_one).trans ?_
        rw [← exp_add, exp_le_exp]
        unfold z
        linarith [mul_le_mul_of_nonneg_left htT (sub_nonneg.mpr huv)]
      unfold g
      rw [mul_assoc]
      exact mul_le_mul hi he (sub_nonneg.mpr (one_le_exp (by positivity))) (by positivity)
    rw [indicator_of_notMem ht]
    exact add_nonneg (indicator_nonneg (by intro _ _; unfold q; positivity) _) hg0
  have hf : Integrable ((Icc (-T) T).indicator (cauchyProfile ε v)) ν :=
    (continuous_cauchyProfile hε v).integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hi := hq.integrable_indicator measurableSet_Icc
  have hi' := integral_mono hf (hi.add hg) hmaj
  simp only [Pi.add_apply] at hi'
  rw [integral_indicator measurableSet_Icc, integral_add hi hg,
    integral_indicator measurableSet_Icc] at hi'
  refine (mul_le_mul_of_nonneg_left hi' (kernel_nonneg _ _)).trans ?_
  rw [mul_add]
  have hs : kernel h⁻¹ 0 * (∫ t in Icc (-b) b, q t ∂ν) ≤
      2 / 3 * exp (z + (h : ℝ) * u ^ 2 / 2) := by
    have he := window_exp_le (h := h) (T := T) hu huv
    unfold q ν z b
    linarith [small_window hh hb hv]
  have hl : kernel h⁻¹ 0 * (∫ t, g t ∂ν) ≤ exp (z + (h : ℝ) * u ^ 2 / 2) :=
    large_window hh u z
  change _ ≤ 5 / 3 * exp (z + (h : ℝ) * u ^ 2 / 2)
  linarith

end GaussianFilter
