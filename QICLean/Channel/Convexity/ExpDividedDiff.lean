/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar exponential divided differences

This file evaluates the first- and second-order scalar Duhamel integrals for complex exponentials
`x ↦ exp (i ξ x)` in terms of their first and second divided differences.

## Main definitions

* `Matrix.expDiv1`: the first divided difference of `x ↦ exp (i ξ x)`.
* `Matrix.expQuot0`, `Matrix.expQuot0Deriv`: the difference quotient `(exp (i ξ x) - 1) / x`
  extended continuously at `0`, together with its derivative.
* `Matrix.expDiv2`: the first divided difference of `expQuot0 ξ`, i.e., the second divided
  difference of `x ↦ exp (i ξ x)` at `(x, y, 0)`.

## Main results

* `Matrix.integral_exp_first`: exact evaluation of the first scalar Duhamel integral.
* `Matrix.hasDerivAt_expQuot0`, `Matrix.continuous_expDiv2`: differentiability of `expQuot0 ξ`
  and joint continuity of `expDiv2 ξ`.
* `Matrix.integral_exp_second_diag`: exact evaluation of the second scalar Duhamel double integral
  at `(x, y, 0)`.

## References

* F. Kraus, *Über konvexe Matrixfunktionen*, Math. Z. 41 (1936), 18–42.
* R. Bhatia, *Matrix Analysis*, Springer (1997), Chapter V.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Real Set Topology

namespace Matrix

section ScalarExpDividedDiff

/-- First divided difference of `x ↦ exp (i ξ x)`. -/
noncomputable def expDiv1 (ξ x y : ℝ) : ℂ :=
  if x = y then Complex.I * ξ * Complex.exp (Complex.I * (ξ * x))
  else (Complex.exp (Complex.I * (ξ * x)) - Complex.exp (Complex.I * (ξ * y))) / (x - y : ℂ)

/-- The derivative of a complex exponential with a real argument scaled by a complex constant. -/
theorem hasDerivAt_exp_mul_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ))) (Complex.exp (c * x) * c) x := by
  let h : ℝ → ℂ := fun y => c * (y : ℂ)
  have hh : HasDerivAt h c x := by
    simpa only [h, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  exact (Complex.hasDerivAt_exp (h x)).comp (h := h) x hh

/-- Evaluation of the first scalar Duhamel integral for complex exponentials. -/
theorem integral_exp_first (ξ x y : ℝ) :
    (Complex.I * ξ) * ∫ s in (0 : ℝ)..1,
      Complex.exp (Complex.I * (s * ξ * x)) * Complex.exp (Complex.I * ((1 - s) * ξ * y)) =
      expDiv1 ξ x y := by
  by_cases hxy : x = y
  · subst hxy
    simp only [expDiv1, ↓reduceIte]
    have hfun : ∀ s : ℝ,
        Complex.exp (Complex.I * (s * ξ * x)) * Complex.exp (Complex.I * ((1 - s) * ξ * x)) =
        Complex.exp (Complex.I * (ξ * x)) := by
      intro s; rw [← Complex.exp_add]; apply congrArg Complex.exp; ring
    simp_rw [hfun, intervalIntegral.integral_const]
    simp
  · by_cases hξ : ξ = 0
    · subst hξ; simp [expDiv1, hxy]
    · simp only [expDiv1, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hxy)]
      let c : ℂ := Complex.I * ξ * ((x - y : ℝ) : ℂ)
      have hc : c ≠ 0 :=
        mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ))
          (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hxy))
      have hfun : ∀ s : ℝ,
          Complex.exp (Complex.I * (s * ξ * x)) * Complex.exp (Complex.I * ((1 - s) * ξ * y)) =
          Complex.exp (Complex.I * (ξ * y)) * Complex.exp (c * s) := by
        intro s
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; simp only [c]; push_cast; ring
      simp_rw [hfun, intervalIntegral.integral_const_mul]
      have hftc : ∫ s in (0 : ℝ)..1, Complex.exp (c * s) = (Complex.exp c - 1) / c := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun u : ℝ ↦ Complex.exp (c * u) / c) (Complex.exp (c * s)) s := by
          intro s _
          have h2 := hasDerivAt_exp_mul_ofReal c s
          have h3 := h2.div_const c
          rwa [mul_div_cancel_right₀ _ hc] at h3
        have hi : IntervalIntegrable (fun s : ℝ ↦ Complex.exp (c * s)) volume 0 1 :=
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
        simp [sub_div]
      rw [hftc]
      have hexp : Complex.exp (Complex.I * (ξ * y)) * Complex.exp c =
          Complex.exp (Complex.I * (ξ * x)) := by
        rw [← Complex.exp_add]; apply congrArg Complex.exp; simp only [c, Complex.ofReal_sub]; ring
      rw [← mul_div_assoc, mul_sub, mul_one, hexp]
      simp only [c]
      have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
      have hxyc : ((x : ℂ) - (y : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxy)
      push_cast
      field_simp [Complex.I_ne_zero, hξc, hxyc]

/-- Difference quotient `(exp (i ξ x) - 1) / x` extended by `i ξ` at `0`. -/
noncomputable def expQuot0 (ξ x : ℝ) : ℂ :=
  if x = 0 then Complex.I * ξ else (Complex.exp (Complex.I * (ξ * x)) - 1) / (x : ℂ)

/-- Derivative of `expQuot0 ξ`. -/
noncomputable def expQuot0Deriv (ξ x : ℝ) : ℂ :=
  if x = 0 then (Complex.I * ξ) ^ 2 / 2
  else (Complex.I * ξ * (x : ℂ) * Complex.exp (Complex.I * (ξ * x)) -
      (Complex.exp (Complex.I * (ξ * x)) - 1)) / ((x : ℂ) ^ 2)

/-- First divided difference of `expQuot0 ξ`, i.e., second divided difference of `exp (i ξ ·)`
at `(x, y, 0)`. -/
noncomputable def expDiv2 (ξ x y : ℝ) : ℂ :=
  if x = y then expQuot0Deriv ξ x else (expQuot0 ξ x - expQuot0 ξ y) / (x - y : ℂ)

private theorem expQuot0_eq_integral (ξ z : ℝ) :
    expQuot0 ξ z = (Complex.I * ξ) * ∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * (u * ξ * z)) := by
  have h := integral_exp_first ξ z 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  rw [h, expDiv1, expQuot0]
  split_ifs with hz
  · subst hz; simp
  · simp

private theorem hasDerivAt_expQuot0_integral (ξ x : ℝ) :
    HasDerivAt (expQuot0 ξ)
      ((Complex.I * ξ) ^ 2 * ∫ u in (0 : ℝ)..1,
        (u : ℂ) * Complex.exp (Complex.I * (u * ξ * x))) x := by
  have heq : expQuot0 ξ = fun z : ℝ ↦
      (Complex.I * ξ) * ∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * (u * ξ * z)) :=
    funext (expQuot0_eq_integral ξ)
  rw [heq]
  have hd_int : HasDerivAt (fun z : ℝ ↦ ∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * (u * ξ * z)))
      (∫ u in (0 : ℝ)..1, (Complex.I * u * ξ) * Complex.exp (Complex.I * (u * ξ * x))) x := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
      (x₀ := x) (s := Metric.ball x 1)
      (F := fun (z : ℝ) (u : ℝ) ↦ Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (z : ℂ))))
      (F' := fun (z : ℝ) (u : ℝ) ↦ (Complex.I * (u : ℂ) * (ξ : ℂ)) *
        Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (z : ℂ))))
      (bound := fun _ ↦ |ξ|)
      (Metric.ball_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall fun z ↦
        (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
    · exact (Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun u : ℝ ↦
        (Complex.I * (u : ℂ) * (ξ : ℂ)) *
          Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (x : ℂ)))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun u hu z _ ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hnorm : ‖Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (z : ℂ)))‖ = 1 := by
        rw [show Complex.I * ((u : ℂ) * (ξ : ℂ) * (z : ℂ)) = ((u * ξ * z : ℝ) : ℂ) * Complex.I
          by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hnorm, mul_one, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hu.1.le, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg ξ) hu.2
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun u _ z _ ↦ ?_
      let c : ℂ := Complex.I * (u : ℂ) * (ξ : ℂ)
      have harg (y : ℝ) : c * y = Complex.I * ((u : ℂ) * (ξ : ℂ) * (y : ℂ)) := by
        simp only [c, mul_assoc]
      have hEq : (fun y : ℝ => Complex.exp (c * y)) =
          fun y : ℝ => Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (y : ℂ))) :=
        funext fun y => congrArg Complex.exp (harg y)
      have hD := hasDerivAt_exp_mul_ofReal c z
      rw [hEq] at hD
      exact hD.congr_deriv (by rw [harg, mul_comm])
  convert hd_int.const_mul (Complex.I * (ξ : ℂ)) using 1
  have hpull : ∫ u in (0 : ℝ)..1,
      Complex.I * (u : ℂ) * (ξ : ℂ) * Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (x : ℂ))) =
      (Complex.I * (ξ : ℂ)) * ∫ u in (0 : ℝ)..1,
        (u : ℂ) * Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (x : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hpull]; ring

private theorem expQuot0Deriv_eq_integral (ξ x : ℝ) :
    expQuot0Deriv ξ x = (Complex.I * ξ) ^ 2 * ∫ u in (0 : ℝ)..1,
      (u : ℂ) * Complex.exp (Complex.I * (u * ξ * x)) := by
  by_cases hx : x = 0
  · subst hx
    simp only [expQuot0Deriv, ↓reduceIte, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hid : ∫ u in (0 : ℝ)..1, u = 1 / 2 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) s s := fun s _ ↦ by
        simpa using ((hasDerivAt_pow 2 s).div_const 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
      norm_num
    rw [intervalIntegral.integral_ofReal, hid]
    push_cast; ring
  · by_cases hξ : ξ = 0
    · subst hξ; simp [expQuot0Deriv, hx]
    · simp only [expQuot0Deriv, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hx)]
      let c : ℂ := Complex.I * (ξ : ℂ) * (x : ℂ)
      have hc : c ≠ 0 := mul_ne_zero
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ))
        (Complex.ofReal_ne_zero.mpr hx)
      have hftc : ∫ u in (0 : ℝ)..1, (u : ℂ) * Complex.exp (c * u) =
          (c * Complex.exp c - (Complex.exp c - 1)) / c ^ 2 := by
        have hd_ant : ∀ u ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ ((c * s - 1) * Complex.exp (c * s)) / c ^ 2)
              ((u : ℂ) * Complex.exp (c * u)) u := by
          intro u _
          have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ) - 1) c u := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c).sub_const 1
          have hexp := hasDerivAt_exp_mul_ofReal c u
          have hmul := (hlin.mul hexp).div_const (c ^ 2)
          convert hmul using 1
          field_simp [hc]; ring
        have hi : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) * Complex.exp (c * u)) volume 0 1 :=
          (Complex.continuous_ofReal.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ant hi]
        simp [sub_div]; ring
      have hrew : ∫ u in (0 : ℝ)..1,
          (u : ℂ) * Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (x : ℂ))) =
          ∫ u in (0 : ℝ)..1, (u : ℂ) * Complex.exp (c * u) := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        simp only [c]; ring_nf
      rw [hrew, hftc]
      simp only [c]
      have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
      have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      field_simp [Complex.I_ne_zero, hξc, hxc]

/-- `expQuot0 ξ` has derivative `expQuot0Deriv ξ x` at every `x : ℝ`. -/
theorem hasDerivAt_expQuot0 (ξ x : ℝ) : HasDerivAt (expQuot0 ξ) (expQuot0Deriv ξ x) x := by
  rw [expQuot0Deriv_eq_integral]
  exact hasDerivAt_expQuot0_integral ξ x

/-- Uniform norm bound `‖expQuot0 ξ x‖ ≤ |ξ|`. -/
theorem norm_expQuot0_le (ξ x : ℝ) : ‖expQuot0 ξ x‖ ≤ |ξ| := by
  rw [expQuot0_eq_integral, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have hint : ‖∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * (u * ξ * x))‖ ≤ 1 * |1 - (0 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ ?_
    rw [show Complex.I * ((u : ℂ) * (ξ : ℂ) * (x : ℂ)) = ((u * ξ * x : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h1 : (1 : ℝ) * |1 - (0 : ℝ)| = 1 := by norm_num
  rw [h1] at hint
  exact mul_le_of_le_one_right (abs_nonneg ξ) hint

/-- Uniform norm bound `‖expQuot0Deriv ξ x‖ ≤ ξ ^ 2`. -/
theorem norm_expQuot0Deriv_le (ξ x : ℝ) : ‖expQuot0Deriv ξ x‖ ≤ ξ ^ 2 := by
  rw [expQuot0Deriv_eq_integral, norm_mul]
  have hpref : ‖(Complex.I * (ξ : ℂ)) ^ 2‖ = ξ ^ 2 := by simp [Complex.norm_real]
  rw [hpref]
  have hint : ‖∫ u in (0 : ℝ)..1, (u : ℂ) * Complex.exp (Complex.I * (u * ξ * x))‖ ≤
      1 * |1 - (0 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le,
      show Complex.I * ((u : ℂ) * (ξ : ℂ) * (x : ℂ)) = ((u * ξ * x : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hu.2
  have h1 : (1 : ℝ) * |1 - (0 : ℝ)| = 1 := by norm_num
  rw [h1] at hint
  exact mul_le_of_le_one_right (sq_nonneg ξ) hint

/-- `expDiv2 ξ` is jointly continuous on `ℝ × ℝ`. -/
theorem continuous_expDiv2 (ξ : ℝ) : Continuous (fun p : ℝ × ℝ ↦ expDiv2 ξ p.1 p.2) := by
  have hcont_deriv : Continuous (expQuot0Deriv ξ) := by
    have heq : expQuot0Deriv ξ = fun x : ℝ ↦ (Complex.I * ξ) ^ 2 * ∫ u in (0 : ℝ)..1,
        (u : ℂ) * Complex.exp (Complex.I * (u * ξ * x)) := funext (expQuot0Deriv_eq_integral ξ)
    rw [heq]
    have hc : Continuous (Function.uncurry fun x u : ℝ ↦
        (u : ℂ) * Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (x : ℂ)))) := by
      change Continuous (fun p : ℝ × ℝ ↦
        (p.2 : ℂ) * Complex.exp (Complex.I * ((p.2 : ℂ) * (ξ : ℂ) * (p.1 : ℂ))))
      fun_prop
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1)
  have hrep : ∀ p : ℝ × ℝ, expDiv2 ξ p.1 p.2 =
      ∫ t in (0 : ℝ)..1, expQuot0Deriv ξ (t * p.1 + (1 - t) * p.2) := by
    intro ⟨x, y⟩
    by_cases hxy : x = y
    · subst hxy
      simp only [expDiv2, ↓reduceIte]
      have hconst : ∀ t : ℝ, t * x + (1 - t) * x = x := fun t ↦ by ring
      simp_rw [hconst, intervalIntegral.integral_const]
      simp
    · simp only [expDiv2, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hxy)]
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ expQuot0 ξ (u * x + (1 - u) * y))
            (((x - y : ℝ) : ℂ) * expQuot0Deriv ξ (t * x + (1 - t) * y)) t := by
        intro t _
        have hlin : HasDerivAt (fun u : ℝ ↦ u * x + (1 - u) * y) (x - y) t := by
          have h1 : HasDerivAt (fun u : ℝ ↦ u * x) x t := by
            simpa using (hasDerivAt_id t).mul_const x
          have h2 : HasDerivAt (fun u : ℝ ↦ (1 - u) * y) (-y) t := by
            simpa using ((hasDerivAt_id t).const_sub 1).mul_const y
          exact (h1.add h2).congr_deriv (sub_eq_add_neg x y).symm
        have hc := (hasDerivAt_expQuot0 ξ (t * x + (1 - t) * y)).scomp
          (h := fun u : ℝ => u * x + (1 - u) * y) t hlin
        simpa [Function.comp_def, Complex.real_smul] using hc
      have hint : IntervalIntegrable (fun t : ℝ ↦
          ((x - y : ℝ) : ℂ) * expQuot0Deriv ξ (t * x + (1 - t) * y)) volume 0 1 :=
        (continuous_const.mul (hcont_deriv.comp (by fun_prop))).intervalIntegrable 0 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [intervalIntegral.integral_const_mul] at hftc
      have h1 : (1 : ℝ) * x + (1 - 1) * y = x := by ring
      have h0 : (0 : ℝ) * x + (1 - 0) * y = y := by ring
      rw [h1, h0] at hftc
      have hne : ((x : ℂ) - (y : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxy)
      push_cast at hftc
      exact (div_eq_iff hne).mpr (by rw [mul_comm]; exact hftc.symm)
  simp_rw [hrep]
  have hc : Continuous (Function.uncurry fun (p : ℝ × ℝ) (t : ℝ) ↦
      expQuot0Deriv ξ (t * p.1 + (1 - t) * p.2)) :=
    hcont_deriv.comp (by fun_prop)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1

/-- Evaluation of the second scalar Duhamel double integral at `(x, y, 0)`. -/
theorem integral_exp_second_diag (ξ x y : ℝ) :
    (Complex.I * ξ) ^ 2 * ∫ s in (0 : ℝ)..1,
      (s : ℂ) * ((∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * (u * (s * ξ) * x))) *
        Complex.exp (Complex.I * ((1 - s) * ξ * y))) = expDiv2 ξ x y := by
  let L : ℝ × ℝ → ℂ := fun p ↦ (Complex.I * ξ) ^ 2 * ∫ s in (0 : ℝ)..1,
    (s : ℂ) * ((∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * (u * (s * ξ) * p.1))) *
      Complex.exp (Complex.I * ((1 - s) * ξ * p.2)))
  change L (x, y) = expDiv2 ξ x y
  have hgen : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → a ≠ b → L (a, b) = expDiv2 ξ a b := by
    intro a b ha hb hab
    by_cases hξ : ξ = 0
    · subst hξ; simp [L, expDiv2, expQuot0, ha, hb, hab]
    · have hinner : ∀ s : ℝ,
          (Complex.I * (ξ : ℂ)) * ((s : ℂ) * ∫ u in (0 : ℝ)..1,
            Complex.exp (Complex.I * ((u : ℂ) * ((s : ℂ) * (ξ : ℂ)) * (a : ℂ)))) =
          (Complex.exp (Complex.I * ((s : ℂ) * (ξ : ℂ) * (a : ℂ))) - 1) / (a : ℂ) := by
        intro s
        have h := expQuot0_eq_integral (s * ξ) a
        rw [expQuot0, ite_eq_right_iff.mpr (fun heq ↦ absurd heq ha)] at h
        have hrew : (Complex.I * (ξ : ℂ)) * ((s : ℂ) * ∫ u in (0 : ℝ)..1,
            Complex.exp (Complex.I * ((u : ℂ) * ((s : ℂ) * (ξ : ℂ)) * (a : ℂ)))) =
            (Complex.I * ((s * ξ : ℝ) : ℂ)) * ∫ u in (0 : ℝ)..1,
              Complex.exp (Complex.I * ((u : ℂ) * ((s * ξ : ℝ) : ℂ) * (a : ℂ))) := by
          push_cast; rw [← mul_assoc]; congr 1
          ring
        rw [hrew, ← h]; push_cast; ring
      have hL : L (a, b) = ((a : ℂ))⁻¹ *
          (((Complex.I * (ξ : ℂ)) * ∫ s in (0 : ℝ)..1,
            Complex.exp (Complex.I * ((s : ℂ) * (ξ : ℂ) * (a : ℂ))) *
              Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ)))) -
          ((Complex.I * (ξ : ℂ)) * ∫ s in (0 : ℝ)..1,
            Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ))))) := by
        simp only [L]
        rw [sq, mul_assoc, ← intervalIntegral.integral_const_mul]
        have hrew : ∀ s : ℝ,
            (Complex.I * (ξ : ℂ)) * ((s : ℂ) * ((∫ u in (0 : ℝ)..1,
              Complex.exp (Complex.I * ((u : ℂ) * ((s : ℂ) * (ξ : ℂ)) * (a : ℂ)))) *
              Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ))))) =
            ((a : ℂ))⁻¹ * (Complex.exp (Complex.I * ((s : ℂ) * (ξ : ℂ) * (a : ℂ))) *
              Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ))) -
              Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ)))) := by
          intro s
          have h1 := hinner s
          calc _ = ((Complex.I * (ξ : ℂ)) * ((s : ℂ) * ∫ u in (0 : ℝ)..1,
                Complex.exp (Complex.I * ((u : ℂ) * ((s : ℂ) * (ξ : ℂ)) * (a : ℂ))))) *
                Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ))) := by ring
            _ = ((Complex.exp (Complex.I * ((s : ℂ) * (ξ : ℂ) * (a : ℂ))) - 1) / (a : ℂ)) *
                Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ))) := by rw [h1]
            _ = _ := by ring
        simp_rw [hrew, intervalIntegral.integral_const_mul]
        have hi1 : IntervalIntegrable (fun s : ℝ ↦
            Complex.exp (Complex.I * ((s : ℂ) * (ξ : ℂ) * (a : ℂ))) *
              Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ)))) volume 0 1 :=
          (by fun_prop : Continuous _).intervalIntegrable 0 1
        have hi2 : IntervalIntegrable (fun s : ℝ ↦
            Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ)))) volume 0 1 :=
          (by fun_prop : Continuous _).intervalIntegrable 0 1
        rw [intervalIntegral.integral_sub hi1 hi2]
        ring
      rw [hL]
      have hfirst := integral_exp_first ξ a b
      rw [expDiv1, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hab)] at hfirst
      have hsecond : (Complex.I * (ξ : ℂ)) * ∫ s in (0 : ℝ)..1,
          Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (b : ℂ))) =
          (Complex.exp (Complex.I * ((ξ : ℂ) * (b : ℂ))) - 1) / (b : ℂ) := by
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun u : ℝ ↦ Complex.exp (Complex.I * ((u : ℂ) * (ξ : ℂ) * (b : ℂ)))) (1 : ℝ)
          (a := 0) (b := 1)
        simp only [sub_zero, sub_self, Complex.ofReal_sub, Complex.ofReal_one] at hsub
        rw [hsub]
        have hb0 := expQuot0_eq_integral ξ b
        rw [expQuot0, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hb)] at hb0
        exact hb0.symm
      rw [hfirst, hsecond]
      simp only [expDiv2, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hab),
        expQuot0, ite_eq_right_iff.mpr (fun heq ↦ absurd heq ha),
        ite_eq_right_iff.mpr (fun heq ↦ absurd heq hb)]
      have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
      have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
      have habc : ((a : ℂ) - (b : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
      field_simp [hac, hbc, habc]
      ring
  have hcont_L : Continuous L := by
    let innerInt : ℝ × ℝ → ℂ := fun p ↦
      ∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * ((u : ℂ) * ((p.2 : ℂ) * (ξ : ℂ)) * (p.1 : ℂ)))
    have hcont_inner : Continuous innerInt := by
      have hc_u : Continuous (Function.uncurry fun (p : ℝ × ℝ) (u : ℝ) ↦
          Complex.exp (Complex.I * ((u : ℂ) * ((p.2 : ℂ) * (ξ : ℂ)) * (p.1 : ℂ)))) := by
        refine Complex.continuous_exp.comp (continuous_const.mul
          (((Complex.continuous_ofReal.comp continuous_snd).mul
            ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
              continuous_const)).mul
            (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst))))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hc_u 0 1
    have hc_s : Continuous (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) ↦
        (s : ℂ) * (innerInt (p.1, s) *
          Complex.exp (Complex.I * ((1 - (s : ℂ)) * (ξ : ℂ) * (p.2 : ℂ))))) := by
      have h1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ innerInt (q.1.1, q.2)) :=
        hcont_inner.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      have h2 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
          Complex.exp (Complex.I * ((1 - (q.2 : ℂ)) * (ξ : ℂ) * (q.1.2 : ℂ)))) :=
        Complex.continuous_exp.comp (continuous_const.mul
          (((continuous_const.sub (Complex.continuous_ofReal.comp continuous_snd)).mul
            continuous_const).mul
            (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst))))
      exact (Complex.continuous_ofReal.comp continuous_snd).mul (h1.mul h2)
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hc_s 0 1)
  let seq : ℕ → ℝ × ℝ := fun k ↦ (x + ((k : ℝ) + 1)⁻¹, y + 2 * ((k : ℝ) + 1)⁻¹)
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hseq_lim : Tendsto seq atTop (𝓝 (x, y)) :=
    (by simpa using tendsto_const_nhds.add hinv : Tendsto (fun k : ℕ ↦ x + ((k : ℝ) + 1)⁻¹)
      atTop (𝓝 x)).prodMk_nhds
      (by simpa using tendsto_const_nhds.add (hinv.const_mul 2))
  have hev : ∀ᶠ (k : ℕ) in atTop, L (seq k) = expDiv2 ξ (seq k).1 (seq k).2 := by
    have hne1 : ∀ᶠ (k : ℕ) in atTop, x + ((k : ℝ) + 1)⁻¹ ≠ 0 := by
      by_cases hx : x = 0
      · subst hx; exact Filter.Eventually.of_forall fun k ↦ by positivity
      · exact (tendsto_const_nhds.add hinv).eventually_ne (by simpa using hx)
    have hne2 : ∀ᶠ (k : ℕ) in atTop, y + 2 * ((k : ℝ) + 1)⁻¹ ≠ 0 := by
      by_cases hy : y = 0
      · subst hy; exact Filter.Eventually.of_forall fun k ↦ by positivity
      · exact (tendsto_const_nhds.add (hinv.const_mul 2)).eventually_ne (by simpa using hy)
    have hne3 : ∀ᶠ (k : ℕ) in atTop, x + ((k : ℝ) + 1)⁻¹ ≠ y + 2 * ((k : ℝ) + 1)⁻¹ := by
      by_cases hxy : x = y
      · subst hxy
        refine Filter.Eventually.of_forall fun k heq ↦ ?_
        have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        linarith
      · have hdiff : Tendsto (fun k : ℕ ↦ (x + ((k : ℝ) + 1)⁻¹) - (y + 2 * ((k : ℝ) + 1)⁻¹))
            atTop (𝓝 (x - y)) := by
          simpa using (tendsto_const_nhds.add hinv).sub (tendsto_const_nhds.add (hinv.const_mul 2))
        filter_upwards [hdiff.eventually_ne (sub_ne_zero.mpr hxy)] with k hk heq
        exact hk (sub_eq_zero.mpr heq)
    filter_upwards [hne1, hne2, hne3] with k h1 h2 h3
    exact hgen _ _ h1 h2 h3
  have hlim1 : Tendsto (fun k ↦ L (seq k)) atTop (𝓝 (L (x, y))) :=
    (hcont_L.tendsto (x, y)).comp hseq_lim
  have hlim2 : Tendsto (fun k ↦ expDiv2 ξ (seq k).1 (seq k).2) atTop (𝓝 (expDiv2 ξ x y)) :=
    ((continuous_expDiv2 ξ).tendsto (x, y)).comp hseq_lim
  exact tendsto_nhds_unique hlim1 (hlim2.congr' (hev.mono fun _ h ↦ h.symm))

end ScalarExpDividedDiff

end Matrix
