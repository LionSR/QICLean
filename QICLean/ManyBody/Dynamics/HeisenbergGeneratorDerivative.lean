/-
Copyright (c) 2027 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import QICLean.Analysis.Exponential.DuhamelDerivative
import QICLean.Analysis.Exponential.MatrixFilter
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Heisenberg evolution as a function of its generator

For a path `s ↦ H(s)` of generators and a path `s ↦ A(s)` of operators, the evolution for a fixed
time `t` satisfies
`d/ds e^{itH} A e^{-itH} = τ_t(A') + ∫₀¹ τ_{ut}(it [H', τ_{(1-u)t}(A)]) du`.

## Main results

* `NormedSpace.hasDerivWithinAt_exp` — the derivative of the exponential along a path.
* `ManyBody.hasDerivWithinAt_heisenbergEvolution_generator`.

## References

* Bachmann, De Roeck and Fraas, arXiv:1705.02838, eq. `diff of I`, where the formula is used under
  the integral that defines the inverse of the commutator with `H`.
-/

public section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

/-- **The derivative of the exponential along a path**: `∫₀¹ e^{uN} N' e^{(1-u)N} du`. -/
theorem NormedSpace.hasDerivWithinAt_exp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {N : ℝ → 𝔸} {N' : 𝔸} {I : Set ℝ} {s : ℝ} (hN : HasDerivWithinAt N N' I s) :
    HasDerivWithinAt (fun s ↦ exp (N s))
      (∫ u in (0 : ℝ)..1, exp (u • N s) * N' * exp ((1 - u) • N s)) I s := by
  have hd : HasFDerivAt (exp : 𝔸 → 𝔸) (fderiv ℝ exp (N s)) (N s) :=
    (exp_analytic (𝕂 := ℝ) (N s)).differentiableAt.hasFDerivAt
  refine (hd.comp_hasDerivWithinAt s hN).congr_deriv ?_
  have h1 := NormedSpace.hasDerivAt_exp_add_smul (N s) N' 0
  have h2 : HasDerivAt (fun t : ℝ ↦ N s + t • N') N' 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const N').const_add (N s)).congr_deriv (one_smul ℝ N')
  have h3 : HasDerivAt (fun t : ℝ ↦ exp (N s + t • N')) (fderiv ℝ exp (N s) N') 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hd) h2
  simpa using h3.unique h1

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The derivative of the evolution in the generator.** -/
theorem hasDerivWithinAt_heisenbergEvolution_generator {H A : ℝ → Matrix n n ℂ}
    {H' A' : Matrix n n ℂ} {I : Set ℝ} {s : ℝ} (hH : HasDerivWithinAt H H' I s)
    (hA : HasDerivWithinAt A A' I s) (t : ℝ) :
    HasDerivWithinAt (fun s ↦ heisenbergEvolution (H s) t (A s))
      (heisenbergEvolution (H s) t A' + ∫ u in (0 : ℝ)..1,
        heisenbergEvolution (H s) (u * t) (((t : ℂ) * Complex.I) •
          (H' * heisenbergEvolution (H s) ((1 - u) * t) (A s) -
            heisenbergEvolution (H s) ((1 - u) * t) (A s) * H'))) I s := by
  set U := hermitianUnitaryPath (H s) with hU
  have hexp (a : ℝ) : HasDerivWithinAt (fun s ↦ hermitianUnitaryPath (H s) a)
      (∫ u in (0 : ℝ)..1, U (u * a) * ((a : ℂ) * Complex.I) • H' * U ((1 - u) * a)) I s := by
    have h := NormedSpace.hasDerivWithinAt_exp ((hH.const_smul Complex.I).const_smul a)
    refine h.congr_deriv (intervalIntegral.integral_congr fun u _ ↦ ?_)
    simp only [hU, hermitianUnitaryPath, Pi.smul_apply, smul_smul, ← Complex.coe_smul,
      Complex.ofReal_mul, mul_assoc]
  have hcont : Continuous U := by
    let _ : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
    exact NormedSpace.exp_continuous.comp (by fun_prop)
  have h := ((hexp t).mul hA).mul (hexp (-t))
  refine h.congr_deriv ?_
  have hsub : ∫ u in (0 : ℝ)..1, U (u * -t) * (((-t : ℝ) : ℂ) * Complex.I) • H' *
      U ((1 - u) * -t) = ∫ u in (0 : ℝ)..1, U (-((1 - u) * t)) *
        (-((t : ℂ) * Complex.I)) • H' * U (-(u * t)) := by
    have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun u : ℝ ↦ U (u * -t) * (((-t : ℝ) : ℂ) * Complex.I) • H' * U ((1 - u) * -t)) 1
    simp only [sub_self, sub_zero] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [sub_sub_cancel, Complex.ofReal_neg, neg_mul, mul_neg]
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ U (u * t) * ((t : ℂ) * Complex.I) • H' *
      U ((1 - u) * t)) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ U (-((1 - u) * t)) * (-((t : ℂ) * Complex.I)) • H' *
      U (-(u * t))) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hL (B : Matrix n n ℂ) : (∫ u in (0 : ℝ)..1, U (u * t) * ((t : ℂ) * Complex.I) • H' *
      U ((1 - u) * t)) * B = ∫ u in (0 : ℝ)..1, U (u * t) * ((t : ℂ) * Complex.I) • H' *
      U ((1 - u) * t) * B := 
    (((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip B).intervalIntegral_comp_comm hi1).symm
  have hR (B : Matrix n n ℂ) : B * (∫ u in (0 : ℝ)..1, U (-((1 - u) * t)) *
      (-((t : ℂ) * Complex.I)) • H' * U (-(u * t))) = ∫ u in (0 : ℝ)..1, B * (U (-((1 - u) * t)) *
      (-((t : ℂ) * Complex.I)) • H' * U (-(u * t))) :=
    ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ) B).intervalIntegral_comp_comm hi2).symm
  change ((_ * A s + U t * A') * U (-t)) + (U t * A s) * _ = _
  rw [hsub, hR, add_mul, mul_assoc _ (A s), hL, add_right_comm,
    ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1), add_comm]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have h1 : U t = U (u * t) * U ((1 - u) * t) := by
    rw [hU, ← hermitianUnitaryPath_add]; congr 1; ring
  have h2 : U (-t) = U (-((1 - u) * t)) * U (-(u * t)) := by
    rw [hU, ← hermitianUnitaryPath_add]; congr 1; ring
  simp only [heisenbergEvolution, ← hU]
  generalize (1 - u) * t = r at h1 h2 ⊢
  simp only [neg_smul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_sub, mul_sub, sub_mul]
  rw [← sub_eq_add_neg]
  congr 2
  · rw [h2]; simp only [mul_assoc]
  · rw [h1]; simp only [mul_assoc]

end ManyBody
