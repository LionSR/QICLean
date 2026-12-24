/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The derivative of the exponential along a line

In a real Banach algebra, Duhamel's formula
`e^y - e^x = ∫₀¹ e^{τ y} (y - x) e^{(1 - τ) x} dτ` gives the derivative of `s ↦ e^{x + s w}` when
`x` and `w` need not commute.

## Main results

* `NormedSpace.exp_sub_exp_eq_integral`: Duhamel's formula.
* `NormedSpace.hasDerivAt_exp_add_smul`: the derivative along a line.
-/

@[expose] public section

open MeasureTheory intervalIntegral

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

private theorem continuous_exp_real : Continuous (exp : 𝔸 → 𝔸) :=
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  exp_continuous

/-- **Duhamel's formula** `e^y - e^x = ∫₀¹ e^{τ y} (y - x) e^{(1 - τ) x} dτ`. -/
theorem exp_sub_exp_eq_integral (x y : 𝔸) :
    exp y - exp x = ∫ τ in (0 : ℝ)..1, exp (τ • y) * (y - x) * exp ((1 - τ) • x) := by
  have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ ↦ exp (τ • y) * exp ((1 - τ) • x))
      (exp (τ • y) * (y - x) * exp ((1 - τ) • x)) τ := fun τ ↦ by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) y τ
    have h2 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) x (1 - τ)).scomp τ
      ((hasDerivAt_id τ).const_sub 1)
    refine (h1.mul h2).congr_deriv ?_
    simp only [Function.comp_apply, neg_smul, one_smul]
    noncomm_ring
  have hc : Continuous fun τ : ℝ ↦ exp (τ • y) * (y - x) * exp ((1 - τ) • x) :=
    ((continuous_exp_real.comp (by fun_prop)).mul continuous_const).mul
      (continuous_exp_real.comp (by fun_prop))
  rw [integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ) (hc.intervalIntegrable _ _)]
  simp

/-- **The derivative of the exponential along a line**: at `s` the derivative of `e^{x + s w}` is
`∫₀¹ e^{τ (x + s w)} w e^{(1 - τ) (x + s w)} dτ`. -/
theorem hasDerivAt_exp_add_smul (x w : 𝔸) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (x + s • w))
      (∫ τ in (0 : ℝ)..1, exp (τ • (x + s • w)) * w * exp ((1 - τ) • (x + s • w))) s := by
  set F : ℝ → 𝔸 := fun t ↦
    ∫ τ in (0 : ℝ)..1, exp (τ • (x + t • w)) * w * exp ((1 - τ) • (x + s • w)) with hF
  have hFc : Continuous F := by
    refine continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact ((continuous_exp_real.comp (by fun_prop)).mul continuous_const).mul
      (continuous_exp_real.comp (by fun_prop))
  have hdiff : ∀ t : ℝ, exp (x + t • w) - exp (x + s • w) = (t - s) • F t := fun t ↦ by
    rw [exp_sub_exp_eq_integral, hF, ← intervalIntegral.integral_smul]
    refine integral_congr fun τ _ ↦ ?_
    rw [add_sub_add_left_eq_sub, ← sub_smul, mul_smul_comm, smul_mul_assoc]
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((hFc.tendsto s).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_module, hdiff, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 ht), one_smul]

end NormedSpace
