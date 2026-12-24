/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import QICLean.Init.EmptyIndex

/-!
# The derivative of an exponential along a line and Gaussian bounds

The derivative of `t ↦ e^{M + tB}` is `∫₀¹ e^{s(M+tB)} B e^{(1-s)(M+tB)} ds`. Hence the second
derivative of `t ↦ Tr e^{M + tB}` at `t = 0` is `∫₀¹ Tr e^{sM} B e^{(1-s)M} B ds`, and a bound
`Tr e^{M + tB} ≤ Tr e^M · e^{ct²}` for all real `t` bounds this integral by `2c Tr e^M`.

## Main results

* `NormedSpace.hasDerivAt_exp_add_smul`
* `Matrix.hasDerivAt_trace_exp_add_smul`, `Matrix.hasDerivAt_trace_mul_exp_add_smul`
* `Matrix.integral_trace_le_of_trace_exp_le`
-/

@[expose] public section

open Filter Topology Matrix intervalIntegral

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The difference of two exponentials as an integral along the path `e^{sN} e^{(1-s)M}`. -/
theorem exp_sub_exp_eq_integral (M N : 𝔸) :
    exp N - exp M = ∫ s in (0 : ℝ)..1, exp (s • N) * (N - M) * exp ((1 - s) • M) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ exp (s • N) * exp ((1 - s) • M))
      (exp (s • N) * (N - M) * exp ((1 - s) • M)) s := fun s ↦ by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) N s
    have h2 : HasDerivAt (fun u : ℝ ↦ exp ((1 - u) • M)) (-(M * exp ((1 - s) • M))) s := by
      simpa only [Function.comp_def, neg_smul, one_smul] using
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) M (1 - s)).scomp s ((hasDerivAt_id' s).const_sub 1)
    refine (h1.mul h2).congr_deriv ?_
    rw [mul_sub, sub_mul, mul_neg, ← sub_eq_add_neg, mul_assoc (exp (s • N)) M]
  have hc : Continuous fun s : ℝ ↦ exp (s • N) * (N - M) * exp ((1 - s) • M) := by
    let _ : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    have hexp : Continuous (exp : 𝔸 → 𝔸) := exp_continuous
    fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) (hc.intervalIntegrable _ _)]
  simp

/-- The derivative of `t ↦ e^{M + tB}`. -/
theorem hasDerivAt_exp_add_smul (M B : 𝔸) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exp (M + t • B))
      (∫ s in (0 : ℝ)..1, exp (s • (M + t₀ • B)) * B * exp ((1 - s) • (M + t₀ • B))) t₀ := by
  let g : ℝ → 𝔸 := fun t ↦
    ∫ s in (0 : ℝ)..1, exp (s • (M + t • B)) * B * exp ((1 - s) • (M + t₀ • B))
  have hg : Continuous g := by
    let _ : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    have hexp : Continuous (exp : 𝔸 → 𝔸) := exp_continuous
    refine continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    simp only [Function.uncurry_def]
    fun_prop
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((hg.tendsto t₀).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
  rw [slope_def_module, exp_sub_exp_eq_integral, eq_inv_smul_iff₀ ht', ← integral_smul]
  refine integral_congr fun s _ ↦ ?_
  rw [add_sub_add_left_eq_sub, ← sub_smul, mul_smul_comm, smul_mul_assoc]

end NormedSpace

/-- The second-derivative test at a global maximum. -/
theorem HasDerivAt.nonpos_of_forall_le {f f' : ℝ → ℝ} {D x₀ : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hD : HasDerivAt f' D x₀) (hmax : ∀ t, f t ≤ f x₀) : D ≤ 0 := by
  have hdf : _root_.deriv f = f' := funext fun t ↦ (hf t).deriv
  have hloc : IsLocalMax f x₀ := .of_forall hmax
  by_contra! hpos
  have hmin : IsLocalMin f x₀ := isLocalMin_of_deriv_deriv_pos (by rwa [hdf, hD.deriv])
    hloc.deriv_eq_zero (hf x₀).continuousAt
  -- near `x₀` the function is constant
  have hconst : f =ᶠ[𝓝 x₀] fun _ ↦ f x₀ := by
    filter_upwards [hmin] with t ht using le_antisymm (hmax t) ht
  have hzero : f' =ᶠ[𝓝 x₀] fun _ ↦ 0 := by
    filter_upwards [hconst.eventuallyEq_nhds] with t ht
    rw [← (hf t).deriv, ht.deriv_eq, deriv_const]
  have h0 : D = 0 := by rw [← hD.deriv, hzero.deriv_eq, deriv_const]
  exact hpos.ne' h0

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem hasDerivAt_re_trace_mul {F : ℝ → Matrix n n ℂ} (C : Matrix n n ℂ) (M B) (t₀ : ℝ)
    (hF : F = fun t ↦ NormedSpace.exp (M + t • B)) :
    HasDerivAt (fun t : ℝ ↦ (C * F t).trace.re)
      (∫ s in (0 : ℝ)..1, (C * (NormedSpace.exp (s • (M + t₀ • B)) * B *
        NormedSpace.exp ((1 - s) • (M + t₀ • B)))).trace.re) t₀ := by
  subst hF
  open scoped Matrix.Norms.Operator in
  let L : Matrix n n ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (Complex.reLm ∘ₗ (traceLinearMap n ℝ ℂ) ∘ₗ LinearMap.mulLeft ℝ C)
  open scoped Matrix.Norms.Operator in
  have hc : Continuous fun s : ℝ ↦ NormedSpace.exp (s • (M + t₀ • B)) * B *
      NormedSpace.exp ((1 - s) • (M + t₀ • B)) := by
    have hexp : Continuous (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) :=
      NormedSpace.exp_continuous
    fun_prop
  open scoped Matrix.Norms.Operator in
  have h := (L.hasFDerivAt (x := NormedSpace.exp (M + t₀ • B))).comp_hasDerivAt t₀
    (NormedSpace.hasDerivAt_exp_add_smul M B t₀)
  open scoped Matrix.Norms.Operator in
  exact h.congr_deriv (L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 1)).symm

/-- The derivative of `t ↦ Tr C e^{M + tB}` at `t = 0`. -/
theorem hasDerivAt_trace_mul_exp_add_smul (C M B : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ ↦ (C * NormedSpace.exp (M + t • B)).trace.re)
      (∫ s in (0 : ℝ)..1, (C * (NormedSpace.exp (s • M) * B *
        NormedSpace.exp ((1 - s) • M))).trace.re) 0 := by
  simpa using hasDerivAt_re_trace_mul C M B 0 rfl

/-- The derivative of `t ↦ Tr e^{M + tB}` is `Tr B e^{M + tB}`. -/
theorem hasDerivAt_trace_exp_add_smul (M B : Matrix n n ℂ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (M + t • B)).trace.re)
      (B * NormedSpace.exp (M + t₀ • B)).trace.re t₀ := by
  have h := hasDerivAt_re_trace_mul 1 M B t₀ rfl
  simp only [Matrix.one_mul] at h
  refine h.congr_deriv ?_
  have hs : ∀ s : ℝ, (NormedSpace.exp (s • (M + t₀ • B)) * B *
      NormedSpace.exp ((1 - s) • (M + t₀ • B))).trace.re =
        (B * NormedSpace.exp (M + t₀ • B)).trace.re := fun s ↦ by
    have hcomm : Commute ((1 - s) • (M + t₀ • B)) (s • (M + t₀ • B)) :=
      ((Commute.refl _).smul_left _).smul_right _
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← exp_add_of_commute _ _ hcomm, ← add_smul,
      sub_add_cancel, one_smul, trace_mul_comm]
  simp only [hs, integral_const, sub_zero, one_smul]

/-- **The second order of a Gaussian bound.** If `Tr e^{M + tB} ≤ Tr e^M · e^{ct²}` for all real
`t`, then `∫₀¹ Tr B e^{sM} B e^{(1-s)M} ds ≤ 2c Tr e^M` (arXiv:2204.12896, the comparison of the
second derivatives in the proof of Lemma `lem IRB Duhamel`). -/
theorem integral_trace_le_of_trace_exp_le (M B : Matrix n n ℂ) (c : ℝ)
    (h : ∀ t : ℝ, (NormedSpace.exp (M + t • B)).trace.re ≤
      (NormedSpace.exp M).trace.re * Real.exp (c * t ^ 2)) :
    ∫ s in (0 : ℝ)..1, (B * (NormedSpace.exp (s • M) * B *
      NormedSpace.exp ((1 - s) • M))).trace.re ≤ 2 * c * (NormedSpace.exp M).trace.re := by
  set z := (NormedSpace.exp M).trace.re
  have hG : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ z * Real.exp (c * t ^ 2))
      (2 * c * z * (t * Real.exp (c * t ^ 2))) t := fun t ↦ by
    refine ((((hasDerivAt_pow 2 t).const_mul c).exp).const_mul z).congr_deriv ?_
    push_cast; ring
  have hG' : HasDerivAt (fun t : ℝ ↦ 2 * c * z * (t * Real.exp (c * t ^ 2))) (2 * c * z) 0 := by
    refine (((hasDerivAt_id' (0 : ℝ)).mul
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c).exp).const_mul (2 * c * z)).congr_deriv ?_
    simp
  have := HasDerivAt.nonpos_of_forall_le
    (fun t ↦ (hasDerivAt_trace_exp_add_smul M B t).sub (hG t))
    ((hasDerivAt_trace_mul_exp_add_smul B M B).sub hG') fun t ↦ by
      have := h t
      simpa [z] using this
  linarith

end Matrix
