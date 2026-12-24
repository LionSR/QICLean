/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import QICLean.ManyBody.Thermal.GeneralizedCovariance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import QICLean.Analysis.Exponential.DuhamelDerivative
import QICLean.Entropy.Relative.LiebTraceExponential

/-!
# The perturbation formula for thermal states

The response of an expectation value in the Gibbs state to a change of the Hamiltonian is the
generalized covariance of the observable and the perturbation, averaged over `τ ∈ [0, 1]` and over
the segment between the two Hamiltonians.

## Main results

* `ManyBody.hasDerivAt_trace_gibbsState_mul`: the derivative along a segment of Hamiltonians.
* `ManyBody.trace_gibbsState_sub_eq_integral_generalizedCovariance`: the perturbation formula.

## References

* M. Kliesch, C. Gogolin, M. J. Kastoryano, A. Riera, J. Eisert, *Locality of temperature*,
  arXiv:1309.0816, Theorem `perturbation_formula`.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open MeasureTheory intervalIntegral ManyBody.GlobalMarkov

namespace ManyBody

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

omit [Fintype α] [DecidableEq α] [Nonempty α] in
private theorem isHermitian_segment {H V : Matrix α α ℂ} (hH : H.IsHermitian) (hV : V.IsHermitian)
    (s : ℝ) : (H + s • V).IsHermitian :=
  hH.add (hV.smul (IsSelfAdjoint.all s))

omit [Nonempty α] in
private theorem continuous_exp_matrix :
    Continuous (NormedSpace.exp : Matrix α α ℂ → Matrix α α ℂ) :=
  let _ : NormedAlgebra ℚ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  NormedSpace.exp_continuous

private theorem trace_exp_re_pos {Y : Matrix α α ℂ} (hY : Y.IsHermitian) :
    0 < (NormedSpace.exp Y).trace.re :=
  (Complex.pos_iff.mp hY.posDef_exp.trace_pos).1

/-- The generalized covariance along a segment of Hamiltonians is jointly continuous in `τ` and in
the position on the segment. -/
theorem continuous_generalizedCovariance_segment (β : ℝ) {H V : Matrix α α ℂ}
    (hH : H.IsHermitian) (hV : V.IsHermitian) (A B : Matrix α α ℂ) :
    Continuous fun x : ℝ × ℝ ↦
      generalizedCovariance (gibbsState β (H + x.2 • V)) x.1 A B := by
  have h : ∀ x : ℝ × ℝ, generalizedCovariance (gibbsState β (H + x.2 • V)) x.1 A B = _ :=
    fun x ↦ generalizedCovariance_gibbsState_eq β 0 (isHermitian_segment hH hV x.2) rfl x.1 A B
  simp_rw [h]
  have hE : ∀ f : ℝ × ℝ → Matrix α α ℂ, Continuous f →
      Continuous fun x ↦ NormedSpace.exp (f x) := fun f hf ↦ continuous_exp_matrix.comp hf
  have hY : Continuous fun x : ℝ × ℝ ↦ -β • (H + x.2 • V) + (0 : ℝ) • (1 : Matrix α α ℂ) := by
    fun_prop
  have h1 := hE _ hY
  have h2 := hE (fun x ↦ (1 - x.1) • (-β • (H + x.2 • V) + (0 : ℝ) • (1 : Matrix α α ℂ)))
    (((continuous_const (y := (1 : ℝ))).sub continuous_fst).smul hY)
  have h3 := hE _ (continuous_fst.smul hY)
  refine Continuous.div (((((continuous_const.mul h2).mul
    (continuous_const.mul h3)).matrix_trace).mul h1.matrix_trace).sub
      ((continuous_const.mul h1).matrix_trace.mul (continuous_const.mul h1).matrix_trace))
    ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp h1.matrix_trace)).pow 2)
    fun x ↦ pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (trace_exp_re_pos ?_).ne')
  exact ((isHermitian_segment hH hV x.2).smul (IsSelfAdjoint.all _)).add
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))

/-- **The derivative of a thermal expectation value** along `H + s V`:
`d/ds Tr(ρ_s A) = -β ∫₀¹ cov_{ρ_s}^τ(V, A) dτ` (arXiv:1309.0816, proof of
Theorem `perturbation_formula`). -/
theorem hasDerivAt_trace_gibbsState_mul (β : ℝ) {H V : Matrix α α ℂ} (hH : H.IsHermitian)
    (hV : V.IsHermitian) (A : Matrix α α ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (gibbsState β (H + s • V) * A).trace)
      (-β * ∫ τ in (0 : ℝ)..1, generalizedCovariance (gibbsState β (H + s • V)) τ V A) s := by
  set K : ℝ → Matrix α α ℂ := fun s ↦ -β • H + s • (-β • V) with hK
  have hKs : ∀ s, -β • (H + s • V) = K s := fun s ↦ by rw [hK, smul_add, smul_comm]
  have hKH : ∀ s, (K s).IsHermitian := fun s ↦ by
    rw [← hKs]; exact (isHermitian_segment hH hV s).smul (IsSelfAdjoint.all (-β))
  have hZ : ∀ s, (NormedSpace.exp (K s)).trace ≠ 0 := fun s ↦ by
    rw [trace_exp_eq_ofReal_re (hKH s)]
    exact Complex.ofReal_ne_zero.2 (trace_exp_re_pos (hKH s)).ne'
  have hρ : ∀ s, (gibbsState β (H + s • V) * A).trace =
      (NormedSpace.exp (K s) * A).trace / (NormedSpace.exp (K s)).trace := fun s ↦ by
    rw [gibbsState, hKs, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
      Complex.ofReal_inv, ← trace_exp_eq_ofReal_re (hKH s), div_eq_inv_mul]
  have hE := NormedSpace.hasDerivAt_exp_add_smul (-β • H) (-β • V) s
  have hcE : Continuous fun τ : ℝ ↦ NormedSpace.exp (τ • K s) * (-β • V) *
      NormedSpace.exp ((1 - τ) • K s) :=
    ((continuous_exp_matrix.comp (by fun_prop)).mul continuous_const).mul
      (continuous_exp_matrix.comp (by fun_prop))
  -- Trace functionals commute with the derivative and with the integral.
  have hL : ∀ M : Matrix α α ℂ, HasDerivAt (fun s ↦ (NormedSpace.exp (K s) * M).trace)
      (∫ τ in (0 : ℝ)..1, (NormedSpace.exp (τ • K s) * (-β • V) *
        NormedSpace.exp ((1 - τ) • K s) * M).trace) s := fun M ↦ by
    let L : Matrix α α ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      ((Matrix.traceLinearMap α ℝ ℂ).comp (LinearMap.mulRight ℝ M))
    refine (L.hasFDerivAt.comp_hasDerivAt s hE).congr_deriv ?_
    exact (L.intervalIntegral_comp_comm (hcE.intervalIntegrable 0 1)).symm
  have h1 := hL A
  have h2 := hL 1
  simp only [Matrix.mul_one] at h2
  have hcA : Continuous fun τ : ℝ ↦ (NormedSpace.exp (τ • K s) * (-β • V) *
      NormedSpace.exp ((1 - τ) • K s) * A).trace := (hcE.mul continuous_const).matrix_trace
  have htr : ∀ τ : ℝ, (NormedSpace.exp (τ • K s) * (-β • V) *
      NormedSpace.exp ((1 - τ) • K s)).trace = -β * (V * NormedSpace.exp (K s)).trace :=
    fun τ ↦ by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
        ← Matrix.exp_add_of_commute _ _ (((Commute.refl (K s)).smul_left _).smul_right _),
        ← add_smul, sub_add_cancel, one_smul, Matrix.smul_mul, Matrix.trace_smul,
        Complex.real_smul, Complex.ofReal_neg]
  rw [integral_congr fun τ _ ↦ htr τ, intervalIntegral.integral_const, sub_zero, one_smul] at h2
  rw [funext hρ]
  refine (h1.div h2 (hZ s)).congr_deriv ?_
  have hcov : ∀ τ : ℝ, generalizedCovariance (gibbsState β (H + s • V)) τ V A =
      _ := fun τ ↦ generalizedCovariance_gibbsState_eq β 0 (isHermitian_segment hH hV s)
        (Y := K s) (by rw [hKs, zero_smul, add_zero]) τ V A
  have hint : ∀ τ : ℝ, -(β : ℂ) * generalizedCovariance (gibbsState β (H + s • V)) τ V A =
      (NormedSpace.exp (τ • K s) * (-β • V) * NormedSpace.exp ((1 - τ) • K s) * A).trace /
          (NormedSpace.exp (K s)).trace -
        -β * (V * NormedSpace.exp (K s)).trace * (NormedSpace.exp (K s) * A).trace /
          (NormedSpace.exp (K s)).trace ^ 2 := fun τ ↦ by
    have e : (NormedSpace.exp (τ • K s) * (-β • V) * NormedSpace.exp ((1 - τ) • K s) * A).trace =
        -β * (V * NormedSpace.exp ((1 - τ) • K s) * (A * NormedSpace.exp (τ • K s))).trace := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Matrix.mul_assoc,
        Complex.ofReal_neg]
    rw [hcov, ← trace_exp_eq_ofReal_re (hKH s), e, Matrix.trace_mul_comm _ A]
    have := hZ s
    field_simp
    ring
  have hI : -(β : ℂ) * ∫ τ in (0 : ℝ)..1, generalizedCovariance (gibbsState β (H + s • V)) τ V A =
      (∫ τ in (0 : ℝ)..1, (NormedSpace.exp (τ • K s) * (-β • V) *
        NormedSpace.exp ((1 - τ) • K s) * A).trace) / (NormedSpace.exp (K s)).trace -
      -β * (V * NormedSpace.exp (K s)).trace * (NormedSpace.exp (K s) * A).trace /
        (NormedSpace.exp (K s)).trace ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, integral_congr fun τ _ ↦ hint τ,
      intervalIntegral.integral_sub ((hcA.div_const _).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_div,
      intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hI]
  have := hZ s
  field_simp

/-- The increment of a function whose derivative is `-β ∫₀¹ f(τ, s) dτ`. -/
private theorem sub_eq_integral_integral (β : ℝ) {f : ℝ → ℝ → ℂ} (hf : Continuous f.uncurry)
    {g : ℝ → ℂ} (hg : ∀ s, HasDerivAt g (-(β : ℂ) * ∫ τ in (0 : ℝ)..1, f τ s) s) :
    g 0 - g 1 = β * ∫ τ in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, f τ s := by
  have hc : Continuous fun s : ℝ ↦ -(β : ℂ) * ∫ τ in (0 : ℝ)..1, f τ s :=
    continuous_const.mul (continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s τ ↦ f τ s) (hf.comp continuous_swap) 0 1)
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ ↦ hg s)
    (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at h
  rw [intervalIntegral_intervalIntegral_swap
    ((hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))]
  linear_combination h

/-- **Perturbation formula for thermal states** (arXiv:1309.0816, Theorem `perturbation_formula`).
For Hermitian `H₀` and `H`, with `ρ_s` the Gibbs state of `H₀ + s (H - H₀)`,
`Tr(ρ₀ A) - Tr(ρ A) = β ∫₀¹ ∫₀¹ cov_{ρ_s}^τ(H - H₀, A) ds dτ`. -/
theorem trace_gibbsState_sub_eq_integral_generalizedCovariance (β : ℝ) {H₀ H : Matrix α α ℂ}
    (hH₀ : H₀.IsHermitian) (hH : H.IsHermitian) (A : Matrix α α ℂ) :
    (gibbsState β H₀ * A).trace - (gibbsState β H * A).trace =
      β * ∫ τ in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        generalizedCovariance (gibbsState β (H₀ + s • (H - H₀))) τ (H - H₀) A := by
  have hV : (H - H₀).IsHermitian := hH.sub hH₀
  have h := sub_eq_integral_integral β
    (f := fun τ s ↦ generalizedCovariance (gibbsState β (H₀ + s • (H - H₀))) τ (H - H₀) A)
    (continuous_generalizedCovariance_segment β hH₀ hV (H - H₀) A)
    (g := fun s ↦ (gibbsState β (H₀ + s • (H - H₀)) * A).trace)
    fun s ↦ hasDerivAt_trace_gibbsState_mul β hH₀ hV A s
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h
  exact h

end ManyBody
