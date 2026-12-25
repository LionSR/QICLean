/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.ComplexPower
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import QICLean.Analysis.Exponential.TraceExponentialPerturbation
import QICLean.Entropy.Relative.LiebTraceExponential

/-!
# The generalized covariance of a thermal state

For a full-rank state `ρ` and `τ ∈ [0, 1]`, the generalized covariance is
`cov_ρ^τ(A, B) = Tr(ρ^τ A ρ^{1-τ} B) - Tr(ρ A) Tr(ρ B)`. This file gives its value in a Gibbs state
in terms of the exponentials of the Hamiltonian. The Gibbs state does not change when a multiple of
the identity is added to the Hamiltonian, so the terms of the Hamiltonian may be shifted to be
positive.

## Main definitions and results

* `ManyBody.generalizedCovariance`: the generalized covariance.
* `ManyBody.gibbsState_add_smul_one`: a shift of the energy does not change the Gibbs state.
* `ManyBody.posDefPow_gibbsState`: the powers of the Gibbs state.
* `ManyBody.generalizedCovariance_gibbsState_eq`: the covariance through exponentials.

## References

* M. Kliesch, C. Gogolin, M. J. Kastoryano, A. Riera, J. Eisert, *Locality of temperature*,
  arXiv:1309.0816, eq. `def_cov`.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open ManyBody.GlobalMarkov

namespace ManyBody

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The generalized covariance `cov_ρ^τ(A, B) = Tr(ρ^τ A ρ^{1-τ} B) - Tr(ρ A) Tr(ρ B)` of a
positive definite density matrix `ρ`, for `τ ∈ [0, 1]` (arXiv:1309.0816, eq. `def_cov`). -/
noncomputable def generalizedCovariance (ρ : Matrix α α ℂ) (τ : ℝ) (A B : Matrix α α ℂ) : ℂ :=
  (posDefPow ρ τ * A * posDefPow ρ (1 - τ : ℝ) * B).trace - (ρ * A).trace * (ρ * B).trace

/-- `cov_ρ^τ(A, B) = cov_ρ^{1-τ}(B, A)`. -/
theorem generalizedCovariance_comm (ρ : Matrix α α ℂ) (τ : ℝ) (A B : Matrix α α ℂ) :
    generalizedCovariance ρ τ A B = generalizedCovariance ρ (1 - τ) B A := by
  rw [generalizedCovariance, generalizedCovariance, sub_sub_cancel, mul_comm (ρ * A).trace,
    Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc (_ * B)]

/-- At `τ = 1` the generalized covariance is `Tr(ρ A B) - Tr(ρ A) Tr(ρ B)`. -/
theorem generalizedCovariance_one {ρ : Matrix α α ℂ} (hρ : ρ.PosDef) (A B : Matrix α α ℂ) :
    generalizedCovariance ρ 1 A B = (ρ * (A * B)).trace - (ρ * A).trace * (ρ * B).trace := by
  rw [generalizedCovariance, sub_self, Complex.ofReal_one, Complex.ofReal_zero, posDefPow_zero,
    posDefPow_one hρ, Matrix.mul_one, Matrix.mul_assoc]

/-- If `A` commutes with `ρ`, the generalized covariance does not depend on `τ`: it is
`Tr(ρ A B) - Tr(ρ A) Tr(ρ B)`. -/
theorem generalizedCovariance_eq_of_commute {ρ : Matrix α α ℂ} (hρ : ρ.PosDef)
    {A : Matrix α α ℂ} (hA : Commute ρ A) (τ : ℝ) (B : Matrix α α ℂ) :
    generalizedCovariance ρ τ A B = (ρ * (A * B)).trace - (ρ * A).trace * (ρ * B).trace := by
  have hlog : Commute (CFC.log ρ) A := hA.cfc_real Real.log
  have hpow : Commute (posDefPow ρ (1 - τ : ℝ)) A := (hlog.smul_left _).exp_left
  rw [generalizedCovariance, Matrix.mul_assoc (posDefPow ρ τ), ← hpow.eq, ← Matrix.mul_assoc,
    ← posDefPow_add, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, posDefPow_one hρ,
    Matrix.mul_assoc]

/-- The generalized covariance is additive in its first argument. -/
theorem generalizedCovariance_sum_left {ι : Type*} (s : Finset ι) (ρ : Matrix α α ℂ) (τ : ℝ)
    (A : ι → Matrix α α ℂ) (B : Matrix α α ℂ) :
    generalizedCovariance ρ τ (∑ i ∈ s, A i) B = ∑ i ∈ s, generalizedCovariance ρ τ (A i) B := by
  simp only [generalizedCovariance, Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum,
    Finset.sum_sub_distrib]

/-- A Hermitian matrix of norm at most `b` becomes positive after adding `b 1`. -/
theorem nonneg_add_smul_one_of_norm_le {A : Matrix α α ℂ} (hA : A.IsHermitian) {b : ℝ}
    (hb : ‖A‖ ≤ b) : 0 ≤ A + b • 1 := by
  have h1 := hA.isSelfAdjoint.neg_algebraMap_norm_le_self
  have h2 : algebraMap ℝ (Matrix α α ℂ) ‖A‖ ≤ b • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact algebraMap_mono _ hb
  exact neg_le_iff_add_nonneg.1 ((neg_le_neg h2).trans h1)

/-- Adding a multiple of the identity to the Hamiltonian does not change the Gibbs state. -/
theorem gibbsState_add_smul_one (β c : ℝ) (H : Matrix α α ℂ) :
    gibbsState β (H + c • 1) = gibbsState β H := by
  have h : NormedSpace.exp (-(β : ℝ) • (H + c • (1 : Matrix α α ℂ))) =
      Real.exp (-β * c) • NormedSpace.exp (-(β : ℝ) • H) := by
    rw [smul_add, smul_smul, Matrix.exp_add_smul_one]
  unfold gibbsState
  simp only [h, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, smul_smul]
  congr 1
  rw [mul_inv, mul_right_comm, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]

/-- The Gibbs state of `H` at `β` is the Gibbs state of `-β H` at inverse temperature `-1`. -/
theorem gibbsState_eq_neg_one (β : ℝ) (H : Matrix α α ℂ) :
    gibbsState β H = gibbsState (-1) (-β • H) := by
  simp [gibbsState]

/-- The trace of the exponential of a Hermitian matrix is real. -/
theorem trace_exp_eq_ofReal_re {Y : Matrix α α ℂ} (hY : Y.IsHermitian) :
    (NormedSpace.exp Y).trace = ((NormedSpace.exp Y).trace.re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (by
    have h := congrArg Matrix.trace hY.exp.eq
    rwa [Matrix.trace_conjTranspose] at h)).symm

variable [Nonempty α]

/-- The real powers of a Gibbs state: `ρ^τ = Z^{-τ} e^{-τ β H}`. -/
theorem posDefPow_gibbsState (β : ℝ) {H : Matrix α α ℂ} (hH : H.IsHermitian) (τ : ℝ) :
    posDefPow (gibbsState β H) τ =
      Real.exp (-(τ * Real.log (NormedSpace.exp (-(β : ℝ) • H)).trace.re)) •
        NormedSpace.exp (τ • -(β : ℝ) • H) := by
  rw [posDefPow, cfc_log_gibbsState β hH, ← Matrix.exp_add_smul_one, Complex.coe_smul, smul_add,
    add_comm]
  congr 2
  rw [← Complex.ofReal_neg, Complex.coe_smul, smul_smul, mul_neg]

/-- **The generalized covariance of a Gibbs state through exponentials.** If `Y = -β H + c 1`, then
`cov_ρ^τ(A, B)` in the Gibbs state is
`(Tr(A e^{(1-τ)Y} B e^{τY}) Tr e^Y - Tr(A e^Y) Tr(B e^Y)) / (Tr e^Y)²`. -/
theorem generalizedCovariance_gibbsState_eq (β c : ℝ) {H Y : Matrix α α ℂ}
    (hH : H.IsHermitian) (hy : -β • H + c • 1 = Y) (τ : ℝ) (A B : Matrix α α ℂ) :
    generalizedCovariance (gibbsState β H) τ A B =
      ((A * NormedSpace.exp ((1 - τ) • Y) * (B * NormedSpace.exp (τ • Y))).trace *
          (NormedSpace.exp Y).trace -
        (A * NormedSpace.exp Y).trace * (B * NormedSpace.exp Y).trace) /
        ((NormedSpace.exp Y).trace.re : ℂ) ^ 2 := by
  have hY : Y.IsHermitian := by
    rw [← hy]
    exact (hH.smul (IsSelfAdjoint.all (-β))).add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c))
  have hρ : gibbsState β H = gibbsState (-1) Y := by
    rw [← hy, gibbsState_add_smul_one, ← gibbsState_eq_neg_one]
  have hexp : (-((-1 : ℝ) : ℝ)) • Y = Y := by rw [neg_neg, one_smul]
  have hZ : 0 < (NormedSpace.exp Y).trace.re := (Complex.pos_iff.mp hY.posDef_exp.trace_pos).1
  have hZ' : (((NormedSpace.exp Y).trace.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hZ.ne'
  have htr := trace_exp_eq_ofReal_re hY
  have hpow : ∀ r : ℝ, posDefPow (gibbsState β H) r =
      Real.exp (-(r * Real.log (NormedSpace.exp Y).trace.re)) • NormedSpace.exp (r • Y) :=
    fun r ↦ by rw [hρ, posDefPow_gibbsState (-1) hY, hexp]
  have hst : gibbsState β H = ((NormedSpace.exp Y).trace.re⁻¹ : ℝ) • NormedSpace.exp Y := by
    rw [hρ, gibbsState, hexp]
  have hprod : Real.exp (-(τ * Real.log (NormedSpace.exp Y).trace.re)) *
      Real.exp (-((1 - τ) * Real.log (NormedSpace.exp Y).trace.re)) =
        ((NormedSpace.exp Y).trace.re)⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_log (inv_pos.2 hZ), Real.log_inv]
    congr 1
    ring
  have h1 : (posDefPow (gibbsState β H) τ * A * posDefPow (gibbsState β H) (1 - τ : ℝ) * B).trace =
      (((NormedSpace.exp Y).trace.re)⁻¹ : ℂ) *
        (A * NormedSpace.exp ((1 - τ) • Y) * (B * NormedSpace.exp (τ • Y))).trace := by
    rw [hpow, hpow, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_smul, hprod, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.trace_mul_comm, Complex.real_smul, Complex.ofReal_inv]
    simp only [Matrix.mul_assoc]
  have h2 : ∀ M : Matrix α α ℂ, (gibbsState β H * M).trace =
      (((NormedSpace.exp Y).trace.re)⁻¹ : ℂ) * (M * NormedSpace.exp Y).trace := fun M ↦ by
    rw [hst, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Matrix.trace_mul_comm,
      Complex.ofReal_inv]
  rw [generalizedCovariance, h1, h2, h2, htr]
  simp only [Complex.ofReal_re]
  field_simp

end ManyBody
