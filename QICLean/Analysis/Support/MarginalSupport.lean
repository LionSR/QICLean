/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.PartialTrace
import QICLean.Algebra.Combinatorics.FinSum
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Supports of positive semidefinite matrices under reindexing and partial traces

## Main results

* `Matrix.PosSemidef.proj_mul_eq_zero_of_trace_eq_zero`: for a positive semidefinite
  $\rho$ and a Hermitian idempotent $Q$, $\operatorname{tr}(Q \rho) = 0$ forces
  $Q \rho = 0$. It is the case of a projection in
  `Matrix.PosSemidef.mul_eq_zero_of_trace_mul_eq_zero`.
* `Matrix.mulVec_submatrix_support`: the kernel inclusion
  $\ker \sigma \subseteq \ker \rho$ is preserved under reindexing by a bijection.
* `Matrix.partialTraceLeft_lift_trace`: $\operatorname{tr}((\mathbf 1_A \otimes M) \rho)
  = \operatorname{tr}(M \operatorname{tr}_A \rho)$.
-/

@[expose] public section

open scoped Matrix ComplexOrder Kronecker
open Matrix Finset

namespace Matrix

/-! ## Core lemma: a projection with zero expectation annihilates a state -/

section Core

variable {n : Type*} [Fintype n]

/-- **A Hermitian idempotent with zero expectation annihilates a positive
semidefinite matrix.**

For positive semidefinite $\rho$ and a Hermitian idempotent $Q$ (a projection:
`IsHermitian` together with $Q Q = Q$), the vanishing of the expectation
$\operatorname{tr}(Q \rho) = 0$ forces $Q \rho = 0$.

This is the operator core of the marginal support lemma: it captures the step
"$\operatorname{tr}(Q \rho) = \lVert Q \sqrt\rho \rVert_2^2 = 0$ forces
$Q \sqrt\rho = 0$, hence $Q \rho = 0$" of the marginal support argument. -/
theorem PosSemidef.proj_mul_eq_zero_of_trace_eq_zero {ρ Q : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (htr : (Q * ρ).trace = 0) : Q * ρ = 0 := by
  have hQpsd : Q.PosSemidef := by
    simpa only [hQ.eq, hQ2] using posSemidef_conjTranspose_mul_self Q
  exact hQpsd.mul_eq_zero_of_trace_mul_eq_zero hρ htr

end Core

/-! ## Support transport under reindexing -/

section SupportTransport

/-- Support transport under reindexing by a bijection: if $\ker\sigma \subseteq
\ker\rho$ then the same inclusion holds after reindexing rows and columns by
$e^{-1}$. The reindexed kernel vectors are the images of the original kernel
vectors under the bijection. -/
theorem mulVec_submatrix_support {S T : Type*} [Fintype S] [Fintype T]
    {ρ σ : Matrix S S ℂ} (e : S ≃ T)
    (hsupp : ∀ v : S → ℂ, σ.mulVec v = 0 → ρ.mulVec v = 0) :
    ∀ v : T → ℂ, (σ.submatrix e.symm e.symm).mulVec v = 0
      → (ρ.submatrix e.symm e.symm).mulVec v = 0 := by
  intro v hv
  have hkey : ∀ (M : Matrix S S ℂ) (w : T → ℂ) (t : T),
      (M.submatrix e.symm e.symm).mulVec w t = (M.mulVec (w ∘ e)) (e.symm t) := by
    intro M w t
    simp only [Matrix.mulVec, Matrix.submatrix_apply, dotProduct, Function.comp_apply]
    refine (Fintype.sum_equiv e (fun s => M (e.symm t) s * w (e s))
      (fun t' => M (e.symm t) (e.symm t') * w t') ?_).symm
    intro s
    rw [Equiv.symm_apply_apply]
  have hv0 : σ.mulVec (v ∘ e) = 0 := by
    funext s
    have := congrFun hv (e s)
    rw [hkey σ v (e s), Equiv.symm_apply_apply, Pi.zero_apply] at this
    simpa using this
  have hρ0 : ρ.mulVec (v ∘ e) = 0 := hsupp _ hv0
  funext t
  rw [hkey ρ v t, hρ0, Pi.zero_apply, Pi.zero_apply]

end SupportTransport

/-! ## Partial trace over the first factor and its adjoint -/

section RetainedFactor

variable {dA : ℕ} {R : Type*} [Fintype R] [DecidableEq R]

/-- The identity-on-$A$ lift $\mathbf 1_A \otimes M$ of a matrix on the retained
factor. -/
noncomputable def liftLeftA (M : Matrix R R ℂ) : Matrix (Fin dA × R) (Fin dA × R) ℂ :=
  (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ M

omit [DecidableEq R] in
/-- **Partial-trace adjoint identity.** The trace of an identity-on-$A$ lift
against a matrix equals the trace of the matrix against the partial trace over the
first factor: $\operatorname{tr}((\mathbf 1_A \otimes M) \rho)
= \operatorname{tr}(M \operatorname{tr}_A \rho)$. -/
theorem partialTraceLeft_lift_trace (M : Matrix R R ℂ)
    (ρ : Matrix (Fin dA × R) (Fin dA × R) ℂ) :
    (liftLeftA (dA := dA) M * ρ).trace = (M * Matrix.partialTraceLeft ρ).trace := by
  rw [Matrix.trace_mul_comm, liftLeftA, ← Matrix.trace_partialTraceLeft_mul,
    Matrix.trace_mul_comm]

end RetainedFactor

end Matrix
