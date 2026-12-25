/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.TransferMatrix.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
import QICLean.Analysis.FunctionalCalculus.MatrixPolar

/-!
# Singular value decompositions for (transfer) matrices

This file records singular value decomposition (SVD) existence results for
general complex square matrices and transfer matrices.  They are elementary
linear-algebraic results used in the normal-form development.

Wolf Section 2.4 uses a real SVD only for the `3 × 3` block of a qubit
transfer matrix.  The arbitrary-dimensional complex SVD proved here is more
general and is not attributed to that passage.

* **SVD for PSD matrices.** Every positive semi-definite complex square matrix
  admits a decomposition `M = U * diagonal σ * Uᴴ` with `U` unitary and `σ`
  non-negative; this is the spectral theorem formulated in SVD form.
* **SVD for invertible matrices.** Every invertible complex square matrix
  admits a decomposition `M = U * diagonal σ * Vᴴ` with `U, V` unitary and
  `σ : n → ℝ` strictly positive.

The full Lorentz normal form of Wolf Section 2.4 (Propositions 2.9 and 2.11 for
qubit channels) also requires a compactness argument showing that the infimum
of `tr τ'` over `SL(2, ℂ)` filterings is attained.  That argument is developed
in `QICLean.Channel.LorentzNormalForm`.

The singular values produced here are not sorted and not proven unique;
the applications in Wolf Section 2.4 that require ordered or unique singular
values need corresponding refinements.

## Main results

* `Matrix.svd_of_posSemidef` — SVD existence for positive-semidefinite
  matrices.
* `Matrix.svd_of_isUnit` — SVD existence for invertible complex matrices.

-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open Matrix

namespace Matrix

section SVD

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **SVD for positive semi-definite matrices** (spectral theorem, formulated).
If `M` is positive semi-definite, then `M = U * diagonal σ * Uᴴ` for a unitary
`U` and some non-negative real sequence `σ`. -/
theorem svd_of_posSemidef {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    ∃ (U : Matrix.unitaryGroup n ℂ) (σ : n → ℝ),
      (∀ i, 0 ≤ σ i) ∧
      M = (U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (σ i : ℂ)) *
        (U : Matrix n n ℂ)ᴴ :=
  ⟨hM.isHermitian.eigenvectorUnitary, hM.isHermitian.eigenvalues,
    hM.eigenvalues_nonneg, by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def] using hM.isHermitian.spectral_theorem⟩

/-- **Singular Value Decomposition (invertible case).** Every invertible
complex square matrix admits an SVD
`M = U * diagonal σ * Vᴴ` with `U, V` unitary and `σ` strictly positive. -/
theorem svd_of_isUnit {M : Matrix n n ℂ} (hM : IsUnit M) :
    ∃ (U V : Matrix.unitaryGroup n ℂ) (σ : n → ℝ),
      (∀ i, 0 < σ i) ∧
      M = (U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (σ i : ℂ)) *
        (V : Matrix n n ℂ)ᴴ := by
  have hinj : Function.Injective M.mulVec := mulVec_injective_of_isUnit hM
  have hP := posDef_polarPos_of_injective M hinj
  let V := hP.isHermitian.eigenvectorUnitary
  let W : unitaryGroup n ℂ :=
    ⟨polarIso M, mem_unitaryGroup_iff'.2 (isIsometry_polarIso_of_injective M hinj)⟩
  have hspec : polarPos M = (V : Matrix n n ℂ) *
      diagonal (fun i ↦ (hP.isHermitian.eigenvalues i : ℂ)) * (V : Matrix n n ℂ)ᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hP.isHermitian.spectral_theorem
  refine ⟨W * V, V, hP.isHermitian.eigenvalues, hP.eigenvalues_pos, ?_⟩
  refine (polarIso_mul_polarPos M).symm.trans ((congrArg (polarIso M * ·) hspec).trans ?_)
  simp only [W, Submonoid.coe_mul, Matrix.mul_assoc]

end SVD

end Matrix
