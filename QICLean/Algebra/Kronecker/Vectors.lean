/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.Ring
public import QICLean.Init.EmptyIndex
public import QICLean.Algebra.PartialTrace
import Mathlib.Algebra.Order.Algebra

/-!
# Kronecker products of vectors

The Kronecker product `vecKronecker a b` of two vectors, its outer products, the action of a
Kronecker product of matrices on it, and the partial trace of its outer products.

## Main declarations

* `Matrix.vecKronecker` — the Kronecker product `(i, j) ↦ a i * b j` of two vectors.
* `Matrix.vecMulVec_vecKronecker`, `Matrix.kronecker_mulVec_vecKronecker`,
  `Matrix.kronecker_mul_vecMulVec_mul`, `Matrix.replicateCol_mul_one_mul_conjTranspose`.
* `Matrix.partialTraceRight_vecMulVec_vecKronecker` — the partial trace of
  `(ψ ⊗ a)(φ ⊗ a)†` over the second factor.

The lemmas after `Matrix.vecMulVec_vecKronecker` are moved from FTQCLean,
`FTQCLean/FT/Threshold/StarCorrect.lean`, `FT/Gadget/EffectiveChain.lean` and
`FT/Gadget/UnitaryDecoder.lean` at commit `951350f2a7` (Apache-2.0), from the namespace `FT`
to `Matrix`.
-/

@[expose] public section

open scoped Kronecker

/-- Kronecker product of two vectors: `(vecKronecker a b) (i, j) = a i * b j`. -/
def Matrix.vecKronecker {α β R : Type*} [Mul R] (a : α → R) (b : β → R) : α × β → R :=
  fun p => a p.1 * b p.2

@[simp]
theorem Matrix.vecKronecker_apply {α β R : Type*} [Mul R]
    (a : α → R) (b : β → R) (i : α) (j : β) :
    Matrix.vecKronecker a b (i, j) = a i * b j := rfl

/-- The outer product of two Kronecker vectors is the Kronecker product of their outer products. -/
theorem Matrix.vecMulVec_vecKronecker {α β : Type*}
    (a₁ a₂ : α → ℂ) (b₁ b₂ : β → ℂ) :
    Matrix.vecMulVec (Matrix.vecKronecker a₁ b₁) (star (Matrix.vecKronecker a₂ b₂)) =
      Matrix.vecMulVec a₁ (star a₂) ⊗ₖ Matrix.vecMulVec b₁ (star b₂) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.vecMulVec_apply, Matrix.vecKronecker_apply, Pi.star_apply,
    star_mul', Matrix.kroneckerMap_apply]
  ring

namespace Matrix

variable {L L' R R' : Type*}

/-- A Kronecker product of matrices acts factorwise on a Kronecker product of vectors. -/
theorem kronecker_mulVec_vecKronecker [Fintype L] [Fintype R] (G : Matrix L' L ℂ)
    (A : Matrix R' R ℂ) (ψ : L → ℂ) (a : R → ℂ) :
    (G ⊗ₖ A) *ᵥ vecKronecker ψ a = vecKronecker (G *ᵥ ψ) (A *ᵥ a) := by
  funext i
  simp only [vecKronecker, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
  rw [kroneckerMap_apply]
  ring

/-- The column matrix of `v`, as an operator from a one-dimensional space, sandwiching the
identity, is the outer product `v v†`. -/
theorem replicateCol_mul_one_mul_conjTranspose (v : L → ℂ) :
    replicateCol Unit v * (1 : Matrix Unit Unit ℂ) * (replicateCol Unit v)ᴴ =
      vecMulVec v (star v) := by
  ext x y
  simp [Matrix.mul_apply, vecMulVec_apply]

/-- Conjugating `φ φ† ⊗ ε` by a Kronecker product `U ⊗ A` conjugates each factor. -/
theorem kronecker_mul_vecMulVec_mul [Fintype L] [Fintype R] (U : Matrix L L ℂ)
    (A : Matrix R R ℂ) (φ : L → ℂ) (ε : Matrix R R ℂ) :
    (U ⊗ₖ A) * (vecMulVec φ (star φ) ⊗ₖ ε) * (U ⊗ₖ A)ᴴ =
      vecMulVec (U *ᵥ φ) (star (U *ᵥ φ)) ⊗ₖ (A * ε * Aᴴ) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_vecMulVec,
    vecMulVec_mul, ← star_mulVec]

/-- The partial trace over the second factor of `(ψ ⊗ a)(φ ⊗ a)†` is `‖a‖² ψ φ†`. -/
theorem partialTraceRight_vecMulVec_vecKronecker [Fintype R] (ψ φ : L → ℂ) (a : R → ℂ) :
    partialTraceRight (vecMulVec (vecKronecker ψ a) (star (vecKronecker φ a))) =
      (∑ r, a r * star (a r)) • vecMulVec ψ (star φ) := by
  ext x y
  simp only [partialTraceRight_apply, vecMulVec_apply, vecKronecker, Pi.star_apply, star_mul',
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Matrix
