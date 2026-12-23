/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
Assisted-by: OpenAI Codex (GPT-6).
These constructions and proofs are independently written from the manuscript
and Mathlib; no upstream OpenAI Lean proof text is reused in this file.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# A matrix between two Kronecker products

For matrices `E : W × A`, `F : X × A`, `Et : Y × C`, `Ft : Z × C` and a matrix `M` on
`(A × A) × (C × C)`, the product `(E ⊗ F) M (Et ⊗ Ft)ᴴ` is a matrix on `(W × X) × (Y × Z)`.
It maps Kronecker products to Kronecker products, and it is the sum of the entries of `M`
times the rank-one matrices of the columns of the four matrices. The four matrices need not
have orthonormal columns or span their row spaces.

## Main definitions

* `Matrix.kroneckerSandwich`: the matrix `(E ⊗ F) M (Et ⊗ Ft)ᴴ`.

## Main results

* `Matrix.kroneckerSandwich_kronecker`: the image of a Kronecker product.
* `Matrix.kroneckerSandwich_eq_sum_vecMulVec`: the expansion in rank-one matrices.
* `Matrix.kronecker_singleCol_sandwich_apply`: entrywise evaluation of
  `(K₁ ⊗ₖ K₂) * X * (K₁ ⊗ₖ K₂)ᴴ` when each row of `K₁` and `K₂` is supported on at most one column.
* `Matrix.diagonal_kronecker_sandwich_apply`: specialization to a Kronecker product of diagonal
  matrices.

## References

* OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*,
  September 24, 2026, Theorem 5.2, `eq:compression-random-source`, `04-compression.tex`,
  lines 294–338.

Moved from TNLean, `TNLean/MPS/MPU/QuasiLocal/AnchoredThreeBlockOperator.lean` at commit
`021ba0bd19` (Apache-2.0).
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Kronecker

namespace Matrix

noncomputable section

variable {A C W X Y Z : Type*} [Fintype A] [Fintype C]

/-- The matrix `(E ⊗ F) M (Et ⊗ Ft)ᴴ`: a matrix `M` on `(A × A) × (C × C)` read in the columns
of `E`, `F` on the left and of `Et`, `Ft` on the right.
Source: `eq:compression-random-source`, `04-compression.tex:294–309`. -/
def kroneckerSandwich (E : Matrix W A ℂ) (F : Matrix X A ℂ)
    (Et : Matrix Y C ℂ) (Ft : Matrix Z C ℂ)
    (M : Matrix (A × A) (C × C) ℂ) : Matrix (W × X) (Y × Z) ℂ :=
  (E ⊗ₖ F) * M * (Et ⊗ₖ Ft).conjTranspose

/-- The image of a Kronecker product `U ⊗ V` is the Kronecker product of the two images
`E U Etᴴ` and `F V Ftᴴ`. Source: `eq:compression-random-source`,
`04-compression.tex:294–300`. -/
theorem kroneckerSandwich_kronecker (E : Matrix W A ℂ) (F : Matrix X A ℂ)
    (Et : Matrix Y C ℂ) (Ft : Matrix Z C ℂ) (U V : Matrix A C ℂ) :
    kroneckerSandwich E F Et Ft (U ⊗ₖ V) =
      (E * U * Et.conjTranspose) ⊗ₖ (F * V * Ft.conjTranspose) := by
  simp only [kroneckerSandwich, Matrix.mul_kronecker_mul, Matrix.conjTranspose_kronecker]

/-- The matrix `(E ⊗ F) M (Et ⊗ Ft)ᴴ` is the sum over the entries of `M` of the entry times the
rank-one matrix of the corresponding columns.
Source: Theorem 5.2, `04-compression.tex`, lines 294–338. -/
theorem kroneckerSandwich_eq_sum_vecMulVec (E : Matrix W A ℂ) (F : Matrix X A ℂ)
    (Et : Matrix Y C ℂ) (Ft : Matrix Z C ℂ) (M : Matrix (A × A) (C × C) ℂ) :
    kroneckerSandwich E F Et Ft M =
      ∑ z : (A × A) × (C × C), M z.1 z.2 •
        Matrix.vecMulVec (fun p ↦ E p.1 z.1.1 * F p.2 z.1.2)
          (fun q ↦ conj (Et q.1 z.2.1 * Ft q.2 z.2.2)) := by
  classical
  rw [Fintype.sum_prod_type, kroneckerSandwich, Matrix.mul_assoc]
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.kroneckerMap_apply, starRingEnd_apply]
  ring

end

end Matrix

section

open scoped Matrix

namespace Matrix

/-- If every fixed-exterior slice intertwines an input and output operator,
then the full matrix intertwines their tensor products with the identities
on the exterior factors. -/
theorem intertwiner_of_slices
    {E F X J : Type*}
    [Fintype E] [Fintype F] [Fintype X] [Fintype J]
    [DecidableEq E] [DecidableEq F]
    (U : Matrix (E × X) (F × J) ℂ)
    (A : Matrix J J ℂ) (B : Matrix X X ℂ)
    (h : ∀ e f, (show Matrix X J ℂ from fun x j => U (e, x) (f, j)) * A =
      B * (show Matrix X J ℂ from fun x j => U (e, x) (f, j))) :
    U * Matrix.kronecker (1 : Matrix F F ℂ) A =
      Matrix.kronecker (1 : Matrix E E ℂ) B * U := by
  ext ⟨e, x⟩ ⟨f, j⟩
  have hs := congrArg (fun M : Matrix X J ℂ => M x j) (h e f)
  change (∑ t : J, U (e, x) (f, t) * A t j) =
    ∑ t : X, B x t * U (e, t) (f, j) at hs
  simpa [Matrix.mul_apply, Matrix.kronecker_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite] using hs

/-- Entrywise evaluation of a Kronecker sandwich `(K₁ ⊗ₖ K₂) * X * (K₁ ⊗ₖ K₂)ᴴ` when each row of
`K₁` and `K₂` is supported on at most one column: `K₁ a b = if b = f₁ a then w₁ a else 0` and
`K₂ a b = if b = f₂ a then w₂ a else 0`. -/
theorem kronecker_singleCol_sandwich_apply
    {α₁ β₁ α₂ β₂ : Type*} [Fintype β₁] [Fintype β₂] [DecidableEq β₁] [DecidableEq β₂]
    (K₁ : Matrix α₁ β₁ ℂ) (K₂ : Matrix α₂ β₂ ℂ)
    (f₁ : α₁ → β₁) (f₂ : α₂ → β₂) (w₁ : α₁ → ℂ) (w₂ : α₂ → ℂ)
    (hK₁ : ∀ a b, K₁ a b = if b = f₁ a then w₁ a else 0)
    (hK₂ : ∀ a b, K₂ a b = if b = f₂ a then w₂ a else 0)
    (X : Matrix (β₁ × β₂) (β₁ × β₂) ℂ) (p q : α₁ × α₂) :
    ((K₁ ⊗ₖ K₂) * X * (K₁ ⊗ₖ K₂)ᴴ) p q =
      w₁ p.1 * w₂ p.2 * X (f₁ p.1, f₂ p.2) (f₁ q.1, f₂ q.2) * star (w₁ q.1 * w₂ q.2) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hK₁, hK₂]
  rw [Finset.sum_eq_single (f₁ q.1, f₂ q.2)]
  · rw [Finset.sum_eq_single (f₁ p.1, f₂ p.2)]
    · simp
    · rintro ⟨b₁, b₂⟩ _ hne
      by_cases h1 : b₁ = f₁ p.1
      · by_cases h2 : b₂ = f₂ p.2
        · exact absurd (Prod.ext h1 h2) hne
        · simp [h2]
      · simp [h1]
    · simp
  · rintro ⟨c₁, c₂⟩ _ hne
    by_cases h1 : c₁ = f₁ q.1
    · by_cases h2 : c₂ = f₂ q.2
      · exact absurd (Prod.ext h1 h2) hne
      · simp [h2]
    · simp [h1]
  · simp

/-- Entrywise evaluation of a Kronecker sandwich by diagonal matrices
`(Matrix.diagonal d₁ ⊗ₖ Matrix.diagonal d₂) * X * (Matrix.diagonal d₁ ⊗ₖ Matrix.diagonal d₂)ᴴ`. -/
theorem diagonal_kronecker_sandwich_apply
    {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    (d₁ : α₁ → ℂ) (d₂ : α₂ → ℂ) (X : Matrix (α₁ × α₂) (α₁ × α₂) ℂ) (p q : α₁ × α₂) :
    ((Matrix.diagonal d₁ ⊗ₖ Matrix.diagonal d₂) * X *
        (Matrix.diagonal d₁ ⊗ₖ Matrix.diagonal d₂)ᴴ) p q =
      d₁ p.1 * d₂ p.2 * X p q * star (d₁ q.1 * d₂ q.2) :=
  kronecker_singleCol_sandwich_apply (Matrix.diagonal d₁) (Matrix.diagonal d₂) id id d₁ d₂
    (fun a b ↦ by simp only [Matrix.diagonal_apply, id_eq, eq_comm])
    (fun a b ↦ by simp only [Matrix.diagonal_apply, id_eq, eq_comm]) X p q

end Matrix

end
