/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import QICLean.Init.EmptyIndex
public import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Compact singular-value decomposition

This file defines the compact singular-value decomposition of a rectangular complex matrix.  The
intermediate space has dimension exactly the matrix rank, so every retained singular value is
strictly positive and the diagonal factor has an explicit two-sided inverse.

The orientation follows the convention in the matrix-product-unitary source:
`M = Vᴴ * D * U`, with `V * Vᴴ = U * Uᴴ = 1`.  This is the rank-truncated rectangular
spectral-decomposition argument used for the Schmidt decomposition in
`QICLean.Channel.Schmidt.Decomposition`.

## Main definitions

* `Matrix.CompactSVD`: rank-indexed compact SVD data.
* `Matrix.CompactSVD.diagonal`: the positive diagonal singular-value factor.
* `Matrix.CompactSVD.inverseDiagonal`: its positive diagonal inverse.

## Main statements

* `Matrix.exists_compactSVD`: existence for every finite rectangular complex matrix.
* `Matrix.CompactSVD.diagonal_mul_inverseDiagonal`: the right inverse identity.
* `Matrix.CompactSVD.inverseDiagonal_mul_diagonal`: the left inverse identity.

## References

* [arXiv:1703.09188, `II_SVD`, `eq:sf-svd`, and `YZ=1`, lines 461--508]
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder

namespace Matrix

variable {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ)

/-- A compact singular-value decomposition of `M`, indexed by `Fin M.rank`.

The factor orientation and row-coisometry identities are those of arXiv:1703.09188,
`eq:sf-svd` (lines 479--486).  Only strictly positive singular values are retained. -/
structure CompactSVD where
  /-- The left row-coisometry in the convention `M = Vᴴ * D * U`. -/
  V : Matrix (Fin M.rank) α ℂ
  /-- The right row-coisometry in the convention `M = Vᴴ * D * U`. -/
  U : Matrix (Fin M.rank) β ℂ
  /-- The positive singular values, with no zero padding. -/
  singularValues : Fin M.rank → ℝ
  singularValues_pos : ∀ i, 0 < singularValues i
  factorization : M = Vᴴ * Matrix.diagonal (fun i ↦ (singularValues i : ℂ)) * U
  V_mul_conjTranspose : V * Vᴴ = 1
  U_mul_conjTranspose : U * Uᴴ = 1

namespace CompactSVD

variable {M}

/-- The positive diagonal factor in a compact SVD. -/
noncomputable def diagonal (S : CompactSVD M) : Matrix (Fin M.rank) (Fin M.rank) ℂ :=
  Matrix.diagonal fun i ↦ (S.singularValues i : ℂ)

/-- The positive reciprocals of the retained singular values. -/
noncomputable def inverseSingularValues (S : CompactSVD M) (i : Fin M.rank) : ℝ :=
  (S.singularValues i)⁻¹

/-- Every inverse singular value is strictly positive. -/
theorem inverseSingularValues_pos (S : CompactSVD M) (i : Fin M.rank) :
    0 < S.inverseSingularValues i :=
  inv_pos.mpr (S.singularValues_pos i)

/-- The inverse of the positive diagonal factor. Such inverses occur in the definitions of
`Z₁` and `Z₂` in arXiv:1703.09188, `Z1Z2` (lines 495--502). -/
noncomputable def inverseDiagonal (S : CompactSVD M) : Matrix (Fin M.rank) (Fin M.rank) ℂ :=
  Matrix.diagonal fun i ↦ (S.inverseSingularValues i : ℂ)

/-- The retained diagonal factor is positive definite. -/
theorem diagonal_posDef (S : CompactSVD M) : S.diagonal.PosDef := by
  rw [diagonal, Matrix.posDef_diagonal_iff]
  intro i
  exact_mod_cast S.singularValues_pos i

/-- The inverse diagonal factor is positive definite. -/
theorem inverseDiagonal_posDef (S : CompactSVD M) : S.inverseDiagonal.PosDef := by
  rw [inverseDiagonal, Matrix.posDef_diagonal_iff]
  intro i
  exact_mod_cast S.inverseSingularValues_pos i

/-- The factorization expressed with the diagonal factor. -/
theorem factorization_diagonal (S : CompactSVD M) : M = S.Vᴴ * S.diagonal * S.U :=
  S.factorization

/-- The positive diagonal factor times its inverse is the identity. This is the diagonal-inverse
cancellation underlying arXiv:1703.09188, `YZ=1` (lines 503--506). -/
@[simp]
theorem diagonal_mul_inverseDiagonal (S : CompactSVD M) : S.diagonal * S.inverseDiagonal = 1 := by
  rw [diagonal, inverseDiagonal, Matrix.diagonal_mul_diagonal]
  apply Matrix.diagonal_eq_one.mpr
  funext i
  rw [inverseSingularValues, Complex.ofReal_inv]
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (S.singularValues_pos i).ne')

/-- The inverse times the positive diagonal factor is the identity. This is the diagonal-inverse
cancellation underlying arXiv:1703.09188, `YZ=1` (lines 503--506). -/
@[simp]
theorem inverseDiagonal_mul_diagonal (S : CompactSVD M) : S.inverseDiagonal * S.diagonal = 1 := by
  rw [diagonal, inverseDiagonal, Matrix.diagonal_mul_diagonal]
  apply Matrix.diagonal_eq_one.mpr
  funext i
  rw [inverseSingularValues, Complex.ofReal_inv]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (S.singularValues_pos i).ne')

end CompactSVD

/-- Every finite rectangular complex matrix has a compact SVD indexed by its actual rank.

This is the unpadded rectangular SVD used in arXiv:1703.09188, `II_SVD` and `eq:sf-svd`
(lines 461--486).  With `M * Mᴴ = E * diagonal a * Eᴴ` the compact spectral decomposition of
`M * Mᴴ`, whose rank is that of `M`, the right factor is `diagonal a ^ (-1/2) * Eᴴ * M`. -/
theorem exists_compactSVD : Nonempty (CompactSVD M) := by
  classical
  obtain ⟨a, E, ha, hE, hA⟩ : ∃ (a : Fin M.rank → ℝ) (E : Matrix α (Fin M.rank) ℂ),
      (∀ i, 0 < a i) ∧ Eᴴ * E = 1 ∧ M * Mᴴ = E * diagonal (fun i ↦ (a i : ℂ)) * Eᴴ := by
    rw [← rank_self_mul_conjTranspose M]
    exact (posSemidef_self_mul_conjTranspose M).exists_compact_spectral_isometry
  have hs (i) : (√(a i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (ha i)).ne'
  have hM : E * Eᴴ * M = M := by
    have h : (E * Eᴴ - 1) * M = 0 := by
      rw [← mul_self_mul_conjTranspose_eq_zero, hA, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero,
        Matrix.mul_assoc E, ← Matrix.mul_assoc Eᴴ, ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul,
        Matrix.mul_assoc]
    rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
  have hdiag : Eᴴ * (M * Mᴴ) * E = diagonal fun i ↦ (a i : ℂ) := by
    rw [hA, Matrix.mul_assoc E, ← Matrix.mul_assoc, hE, Matrix.one_mul, Matrix.mul_assoc, hE,
      Matrix.mul_one]
  refine ⟨⟨Eᴴ, diagonal (fun i ↦ (√(a i) : ℂ)⁻¹) * Eᴴ * M, fun i ↦ √(a i),
    fun i ↦ Real.sqrt_pos.2 (ha i), ?_, by rwa [conjTranspose_conjTranspose], ?_⟩⟩
  · rw [conjTranspose_conjTranspose, Matrix.mul_assoc E, ← Matrix.mul_assoc (diagonal _),
      ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (hs _), diagonal_one, Matrix.one_mul, ← Matrix.mul_assoc, hM]
  · calc
      _ = diagonal (fun i ↦ (√(a i) : ℂ)⁻¹) * (Eᴴ * (M * Mᴴ) * E) *
          diagonal (fun i ↦ (√(a i) : ℂ)⁻¹) := by
        simp [conjTranspose_mul, diagonal_conjTranspose, Matrix.mul_assoc, Pi.star_def]
      _ = 1 := by
        rw [hdiag, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_eq_one]
        funext i
        have h : (√(a i) : ℂ) * √(a i) = a i := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha i).le]
        rw [Pi.one_apply, ← h]
        field_simp [hs i]

end Matrix
