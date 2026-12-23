/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.CStarAlgebra.Matrix
public import QICLean.Analysis.Norm.MatrixKroneckerContraction
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Exact operator norm of rectangular Kronecker products

The Euclidean operator norm of a two-factor Kronecker product is the product of the
norms of its factors. For two factors with nonempty input spaces, the tensor
of unit vectors attaining the two norms attains the product norm. No
nonemptiness is required in the norm formula itself; an empty input or output
space is allowed.

## Main results

* `Matrix.exists_product_unit_attains_kronecker`: product maximizers.
* `Matrix.norm_kronecker_apply_vecKron_eq_iff`: characterization of maximizing
  product unit vectors for nonzero factors.
* `Matrix.l2_opNorm_kronecker_one_rect` and `Matrix.l2_opNorm_one_kronecker_rect`:
  identity amplification.
* `Matrix.l2_opNorm_kronecker_sub_left`, `Matrix.l2_opNorm_kronecker_sub_right` and
  `Matrix.l2_opNorm_kronecker_sub_le_min`: perturbing one or both factors.
* `Matrix.l2_opNorm_reindex_rect`: independent row and column relabelling.
-/

@[expose] public section

open scoped Kronecker Matrix.Norms.L2Operator

namespace Matrix

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq n] [DecidableEq q]

/-- If two vectors attain the norms of the factors, their product vector
attains the product of the two norms. -/
theorem norm_kronecker_apply_vecKron_of_attains (A : Matrix m n ℂ) (B : Matrix p q ℂ)
    {x : EuclideanSpace ℂ n} {y : EuclideanSpace ℂ q}
    (hA : ‖toEuclideanLin A x‖ = ‖A‖) (hB : ‖toEuclideanLin B y‖ = ‖B‖) :
    ‖toEuclideanLin (A ⊗ₖ B) (EuclideanSpace.vecKron x y)‖ = ‖A‖ * ‖B‖ := by
  rw [toEuclideanLin_kronecker_vecKron, EuclideanSpace.norm_vecKron, hA, hB]

/-- A maximizing vector for a rectangular Kronecker product may be chosen
to be the product of maximizing unit vectors for the two factors. -/
theorem exists_product_unit_attains_kronecker [Nonempty n] [Nonempty q]
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    ∃ (x : EuclideanSpace ℂ n) (y : EuclideanSpace ℂ q), ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      ‖toEuclideanLin A x‖ = ‖A‖ ∧ ‖toEuclideanLin B y‖ = ‖B‖ ∧
      ‖toEuclideanLin (A ⊗ₖ B) (EuclideanSpace.vecKron x y)‖ = ‖A ⊗ₖ B‖ := by
  obtain ⟨x, hx, hA⟩ := exists_unit_toEuclideanLin_norm_eq_l2_opNorm A
  obtain ⟨y, hy, hB⟩ := exists_unit_toEuclideanLin_norm_eq_l2_opNorm B
  exact ⟨x, y, hx, hy, hA, hB, (norm_kronecker_apply_vecKron_of_attains A B hA hB).trans
    (l2_opNorm_kronecker A B).symm⟩

/-- For nonzero factors, a product of unit vectors is norming if and only
if each individual vector is norming. This is a characterization of product
vectors, not an assertion that all maximizing vectors are products. -/
theorem norm_kronecker_apply_vecKron_eq_iff (A : Matrix m n ℂ) (B : Matrix p q ℂ)
    (hA : A ≠ 0) (hB : B ≠ 0) {x : EuclideanSpace ℂ n} {y : EuclideanSpace ℂ q}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖toEuclideanLin (A ⊗ₖ B) (EuclideanSpace.vecKron x y)‖ = ‖A ⊗ₖ B‖ ↔
      ‖toEuclideanLin A x‖ = ‖A‖ ∧ ‖toEuclideanLin B y‖ = ‖B‖ := by
  rw [toEuclideanLin_kronecker_vecKron, EuclideanSpace.norm_vecKron, l2_opNorm_kronecker]
  have hAx : ‖toEuclideanLin A x‖ ≤ ‖A‖ := by
    simpa only [hx, mul_one] using norm_toEuclideanLin_apply_le A x
  have hBy : ‖toEuclideanLin B y‖ ≤ ‖B‖ := by
    simpa only [hy, mul_one] using norm_toEuclideanLin_apply_le B y
  constructor
  · intro h
    constructor
    · apply hAx.antisymm
      by_contra! hlt
      have hh := mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hB)
      have hl := mul_le_mul_of_nonneg_left hBy (norm_nonneg (toEuclideanLin A x))
      exact (lt_irrefl _) (h ▸ hl.trans_lt hh)
    · apply hBy.antisymm
      by_contra! hlt
      have hh := mul_lt_mul_of_pos_left hlt (norm_pos_iff.mpr hA)
      have hl := mul_le_mul_of_nonneg_right hAx (norm_nonneg (toEuclideanLin B y))
      exact (lt_irrefl _) (h ▸ hl.trans_lt hh)
  · rintro ⟨hAx', hBy'⟩
    rw [hAx', hBy']

/-- Changing only the left factor scales the operator-norm distance by the
norm of the fixed right factor. -/
theorem l2_opNorm_kronecker_sub_left (A C : Matrix m n ℂ) (B : Matrix p q ℂ) :
    ‖A ⊗ₖ B - C ⊗ₖ B‖ = ‖A - C‖ * ‖B‖ := by
  have he : A ⊗ₖ B - C ⊗ₖ B = (A - C) ⊗ₖ B := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [kroneckerMap_apply, sub_mul]
  rw [he, l2_opNorm_kronecker]

/-- Changing only the right factor scales the operator-norm distance by the
norm of the fixed left factor. -/
theorem l2_opNorm_kronecker_sub_right (A : Matrix m n ℂ) (B D : Matrix p q ℂ) :
    ‖A ⊗ₖ B - A ⊗ₖ D‖ = ‖A‖ * ‖B - D‖ := by
  have he : A ⊗ₖ B - A ⊗ₖ D = A ⊗ₖ (B - D) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [kroneckerMap_apply, mul_sub]
  rw [he, l2_opNorm_kronecker]

/-- Changing both factors admits two telescoping bounds, corresponding to
the two possible orders of replacing the factors. -/
theorem l2_opNorm_kronecker_sub_le_min (A C : Matrix m n ℂ) (B D : Matrix p q ℂ) :
    ‖A ⊗ₖ B - C ⊗ₖ D‖ ≤
      min (‖A - C‖ * ‖B‖ + ‖C‖ * ‖B - D‖)
          (‖A‖ * ‖B - D‖ + ‖A - C‖ * ‖D‖) := by
  apply le_min
  · simpa only [dist_eq_norm, l2_opNorm_kronecker_sub_left, l2_opNorm_kronecker_sub_right] using
      dist_triangle (A ⊗ₖ B) (C ⊗ₖ B) (C ⊗ₖ D)
  · simpa only [dist_eq_norm, l2_opNorm_kronecker_sub_left, l2_opNorm_kronecker_sub_right] using
      dist_triangle (A ⊗ₖ B) (A ⊗ₖ D) (C ⊗ₖ D)

/-- Tensoring on the right with the identity on a nonempty space preserves
the Euclidean operator norm of a rectangular matrix. -/
theorem l2_opNorm_kronecker_one_rect [Nonempty q] (A : Matrix m n ℂ) :
    ‖A ⊗ₖ (1 : Matrix q q ℂ)‖ = ‖A‖ := by
  rw [l2_opNorm_kronecker, CStarRing.norm_one, mul_one]

/-- Tensoring on the left with the identity on a nonempty space preserves
the Euclidean operator norm of a rectangular matrix. -/
theorem l2_opNorm_one_kronecker_rect [Nonempty q] (A : Matrix m n ℂ) :
    ‖(1 : Matrix q q ℂ) ⊗ₖ A‖ = ‖A‖ := by
  rw [l2_opNorm_kronecker, CStarRing.norm_one, one_mul]

/-- Independent bijective relabellings of rows and columns preserve the
Euclidean operator norm of a rectangular matrix. -/
theorem l2_opNorm_reindex_rect (e : m ≃ p) (f : n ≃ q) (A : Matrix m n ℂ) :
    ‖reindex e f A‖ = ‖A‖ := by
  apply le_antisymm (l2_opNorm_reindex_le e f A)
  have h : reindex e.symm f.symm (reindex e f A) = A := by
    ext i j
    simp [reindex_apply]
  simpa only [h] using l2_opNorm_reindex_le e.symm f.symm (reindex e f A)

end Matrix
