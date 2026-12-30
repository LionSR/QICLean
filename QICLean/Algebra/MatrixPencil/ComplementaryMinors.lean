/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.MatrixPencil.AlternatingPairs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# A complementary-minor identity without ranks or eigenvectors

The exterior square is a similitude for the symmetric wedge pairing
with multiplier `det A`. We prove the formula over every commutative
ring by one Laplace expansion. Selecting four columns with possible
repetitions amounts to right multiplication by a selection matrix.
Determinant multiplicativity then gives every entry at once.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace MatrixPencil

variable {R : Type*} [CommRing R]

/-- Two-column Laplace expansion in increasing-pair coordinates. -/
theorem det_eq_pairing (A : Matrix (Fin 4) (Fin 4) R) :
    A.det = ∑ k, wedgeCoords exteriorPairs (A.col 0) (A.col 1) k *
      (orientation k * wedgeCoords exteriorPairs (A.col 2) (A.col 3) k.rev) := by
  rw [det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_six]
  norm_num [det_fin_three, wedgeCoords, orientation, exteriorPairs, Fin.rev, Fin.succAbove]
  ring

private def fourColumns (i j : Fin 6) : Fin 4 → Fin 4 :=
  ![(exteriorPairs i).1, (exteriorPairs i).2, (exteriorPairs j).1, (exteriorPairs j).2]

private theorem exterior_pairing_apply (A : Matrix (Fin 4) (Fin 4) R) (i j : Fin 6) :
    ((exteriorSquare A)ᵀ * (complementMatrix (R := R) * exteriorSquare A)) i j =
      (A.submatrix id (fourColumns i j)).det := by
  rw [det_eq_pairing, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [transpose_apply, complementMatrix_mul, exteriorSquare, secondMinors_apply,
    secondMinors_apply]
  rfl

/-- The exterior square preserves the wedge pairing up to determinant.
Singular input and characteristic two are included. -/
theorem exteriorSquare_pairing (A : Matrix (Fin 4) (Fin 4) R) :
    (exteriorSquare A)ᵀ * (complementMatrix * exteriorSquare A) = A.det • complementMatrix := by
  ext i j
  have hs : A * (1 : Matrix (Fin 4) (Fin 4) R).submatrix id (fourColumns i j) =
      A.submatrix id (fourColumns i j) :=
    mul_submatrix_one (Equiv.refl _) (fourColumns i j) A
  rw [exterior_pairing_apply, ← hs, det_mul, ← exterior_pairing_apply, exteriorSquare_one,
    transpose_one, one_mul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]

/-- The complementary matrix is an adjugate for the second minors. -/
theorem complementMatrix_exteriorSquare (A : Matrix (Fin 4) (Fin 4) R) :
    complementMatrix * (exteriorSquare A)ᵀ * complementMatrix * exteriorSquare A =
      A.det • (1 : Matrix (Fin 6) (Fin 6) R) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, exteriorSquare_pairing, Matrix.mul_smul,
    complementMatrix_sq]

/-- The integral antisymmetric compression has determinant pairing
`4 det(A)` in each of its six diagonal entries. -/
theorem integral_complement_pairing (A : Matrix (Fin 4) (Fin 4) R) :
    complementMatrix * ((2 : R) • exteriorSquare A)ᵀ * complementMatrix *
        ((2 : R) • exteriorSquare A) = (4 * A.det) • (1 : Matrix (Fin 6) (Fin 6) R) := by
  simp only [transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
    complementMatrix_exteriorSquare, smul_smul]
  congr 1
  ring

/-- The trace statistic reduced to a single determinant. -/
theorem trace_integral_complement_pairing (A : Matrix (Fin 4) (Fin 4) R) :
    trace (complementMatrix * ((2 : R) • exteriorSquare A)ᵀ * complementMatrix *
      ((2 : R) • exteriorSquare A)) = 24 * A.det := by
  rw [integral_complement_pairing, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  norm_num
  ring

end MatrixPencil
