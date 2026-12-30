/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.MatrixPencil.LineCoordinates
public import QICLean.Algebra.MatrixPencil.LineEliminant
public import QICLean.Algebra.MatrixPencil.PolynomialBlocks

/-!
# Singular directions of the second pencil

The line has a common null vector. For the other sixteen directions,
the degrees of the polynomials have been chosen so that only two
reduction steps are needed for each of the six kernel equations.
-/

@[expose] public section

open Polynomial Matrix

namespace MatrixPencil.Line

open IntHorner

/-- Coefficient list of one row of the product of the pencil with the
parametrized vector. -/
def kernelEquation (r : Fin 6) : List ℤ :=
  blockProduct blocksZ inputCoeffs kernelCoeffs r

/-- Correctness of the polynomial representation of the six rows. -/
theorem value_kernelEquation {R : Type*} [CommRing R] (t : R) (r : Fin 6) :
    value t (kernelEquation r) = (pencil (inputPoint t) *ᵥ kernelPoint t) r :=
  value_blockProduct t blocksZ inputCoeffs kernelCoeffs r

private theorem equation_width :
    ∀ r : Fin 6, (kernelEquation r).length = lowerTerms.length + 2 := by decide +kernel

private theorem equation_remainders :
    ∀ r : Fin 6, reduce leading lowerTerms (kernelEquation r) 2 =
      List.replicate lowerTerms.length 0 := by decide +kernel

/-- Every root of the primitive equation gives an exact kernel identity. -/
theorem pencil_mulVec_kernelPoint {K : Type*} [Field K] [CharZero K] {t : K}
    (ht : (leading : K) * t ^ 16 = value t lowerTerms) :
    pencil (inputPoint t) *ᵥ kernelPoint t = 0 := by
  ext r
  rw [← value_kernelEquation, Pi.zero_apply]
  exact value_eq_zero_of_reduce (by decide : leading ≠ 0)
    (h := lowerTerms) ht (equation_width r) (equation_remainders r)

/-- All directions on the coordinate line share the same kernel vector. -/
theorem pencil_line_mulVec {R : Type*} [CommRing R] (a b : R) :
    pencil ![a, b, 0, 0] *ᵥ Pi.single 3 1 = 0 := by
  ext r
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp [pencil, Fin.sum_univ_succ, blocks, blocksZ,
      Matrix.col, Matrix.add_apply, Matrix.smul_apply]

end MatrixPencil.Line
