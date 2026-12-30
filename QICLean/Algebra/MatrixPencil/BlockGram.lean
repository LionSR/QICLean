/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.MatrixPencil.PencilCoordinates
public import Mathlib.Data.Matrix.Basic

/-!
# Symmetric Gram blocks for the integer pencil

An exact integral check proves symmetry in the two input slots,
hence symmetry in both pairs of indices. The first block is a
scaled isometry. Both identities transfer to every commutative ring.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace MatrixPencil

set_option maxRecDepth 8000 in
private theorem blocksZ_symm :
    ∀ i j, (blocksZ i)ᵀ * blocksZ j = (blocksZ j)ᵀ * blocksZ i := by
  decide +kernel

private theorem blocksZ_first : (blocksZ 0)ᵀ * blocksZ 0 = (36 : ℤ) • (1 : Matrix _ _ ℤ) := by
  decide +kernel

variable {R : Type*} [CommRing R]

/-- Interchanging blocks has no effect on the cross Gram matrix. -/
theorem blocks_symm (i j : Fin 4) :
    (blocks (R := R) i)ᵀ * blocks j = (blocks j)ᵀ * blocks i := by
  have h := congrArg (fun A => A.map (Int.castRingHom R)) (blocksZ_symm i j)
  simp only [Matrix.map_mul] at h
  exact h

/-- Each cross Gram matrix is symmetric as well. -/
theorem blocks_gram_transpose (i j : Fin 4) :
    ((blocks (R := R) i)ᵀ * blocks j)ᵀ = (blocks i)ᵀ * blocks j := by
  rw [transpose_mul, transpose_transpose, blocks_symm]

/-- The first input yields a scalar Gram matrix. -/
theorem blocks_first :
    (blocks (R := R) 0)ᵀ * blocks 0 = (36 : R) • (1 : Matrix (Fin 4) (Fin 4) R) := by
  have h := congrArg (fun A => A.map (Int.castRingHom R)) blocksZ_first
  simp only [Matrix.map_mul] at h
  exact h.trans (by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split <;> simp)

end MatrixPencil
