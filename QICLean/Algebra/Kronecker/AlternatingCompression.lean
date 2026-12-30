/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.Vectors

/-!
# Antisymmetric compression and second minors

The compression identity works over any commutative ring. Pairs may
repeat, have either orientation, or include diagonal entries. No
invertibility, division by two or orthonormalization is required.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Matrix

variable {α β ι κ R : Type*} [CommRing R]

/-- Column `i` is the difference of the two ordered tensors of `p i`. -/
def alternatingColumns [DecidableEq α] (p : ι → α × α) : Matrix (α × α) ι R :=
  of fun z i => (if z = p i then 1 else 0) - (if z = (p i).swap then 1 else 0)

/-- Matrix of all selected second minors, with the chosen orientations. -/
def secondMinors (p : ι → α × α) (q : κ → β × β) (A : Matrix α β R) : Matrix ι κ R :=
  of fun i j => A (p i).1 (q j).1 * A (p i).2 (q j).2 -
    A (p i).1 (q j).2 * A (p i).2 (q j).1

/-- Alternating coordinates of two vectors. -/
def wedgeCoords (p : ι → α × α) (x y : α → R) : ι → R :=
  fun i => x (p i).1 * y (p i).2 - x (p i).2 * y (p i).1

/-- A second minor is a wedge coordinate of two columns. -/
theorem secondMinors_apply (p : ι → α × α) (q : κ → β × β) (A : Matrix α β R) (i : ι) (j : κ) :
    secondMinors p q A i j = wedgeCoords p (A.col (q j).1) (A.col (q j).2) i := by
  simp only [secondMinors, of_apply, wedgeCoords, col_apply]
  rw [mul_comm (A (p i).1 (q j).2)]

/-- The coefficient matrix is real in any star ring. -/
theorem alternatingColumns_conjTranspose [StarRing R] [DecidableEq α] (p : ι → α × α) :
    (alternatingColumns (R := R) p)ᴴ = (alternatingColumns p)ᵀ := by
  ext i z
  simp [alternatingColumns, apply_ite star]

variable [DecidableEq α] [Fintype α]

/-- Compression on the left subtracts the two rows. -/
theorem alternatingColumns_transpose_mul (p : ι → α × α) (A : Matrix (α × α) β R)
    (i : ι) (j : β) :
    ((alternatingColumns (R := R) p)ᵀ * A) i j = A (p i) j - A (p i).swap j := by
  simp [Matrix.mul_apply, alternatingColumns, sub_mul, ite_mul, Finset.sum_sub_distrib]

/-- Compression on the right subtracts the two columns. -/
theorem mul_alternatingColumns (p : ι → α × α) (A : Matrix β (α × α) R) (i : β) (j : ι) :
    (A * alternatingColumns (R := R) p) i j = A i (p j) - A i (p j).swap := by
  simp [Matrix.mul_apply, alternatingColumns, mul_sub, mul_ite, Finset.sum_sub_distrib]

/-- A transposed alternating embedding reads off the wedge coordinates. -/
theorem alternatingColumns_transpose_mulVec (p : ι → α × α) (x y : α → R) :
    (alternatingColumns p)ᵀ *ᵥ vecKronecker x y = wedgeCoords p x y := by
  funext i
  simp [mulVec, dotProduct, alternatingColumns, sub_mul, ite_mul, Finset.sum_sub_distrib,
    vecKronecker, wedgeCoords]

/-- The integral version of exterior-square compression, including the
factor of two from the two orientations. -/
theorem alternatingColumns_kronecker [DecidableEq β] [Fintype β]
    (p : ι → α × α) (q : κ → β × β) (A : Matrix α β R) :
    (alternatingColumns p)ᵀ * (A ⊗ₖ A) * alternatingColumns q = (2 : R) • secondMinors p q A := by
  ext i j
  rw [mul_alternatingColumns, alternatingColumns_transpose_mul, alternatingColumns_transpose_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, secondMinors, of_apply, kroneckerMap_apply,
    Prod.fst_swap, Prod.snd_swap]
  ring

end Matrix
