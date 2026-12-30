/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.AlternatingCompression
public import QICLean.Algebra.MatrixPencil.LiftedSpan
public import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases

/-!
# Symmetric and alternating pairs in dimension four

The symmetric and alternating spaces follow the tensor criterion in
OpenAI, *Entanglement with zero distillable secret key in local dimension ten*
(27 September 2026), github.com/openai/math, commit
`adc7f1241b42e322a6451854ab7e4b4c146bf78a` (Apache 2.0).
Here we use integral bases without square roots.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace MatrixPencil

variable {R : Type*} [CommRing R]

/-- Coordinate index for an unordered pair with possible repetition. -/
def symmetricIndex : Matrix (Fin 4) (Fin 4) (Fin 10) :=
  !![0, 1, 2, 3;
      1, 4, 5, 6;
      2, 5, 7, 8;
      3, 6, 8, 9]

/-- Integral embedding of the ten monomials. Off-diagonal coefficients
are copied into both orders. -/
def symmetricEmbedding : Matrix (Fin 4 × Fin 4) (Fin 10) R :=
  of fun p j => if j = symmetricIndex p.1 p.2 then 1 else 0

/-- The embedding recovers the tensor square, with no normalizing factor. -/
theorem symmetricEmbedding_mulVec (x : Fin 4 → R) :
    symmetricEmbedding *ᵥ quadratic x = vecKronecker x x := by
  have h : ∀ p : Fin 4 × Fin 4,
      symmetricPairs (symmetricIndex p.1 p.2) = p ∨
      symmetricPairs (symmetricIndex p.1 p.2) = p.swap := by decide +kernel
  funext p
  simp only [mulVec, dotProduct, symmetricEmbedding, of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, quadratic, vecKronecker]
  rcases h p with hp | hp
  · rw [hp]
  · rw [hp, Prod.fst_swap, Prod.snd_swap, mul_comm]

/-- Increasing pairs in lexicographic order. -/
def exteriorPairs : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Sign of the ordering formed by a pair followed by its complement. -/
def orientation (i : Fin 6) : R := if i = 1 ∨ i = 4 then -1 else 1

/-- The sign is unchanged under exchange of the two pairs. -/
theorem orientation_rev (i : Fin 6) : orientation (R := R) i.rev = orientation i := by
  have h : ∀ j : Fin 6, (j.rev = 1 ∨ j.rev = 4) ↔ j = 1 ∨ j = 4 := by decide
  simp only [orientation, h]

/-- Signed permutation exchanging each pair with its complement. -/
def complementMatrix : Matrix (Fin 6) (Fin 6) R :=
  of fun i j => if j = i.rev then orientation i else 0

/-- The complementary permutation is symmetric. -/
theorem complementMatrix_transpose :
    (complementMatrix (R := R))ᵀ = complementMatrix := by
  ext i j
  simp only [transpose_apply, complementMatrix, of_apply]
  by_cases h : j = i.rev
  · simp [h, orientation_rev]
  · have hn : i ≠ j.rev := fun he => h (by rw [he, Fin.rev_rev])
    simp only [ite_eq_right h, ite_eq_right hn]

/-- Its adjoint agrees with its transpose. -/
theorem complementMatrix_conjTranspose [StarRing R] :
    (complementMatrix (R := R))ᴴ = complementMatrix := by
  refine Eq.trans ?_ complementMatrix_transpose
  ext i j
  simp [complementMatrix, orientation, apply_ite star]

/-- Left multiplication is signed row reversal. -/
theorem complementMatrix_mul {α : Type*} (A : Matrix (Fin 6) α R) (i : Fin 6) (j : α) :
    (complementMatrix (R := R) * A) i j = orientation i * A i.rev j := by
  simp [Matrix.mul_apply, complementMatrix, ite_mul]

/-- Complementation is involutive. -/
theorem complementMatrix_sq :
    (complementMatrix (R := R)) * complementMatrix = 1 := by
  ext i j
  rw [complementMatrix_mul]
  simp only [complementMatrix, of_apply, Fin.rev_rev, orientation_rev, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    by_cases hi : i = 1 ∨ i = 4 <;> simp [orientation, hi]
  · simp [h, Ne.symm h]

/-- The exterior square in the increasing-pair coordinates. -/
def exteriorSquare (A : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 6) (Fin 6) R :=
  secondMinors exteriorPairs exteriorPairs A

/-- The second minors of the identity form the identity. -/
theorem exteriorSquare_one :
    exteriorSquare (1 : Matrix (Fin 4) (Fin 4) R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exteriorSquare, secondMinors, exteriorPairs, Matrix.one_apply]

/-- The antisymmetric tensor representing a decomposable two-vector. -/
theorem alternatingColumns_wedge (x y : Fin 4 → R) :
    alternatingColumns exteriorPairs *ᵥ wedgeCoords exteriorPairs x y =
      vecKronecker x y - vecKronecker y x := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [mulVec, dotProduct, alternatingColumns, wedgeCoords, exteriorPairs,
      Fin.sum_univ_six] <;> ring

end MatrixPencil
