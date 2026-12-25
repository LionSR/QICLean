/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Tactic.Ring

/-!
# Powers of Hadamard squares of nonnegative matrices

Let `P` be a finite nonnegative matrix and let `P ⊙ P` be its
Hadamard square. Powers of the Hadamard square satisfy the entrywise estimate
$$
  ((P \odot P)^k)_{ij} \leq ((P^k)_{ij})^2.
$$

## Main results

* `Matrix.pow_apply_le_pow_apply_of_nonneg_of_le`: entrywise domination is
  preserved by matrix powers.
* `Matrix.pow_hadamard_self_apply_le_sq_pow_apply`: the entrywise power estimate.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If two nonnegative real square matrices satisfy `S i j ≤ H i j` for every
entry, then the same entrywise inequality holds for every pair of corresponding
matrix powers. -/
theorem pow_apply_le_pow_apply_of_nonneg_of_le
    {S H : Matrix n n ℝ} (hS : ∀ i j, 0 ≤ S i j)
    (hSH : ∀ i j, S i j ≤ H i j) (k : ℕ) (i j : n) :
    (S ^ k) i j ≤ (H ^ k) i j := by
  have hH : ∀ i j, 0 ≤ H i j := fun i j ↦ (hS i j).trans (hSH i j)
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_le_sum
    intro x _hx
    exact mul_le_mul (ih i x) (hSH x j) (hS x j)
      (Matrix.pow_apply_nonneg hH k i x)

/-- For a nonnegative real matrix `P`, every entry of `(P ⊙ P) ^ k` is at
most the square of the corresponding entry of `P ^ k`.

The induction step first bounds each product in the matrix multiplication and
then applies the inequality `∑ xᵢ² ≤ (∑ xᵢ)²` to the nonnegative
summands of the corresponding entry of `P ^ (k + 1)`. -/
theorem pow_hadamard_self_apply_le_sq_pow_apply
    {P : Matrix n n ℝ} (hP : ∀ i j, 0 ≤ P i j) (k : ℕ) (i j : n) :
    ((P ⊙ P) ^ k) i j ≤ ((P ^ k) i j) ^ 2 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  | succ k ih =>
    rw [show (P ⊙ P) ^ (k + 1) = (P ⊙ P) ^ k * (P ⊙ P) by rw [pow_succ],
      show P ^ (k + 1) = P ^ k * P by rw [pow_succ]]
    simp only [Matrix.mul_apply, Matrix.hadamard_apply]
    calc
      ∑ x, ((P ⊙ P) ^ k) i x * (P x j * P x j) ≤
          ∑ x, ((P ^ k) i x * P x j) ^ 2 := by
        apply Finset.sum_le_sum
        intro x _hx
        calc
          ((P ⊙ P) ^ k) i x * (P x j * P x j) ≤
              ((P ^ k) i x) ^ 2 * (P x j * P x j) :=
            mul_le_mul_of_nonneg_right (ih i x) (mul_self_nonneg (P x j))
          _ = ((P ^ k) i x * P x j) ^ 2 := by ring
      _ ≤ (∑ x, (P ^ k) i x * P x j) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun x _ ↦
          mul_nonneg (Matrix.pow_apply_nonneg hP k i x) (hP x j)

end Matrix
