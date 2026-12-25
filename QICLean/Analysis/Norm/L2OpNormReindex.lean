/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QICLean.Init.EmptyIndex
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Relabelling indices preserves the Euclidean operator norm

Relabelling the rows and the columns of a rectangular complex matrix through two equivalences
preserves its `L²` operator norm.

## Main results

* `Matrix.l2_opNorm_reindex`
-/

@[expose] public section

section L2Reindex

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem Matrix.l2_opNorm_reindex_le {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (e : m ≃ m') (f : n ≃ n') (A : Matrix m n ℂ) :
    ‖reindex e f A‖ ≤ ‖A‖ := by
  refine l2_opNorm_le_of_forall (norm_nonneg _) fun v => ?_
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 fun j => v (f j))
  have hv : ‖(WithLp.toLp 2 fun j => v (f j) : EuclideanSpace ℂ n)‖ =
      ‖(EuclideanSpace.equiv n' ℂ).symm v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    exact Equiv.sum_comp f (fun j => ‖v j‖ ^ 2)
  have hA : ‖(EuclideanSpace.equiv m' ℂ).symm (reindex e f A *ᵥ v)‖ =
      ‖(WithLp.toLp 2 (A *ᵥ fun j => v (f j)) : EuclideanSpace ℂ m)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    refine (Equiv.sum_comp e fun i' => ‖(reindex e f A *ᵥ v) i'‖ ^ 2).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [reindex_apply, mulVec, dotProduct, submatrix_apply]
    congr 2; rw [← Equiv.sum_comp f]; simp
  rw [hA, ← hv]; exact h

/-- Relabelling the rows and the columns of a rectangular matrix through two equivalences
preserves the `L²` operator norm. -/
theorem Matrix.l2_opNorm_reindex {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (e : m ≃ m') (f : n ≃ n') (A : Matrix m n ℂ) :
    ‖reindex e f A‖ = ‖A‖ :=
  le_antisymm (l2_opNorm_reindex_le e f A) <| by
    simpa [reindex_apply] using l2_opNorm_reindex_le e.symm f.symm (reindex e f A)

end L2Reindex
