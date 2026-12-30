/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.DiagonalWeights

/-!
# A Schur test for overlapping matrix blocks

Each summand has a row mask and a column mask. The operator norm
of the sum is bounded by the geometric mean of the largest row and
column loads, with each block charged its operator norm. There is no
loss from the dimensions within a mask.
-/

@[expose] public section

open Finset Real
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] {A : ι → Matrix n n ℂ}
  {I : Finset ι} {L R : ι → Finset n} {a : ι → ℝ} {C D : ℝ}

/-- Schur bound using the operator norms of arbitrary overlapping blocks,
with separate row and column loads. -/
theorem norm_sum_le_of_masks
    (h : ∀ i ∈ I, ∀ x y, A i x y ≠ 0 → x ∈ L i ∧ y ∈ R i)
    (ha : ∀ i ∈ I, ‖A i‖ ≤ a i)
    (hl : ∀ x, ∑ i ∈ I with x ∈ L i, a i ≤ C) (hr : ∀ y, ∑ i ∈ I with y ∈ R i, a i ≤ D) :
    ‖∑ i ∈ I, A i‖ ≤ √C * √D := by
  let m (s : Finset n) (x : n) : ℝ := if x ∈ s then 1 else 0
  refine norm_sum_le_of_diagonal_weights (L := fun i ↦ m (L i)) (R := fun i ↦ m (R i))
    (a := a) ?_ ?_ ?_
  · intro i hi
    refine ⟨A i, ha i hi, fun x y ↦ ?_⟩
    by_cases hb : A i x y = 0
    · simp [hb]
    simp [m, (h i hi x y hb).1, (h i hi x y hb).2]
  · intro x
    simpa only [m, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), mul_ite, mul_one, mul_zero,
      sum_filter] using hl x
  intro x
  simpa only [m, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), mul_ite, mul_one, mul_zero,
    sum_filter] using hr x

/-- For square masks only the largest load of a single coordinate matters. -/
theorem norm_sum_le_of_mask
    (h : ∀ i ∈ I, ∀ x y, A i x y ≠ 0 → x ∈ L i ∧ y ∈ L i)
    (ha : ∀ i ∈ I, ‖A i‖ ≤ a i) (hC : 0 ≤ C)
    (hl : ∀ x, ∑ i ∈ I with x ∈ L i, a i ≤ C) :
    ‖∑ i ∈ I, A i‖ ≤ C :=
  (norm_sum_le_of_masks h ha hl hl).trans_eq (mul_self_sqrt hC)

end Matrix
