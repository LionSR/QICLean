/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Analysis.Norm.ApproximateProjector
import Mathlib.Analysis.Real.Sqrt

/-!
# A Schur test for overlapping matrix blocks

Each summand has a row mask and a column mask. The operator norm
of the sum is bounded by the geometric mean of the largest row and
column loads, with each block charged its operator norm. There is no
loss from the dimensions within a mask.
-/

@[expose] public section

open Finset Real
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] {A : ι → Matrix n n ℂ}
  {I : Finset ι} {L R : ι → Finset n} {a : ι → ℝ} {C D : ℝ}
local notation "E" => EuclideanSpace ℂ n
local notation "T" => toEuclideanCLM (n := n) (𝕜 := ℂ)

private noncomputable def onlyOn (S : Finset n) (x : E) : E :=
  WithLp.toLp 2 (fun i ↦ if i ∈ S then x i else 0)

private theorem onlyOn_inner {B : Matrix n n ℂ} {S U : Finset n}
    (h : ∀ i j, B i j ≠ 0 → i ∈ S ∧ j ∈ U) (x y : E) :
    ⟪x, T B y⟫_ℂ = ⟪onlyOn S x, T B (onlyOn U y)⟫_ℂ := by
  rw [inner_toEuclideanCLM_eq_dotProduct, inner_toEuclideanCLM_eq_dotProduct]
  simp only [dotProduct, mulVec, onlyOn, WithLp.ofLp_toLp, Pi.star_apply, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases hb : B i j = 0
  · simp [hb]
  simp [(h i j hb).1, (h i j hb).2]

private theorem onlyOn_sum (hl : ∀ x, ∑ i ∈ I with x ∈ L i, a i ≤ C)
    (x : E) (hx : ‖x‖ = 1) :
    ∑ i ∈ I, a i * ‖onlyOn (L i) x‖ ^ 2 ≤ C := by
  calc
    _ = ∑ y, (∑ i ∈ I with y ∈ L i, a i) * ‖x y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, onlyOn, Finset.mul_sum,
        sum_filter, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun y _ ↦ sum_congr rfl fun i _ ↦ ?_
      split <;> simp
    _ ≤ ∑ y, C * ‖x y‖ ^ 2 :=
      sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hl y) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, hx, one_pow, mul_one]

/-- Schur bound using the operator norms of arbitrary overlapping blocks,
with separate row and column loads. -/
theorem norm_sum_le_of_masks
    (h : ∀ i ∈ I, ∀ x y, A i x y ≠ 0 → x ∈ L i ∧ y ∈ R i)
    (ha : ∀ i ∈ I, ‖A i‖ ≤ a i)
    (hl : ∀ x, ∑ i ∈ I with x ∈ L i, a i ≤ C) (hr : ∀ y, ∑ i ∈ I with y ∈ R i, a i ≤ D) :
    ‖∑ i ∈ I, A i‖ ≤ √C * √D := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity) fun x y hx hy ↦ ?_
  have hn (i : ι) (hi : i ∈ I) : 0 ≤ a i := (norm_nonneg _).trans (ha i hi)
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_inner_symm, map_sum, _root_.sum_apply, inner_sum]
  refine (norm_sum_le _ _).trans ?_
  let f (i : ι) := √(a i) * ‖onlyOn (L i) y‖
  let g (i : ι) := √(a i) * ‖onlyOn (R i) x‖
  have hf : ∑ i ∈ I, (f i) ^ 2 ≤ C := by
    refine le_trans (le_of_eq ?_) (onlyOn_sum hl y hy)
    exact sum_congr rfl fun i hi ↦ by unfold f; rw [mul_pow, sq_sqrt (hn i hi)]
  have hg : ∑ i ∈ I, (g i) ^ 2 ≤ D := by
    refine le_trans (le_of_eq ?_) (onlyOn_sum hr x hx)
    exact sum_congr rfl fun i hi ↦ by unfold g; rw [mul_pow, sq_sqrt (hn i hi)]
  refine le_trans ?_ ((sum_mul_le_sqrt_mul_sqrt I f g).trans ?_)
  · refine sum_le_sum fun i hi ↦ ?_
    rw [onlyOn_inner (h i hi)]
    refine (norm_inner_toEuclideanCLM_le _ _ _).trans ?_
    unfold f g
    rw [mul_mul_mul_comm, mul_self_sqrt (hn i hi), ← mul_assoc]
    gcongr
    exact ha i hi
  exact mul_le_mul (sqrt_le_sqrt hf) (sqrt_le_sqrt hg) (sqrt_nonneg _) (sqrt_nonneg _)

/-- For square masks only the largest load of a single coordinate matters. -/
theorem norm_sum_le_of_mask
    (h : ∀ i ∈ I, ∀ x y, A i x y ≠ 0 → x ∈ L i ∧ y ∈ L i)
    (ha : ∀ i ∈ I, ‖A i‖ ≤ a i) (hC : 0 ≤ C)
    (hl : ∀ x, ∑ i ∈ I with x ∈ L i, a i ≤ C) :
    ‖∑ i ∈ I, A i‖ ≤ C :=
  (norm_sum_le_of_masks h ha hl hl).trans_eq (mul_self_sqrt hC)

end Matrix
