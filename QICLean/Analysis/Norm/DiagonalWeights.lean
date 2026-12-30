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
# Operator sums with diagonal weights

Factor a different pair of real diagonal weights from every summand.
The square load on each coordinate gives a dimension-free norm bound,
including for noninvertible diagonal weights.
-/

@[expose] public section

open Finset Real
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] {A : ι → Matrix n n ℂ}
  {I : Finset ι} {L R : ι → n → ℝ} {a : ι → ℝ} {C D : ℝ}
local notation "E" => EuclideanSpace ℂ n
local notation "T" => toEuclideanCLM (n := n) (𝕜 := ℂ)

private noncomputable def weighted (u : n → ℝ) (x : E) : E :=
  WithLp.toLp 2 (fun i ↦ (u i : ℂ) * x i)

private theorem weighted_inner {B P : Matrix n n ℂ} {l r : n → ℝ}
    (h : ∀ i j, B i j = (l i : ℂ) * P i j * (r j : ℂ)) (x y : E) :
    ⟪x, T B y⟫_ℂ = ⟪weighted l x, T P (weighted r y)⟫_ℂ := by
  rw [inner_toEuclideanCLM_eq_dotProduct, inner_toEuclideanCLM_eq_dotProduct]
  simp only [dotProduct, mulVec, weighted, WithLp.ofLp_toLp, Pi.star_apply,
    Finset.mul_sum, star_mul, Complex.star_def, Complex.conj_ofReal, h]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

omit [DecidableEq n] in
private theorem weighted_sum (hl : ∀ x, ∑ i ∈ I, a i * (L i x) ^ 2 ≤ C)
    (x : E) (hx : ‖x‖ = 1) :
    ∑ i ∈ I, a i * ‖weighted (L i) x‖ ^ 2 ≤ C := by
  calc
    _ = ∑ y, (∑ i ∈ I, a i * (L i y) ^ 2) * ‖x y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, weighted, Finset.mul_sum, sum_mul, norm_mul,
        mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc]
      rw [sum_comm]
    _ ≤ ∑ y, C * ‖x y‖ ^ 2 :=
      sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hl y) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, hx, one_pow, mul_one]

/-- A weighted operator Cauchy--Schwarz estimate. A term factors as
`diag Lᵢ · Bᵢ · diag Rᵢ` with `‖Bᵢ‖ ≤ aᵢ`. Bound the sum using only
the largest squared row and column loads. -/
theorem norm_sum_le_of_diagonal_weights
    (h : ∀ i ∈ I, ∃ B : Matrix n n ℂ, ‖B‖ ≤ a i ∧
      ∀ x y, A i x y = (L i x : ℂ) * B x y * (R i y : ℂ))
    (hl : ∀ x, ∑ i ∈ I, a i * (L i x) ^ 2 ≤ C)
    (hr : ∀ y, ∑ i ∈ I, a i * (R i y) ^ 2 ≤ D) :
    ‖∑ i ∈ I, A i‖ ≤ √C * √D := by
  choose! P hb he using h
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity) fun x y hx hy ↦ ?_
  have hn (i : ι) (hi : i ∈ I) : 0 ≤ a i := (norm_nonneg _).trans (hb i hi)
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_inner_symm, map_sum, _root_.sum_apply, inner_sum]
  refine (norm_sum_le _ _).trans ?_
  let f (i : ι) := √(a i) * ‖weighted (L i) y‖
  let g (i : ι) := √(a i) * ‖weighted (R i) x‖
  have hf : ∑ i ∈ I, (f i) ^ 2 ≤ C := by
    refine le_trans (le_of_eq ?_) (weighted_sum hl y hy)
    exact sum_congr rfl fun i hi ↦ by unfold f; rw [mul_pow, sq_sqrt (hn i hi)]
  have hg : ∑ i ∈ I, (g i) ^ 2 ≤ D := by
    refine le_trans (le_of_eq ?_) (weighted_sum hr x hx)
    exact sum_congr rfl fun i hi ↦ by unfold g; rw [mul_pow, sq_sqrt (hn i hi)]
  refine le_trans ?_ ((sum_mul_le_sqrt_mul_sqrt I f g).trans ?_)
  · refine sum_le_sum fun i hi ↦ ?_
    rw [weighted_inner (he i hi)]
    refine (norm_inner_toEuclideanCLM_le _ _ _).trans ?_
    unfold f g
    rw [mul_mul_mul_comm, mul_self_sqrt (hn i hi), ← mul_assoc]
    gcongr
    exact hb i hi
  exact mul_le_mul (sqrt_le_sqrt hf) (sqrt_le_sqrt hg) (sqrt_nonneg _) (sqrt_nonneg _)

end Matrix
