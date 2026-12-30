/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Eigenvalue.CommutatorPowers
public import QICLean.Analysis.Norm.SkewMultiplier
import QICLean.Analysis.Real.IntervalFactors

/-!
# Common starting state for diagonal field derivatives

Each summand preserves its own partition into sectors. The operator
norm of the iterated derivative of the sum can be bounded by moving
from one common basis state to one state per allowed sector.
-/

@[expose] public section

open Finset GaussianFilter
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

/-- Diagonal field derivatives act by entrywise powers of differences. -/
theorem commutatorCLM_pow_diagonal_apply (f : n → ℂ) (A : Mat) (k : ℕ) (x y : n) :
    (commutatorCLM (diagonal f) ^ k) A x y = (f x - f y) ^ k * A x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [commutatorCLM_pow_succ_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, ih, pow_succ']
    ring

variable [Fintype ι] {A : ι → Matrix n n ℂ} {S : ι → n → Finset n}

/-- **One initial state for all summands.** For each term, take any
sector description `Sᵢ` constant along its nonzero entries and containing
each input. The final states can then be restricted to those sectors. -/
theorem exists_common_sector_response [Nonempty n]
    (hs : ∀ i x, x ∈ S i x) (ha : ∀ i x y, A i x y ≠ 0 → S i x = S i y)
    (f : n → ℝ) (k : ℕ) :
    ∃ x, ∃ y : ι → n, (∀ i, y i ∈ S i x) ∧
      ‖(commutatorCLM (diagonal fun x ↦ (f x : ℂ)) ^ k) (∑ i, A i)‖ ≤
        ∑ i, ‖A i‖ * |f x - f (y i)| ^ k := by
  classical
  choose u v he hg using fun i ↦ Real.exists_interval_factors f (hs i)
  let b (i : ι) (x : n) := u i x ^ 2 + v i x ^ 2
  let c (x : n) := ∑ i, ‖A i‖ * b i x ^ k
  obtain ⟨x, _, hx⟩ := exists_max_image univ c univ_nonempty
  choose y hy hy' using fun i ↦ hg i x
  refine ⟨x, y, hy, le_trans ?_ (show c x ≤ _ from sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hy' i) k)
      (norm_nonneg _))⟩
  rw [map_sum]
  refine norm_sum_le_of_skew_schur (A := A) (r := u) (s := v) (k := k)
    ?_ (by unfold c b; positivity) (fun z ↦ hx z (mem_univ _))
  intro i _ a d
  rw [commutatorCLM_pow_diagonal_apply]
  by_cases h : A i a d = 0
  · rw [h, mul_zero, mul_zero]
  rw [he i a d (ha i a d h), Complex.ofReal_sub]

/-- Uniform version allowing any collection of sector-preserving terms. -/
theorem norm_commutatorCLM_pow_sum_le_of_sectors
    (hs : ∀ i x, x ∈ S i x) (ha : ∀ i x y, A i x y ≠ 0 → S i x = S i y)
    {f : n → ℝ} {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hl : ∀ x, ∀ y : ι → n, (∀ i, y i ∈ S i x) → ∑ i, ‖A i‖ * |f x - f (y i)| ^ k ≤ C) :
    ‖(commutatorCLM (diagonal fun x ↦ (f x : ℂ)) ^ k) (∑ i, A i)‖ ≤ C := by
  rcases isEmpty_or_nonempty n with h | h
  · rw [Subsingleton.elim ((commutatorCLM _ ^ k) _) (0 : Mat), norm_zero]
    exact hC
  obtain ⟨x, y, hy, hr⟩ := exists_common_sector_response hs ha f k
  exact hr.trans (hl x y hy)

end Matrix
