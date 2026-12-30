/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.DiagonalWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Schur multipliers from real two-dimensional vectors

The alternating area of two unit vectors defines a contractive
Schur multiplier. For unrestricted vectors one can factor out a
diagonal weight at each end, also for every entrywise power.
-/

@[expose] public section

open Finset Real
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] {u v : n → ℝ}
local notation "Mat" => Matrix n n ℂ

/-- The determinant of two vectors in the closed unit disk acts
entrywise as an operator-norm contraction. -/
theorem norm_skew_schur_le (h : ∀ x, u x ^ 2 + v x ^ 2 ≤ 1) (A : Mat) :
    ‖(of fun x y ↦ ((u x * v y - v x * u y : ℝ) : ℂ) * A x y : Mat)‖ ≤ ‖A‖ := by
  let l (b : Bool) := if b then u else v
  let r (b : Bool) := if b then v else u
  let P (b : Bool) := if b then A else -A
  let E (b : Bool) : Mat := of fun x y ↦ (l b x : ℂ) * P b x y * (r b y : ℂ)
  have he : (of fun x y ↦ ((u x * v y - v x * u y : ℝ) : ℂ) * A x y : Mat) = ∑ b, E b := by
    ext x y
    simp [E, P, l, r]
    ring
  rw [he]
  refine le_trans ?_ (mul_self_sqrt (norm_nonneg A)).le
  refine norm_sum_le_of_diagonal_weights (a := fun _ ↦ ‖A‖) (L := l) (R := r)
    (fun b _ ↦ ⟨P b, by cases b <;> simp [P], fun x y ↦ rfl⟩) ?_ ?_
  · intro x
    simpa [l, Fintype.sum_bool, ← mul_add] using mul_le_of_le_one_right (norm_nonneg A) (h x)
  intro x
  simpa [r, Fintype.sum_bool, ← mul_add, add_comm] using
    mul_le_of_le_one_right (norm_nonneg A) (h x)

private theorem disk_factors (s t : ℝ) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 ∧ √(s ^ 2 + t ^ 2) * a = s ∧ √(s ^ 2 + t ^ 2) * b = t := by
  rcases (add_nonneg (sq_nonneg s) (sq_nonneg t)).eq_or_lt with h | h
  · have hs : s = 0 := by nlinarith [sq_nonneg t]
    have ht : t = 0 := by nlinarith [sq_nonneg s]
    exact ⟨0, 0, by norm_num, by simp [hs], by simp [ht]⟩
  have h₀ := (sqrt_pos.mpr h).ne'
  refine ⟨s / √(s ^ 2 + t ^ 2), t / √(s ^ 2 + t ^ 2), ?_,
    mul_div_cancel₀ _ h₀, mul_div_cancel₀ _ h₀⟩
  rw [div_pow, div_pow, ← add_div, sq_sqrt h.le, div_self h.ne']

/-- Extract a diagonal weight to the power `k` on both sides of a
contraction. The factors can vanish. -/
theorem exists_skew_schur_factor (r s : n → ℝ) (A : Mat) (k : ℕ) :
    ∃ B : Mat, ‖B‖ ≤ ‖A‖ ∧ ∀ x y,
      ((r x * s y - s x * r y : ℝ) : ℂ) ^ k * A x y =
        ((√(r x ^ 2 + s x ^ 2) ^ k : ℝ) : ℂ) * B x y *
          ((√(r y ^ 2 + s y ^ 2) ^ k : ℝ) : ℂ) := by
  choose u v h he hf using fun x ↦ disk_factors (r x) (s x)
  let d (x : n) := √(r x ^ 2 + s x ^ 2)
  let p (x y : n) := ((u x * v y - v x * u y : ℝ) : ℂ)
  have hp (x y : n) : ((r x * s y - s x * r y : ℝ) : ℂ) =
      (d x : ℂ) * p x y * (d y : ℂ) := by
    unfold p
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by
      calc
        _ = (d x * u x) * (d y * v y) - (d x * v x) * (d y * u y) := by
          simp only [d, he, hf]
        _ = _ := by ring)
  induction k with
  | zero => exact ⟨A, le_rfl, fun x y ↦ by simp⟩
  | succ k ih =>
    obtain ⟨B, hb, he⟩ := ih
    refine ⟨of fun x y ↦ p x y * B x y, (norm_skew_schur_le h B).trans hb, fun x y ↦ ?_⟩
    rw [of_apply, pow_succ', mul_assoc, he, hp]
    change _ = ((d x ^ (k + 1) : ℝ) : ℂ) * _ * ((d y ^ (k + 1) : ℝ) : ℂ)
    simp only [Complex.ofReal_pow, Complex.ofReal_mul, pow_succ', d]
    ring

/-- Coordinatewise squared lengths account for the norms of many
entrywise multipliers at once. -/
theorem norm_sum_le_of_skew_schur {I : Finset ι} {A B : ι → Matrix n n ℂ}
    {r s : ι → n → ℝ} {k : ℕ} {C : ℝ}
    (h : ∀ i ∈ I, ∀ x y, B i x y =
      ((r i x * s i y - s i x * r i y : ℝ) : ℂ) ^ k * A i x y)
    (hC : 0 ≤ C) (hl : ∀ x, ∑ i ∈ I, ‖A i‖ * (r i x ^ 2 + s i x ^ 2) ^ k ≤ C) :
    ‖∑ i ∈ I, B i‖ ≤ C := by
  let d (i) (x) := √(r i x ^ 2 + s i x ^ 2) ^ k
  have hd (x) : ∑ i ∈ I, ‖A i‖ * (d i x) ^ 2 ≤ C := by
    refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_)) (hl x)
    unfold d
    rw [pow_right_comm (√(r i x ^ 2 + s i x ^ 2)), sq_sqrt (by positivity)]
  refine (norm_sum_le_of_diagonal_weights ?_ hd hd).trans_eq (mul_self_sqrt hC)
  intro i hi
  obtain ⟨P, hp, he⟩ := exists_skew_schur_factor (r i) (s i) (A i) k
  exact ⟨P, hp, fun x y ↦ (h i hi x y).trans (he x y)⟩

end Matrix
