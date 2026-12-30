/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An alternating factorization of differences on an interval

On an interval with midpoint `c` and radius `a`, the coordinates
`((t-c)/√a, √a)` recover differences by determinants. Their squared
length is bounded by the larger distance to an endpoint. Degenerate
intervals need no separate convention.
-/

@[expose] public section

open Finset

namespace Real

variable {X : Type*} {a s t : ℝ}

/-- The quadratic majorant obtained by factoring the diameter.
It is no larger than the maximum possible displacement from `t`. -/
theorem sq_interval_factor_le (ht : |t| ≤ a) :
    (t / √a) ^ 2 + √a ^ 2 ≤ a + |t| := by
  have ha := (abs_nonneg t).trans ht
  rw [div_pow, sq_sqrt ha, add_comm]
  refine add_le_add le_rfl ?_
  rcases ha.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact abs_nonneg _
  rw [div_le_iff₀ h, ← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

/-- Alternating product of the two real coordinates. -/
theorem interval_factor_sub (hs : |s| ≤ a) (ht : |t| ≤ a) :
    s / √a * √a - √a * (t / √a) = s - t := by
  rcases ((abs_nonneg s).trans hs).eq_or_lt with h | h
  · have hs' := abs_nonpos_iff.mp (hs.trans_eq h.symm)
    have ht' := abs_nonpos_iff.mp (ht.trans_eq h.symm)
    simp [hs', ht']
  have hn := (sqrt_pos.mpr h).ne'
  rw [div_mul_cancel₀ _ hn, mul_div_cancel₀ _ hn]

/-- A universal choice of two coordinates for each site of a collection
of finite sets. Equal sets give the same interval, and the squared length
is paid by one actual displacement within that set. -/
theorem exists_interval_factors (f : X → ℝ) {S : X → Finset X} (h : ∀ x, x ∈ S x) :
    ∃ u v : X → ℝ, (∀ x y, S x = S y → u x * v y - v x * u y = f x - f y) ∧
      ∀ x, ∃ y ∈ S x, u x ^ 2 + v x ^ 2 ≤ |f x - f y| := by
  classical
  let D := {Y : Finset X // Y.Nonempty}
  choose p hp hl using fun Y : D ↦ exists_min_image Y.val f Y.property
  choose q hq hr using fun Y : D ↦ exists_max_image Y.val f Y.property
  let Y (x) : D := ⟨S x, x, h x⟩
  let c (Z : D) := (f (q Z) + f (p Z)) / 2
  let a (Z : D) := (f (q Z) - f (p Z)) / 2
  let t (x : X) := f x - c (Y x)
  have ht (x) : |t x| ≤ a (Y x) := by
    have h₁ := hl (Y x) x (h x)
    have h₂ := hr (Y x) x (h x)
    unfold t a c
    rw [abs_le]
    constructor <;> linarith
  refine ⟨fun x ↦ t x / √(a (Y x)), fun x ↦ √(a (Y x)), ?_, fun x ↦ ?_⟩
  · intro x y hxy
    have he : Y x = Y y := Subtype.ext hxy
    dsimp only
    have hu : |t x| ≤ a (Y y) := he ▸ ht x
    rw [he, interval_factor_sub hu (ht y)]
    unfold t
    rw [he]
    ring
  by_cases hs : 0 ≤ t x
  · refine ⟨p (Y x), hp _, (sq_interval_factor_le (ht x)).trans ?_⟩
    rw [abs_of_nonneg hs, abs_of_nonneg (sub_nonneg.mpr (hl (Y x) x (h x)))]
    unfold a t c
    linarith
  refine ⟨q (Y x), hq _, (sq_interval_factor_le (ht x)).trans ?_⟩
  rw [abs_of_neg (lt_of_not_ge hs), abs_of_nonpos (sub_nonpos.mpr (hr (Y x) x (h x)))]
  unfold a t c
  linarith

end Real
