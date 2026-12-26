/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import QICLean.Init.EmptyIndex

/-!
# First divided differences of a real function

`Matrix.dividedDiff g x y` is `(g x - g y) / (x - y)` for `x ≠ y` and `deriv g x` for `x = y`. It is
Mathlib's `dslope g y x`.
-/

@[expose] public section

namespace Matrix

/-- The first divided difference of `g : ℝ → ℝ`, extended by `deriv g x` on the diagonal:
Mathlib's `dslope g y x`, with the arguments in the order of the divided difference. -/
noncomputable def dividedDiff (g : ℝ → ℝ) (x y : ℝ) : ℝ :=
  dslope g y x

@[simp] theorem dividedDiff_self (g : ℝ → ℝ) (x : ℝ) : dividedDiff g x x = deriv g x :=
  dslope_same g x

theorem dividedDiff_of_ne (g : ℝ → ℝ) {x y : ℝ} (h : x ≠ y) :
    dividedDiff g x y = (g x - g y) / (x - y) := by
  rw [dividedDiff, dslope_of_ne g h, slope_def_field]

theorem dividedDiff_comm (g : ℝ → ℝ) (x y : ℝ) : dividedDiff g x y = dividedDiff g y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  · rw [dividedDiff_of_ne g h, dividedDiff_of_ne g h.symm, ← neg_sub (g y), ← neg_sub y,
      neg_div_neg_eq]

end Matrix
