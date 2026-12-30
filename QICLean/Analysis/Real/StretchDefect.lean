/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sharp defect in subadditivity of fractional powers

At unequal arguments the concavity gain is at least the gain at equal
arguments of the smaller size. This leaves a summable weight in a
convolution of stretched exponentials.
-/

@[expose] public section

namespace Real

/-- Optimal quantitative subadditivity for nonnegative real arguments.
Equality holds at equal arguments. -/
theorem rpow_add_le_sub_min_rpow {x y α : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hα : 0 < α) (hα' : α ≤ 1) :
    (x + y) ^ α ≤ x ^ α + y ^ α - (2 - 2 ^ α) * (min x y) ^ α := by
  wlog h : y ≤ x generalizing x y
  · simpa only [add_comm y x, add_comm (y ^ α) (x ^ α), min_comm y x] using
      this hy hx (le_of_not_ge h)
  rw [min_eq_right h]
  rcases hx.eq_or_lt with hx0 | hx0
  · have hy0 := le_antisymm (h.trans hx0.ge) hy
    simp [← hx0, hy0, zero_rpow hα.ne']
  let a := y / x
  have ha : 0 ≤ a := div_nonneg hy hx
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ((div_le_one hx0).mpr h)
  have h₁ := (concaveOn_rpow hα.le hα').2
    (show x + y ∈ Set.Ici (0 : ℝ) from add_nonneg hx hy)
    (show y ∈ Set.Ici (0 : ℝ) from hy) ha hb (by ring)
  have h₂ := (concaveOn_rpow hα.le hα').2
    (show x + y ∈ Set.Ici (0 : ℝ) from add_nonneg hx hy)
    (show y ∈ Set.Ici (0 : ℝ) from hy) hb ha (by ring)
  simp only [smul_eq_mul] at h₁ h₂
  rw [show a * (x + y) + (1 - a) * y = 2 * y by unfold a; field_simp; ring,
    mul_rpow zero_le_two hy] at h₁
  rw [show (1 - a) * (x + y) + a * y = x by unfold a; field_simp; ring] at h₂
  linarith

/-- Fraction of the exponential rate retained on the shorter leg. -/
noncomputable def stretchDefect (α : ℝ) : ℝ := 2 - 2 ^ α

theorem stretchDefect_pos {α : ℝ} (hα : α < 1) : 0 < stretchDefect α := by
  have h := rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα
  rw [rpow_one] at h
  exact sub_pos.mpr h

theorem stretchDefect_le_one {α : ℝ} (hα : 0 ≤ α) : stretchDefect α ≤ 1 := by
  unfold stretchDefect
  linarith [one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hα]

end Real
