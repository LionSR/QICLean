/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import QICLean.Analysis.Real.Tanh
import QICLean.Init.EmptyIndex

/-!
# Sharp costs for the two exponential weights

The tangent error divided by the exponential at the point of tangency or at
the point of comparison gives two scalar functions. Both have a unique
minimum at zero. Outside a symmetric interval the two minima occur at
opposite endpoints.
-/

@[expose] public section

namespace Real

/-- Tangent error divided by the exponential at the point of tangency.
The variable is the point of tangency minus the point of comparison. -/
noncomputable def expForwardCost (y : ℝ) : ℝ := exp (-y) - 1 + y

/-- Tangent error divided by the exponential at the point of comparison. -/
noncomputable def expBackwardCost (y : ℝ) : ℝ := 1 + exp y * (y - 1)

/-- The two costs differ by the ratio of the two weights. -/
theorem expBackwardCost_eq (y : ℝ) : expBackwardCost y = exp y * expForwardCost y := by
  rw [expBackwardCost, expForwardCost, mul_add, mul_sub _ (exp (-y)), ← exp_add,
    add_neg_cancel, exp_zero]
  ring

theorem expForwardCost_nonneg (y : ℝ) : 0 ≤ expForwardCost y := by
  unfold expForwardCost
  linarith [add_one_le_exp (-y)]

theorem expBackwardCost_nonneg (y : ℝ) : 0 ≤ expBackwardCost y :=
  (expBackwardCost_eq y).symm ▸ mul_nonneg (exp_pos y).le (expForwardCost_nonneg y)

theorem expForwardCost_pos {y : ℝ} (hy : y ≠ 0) : 0 < expForwardCost y := by
  unfold expForwardCost
  linarith [add_one_lt_exp (neg_ne_zero.mpr hy)]

theorem expBackwardCost_pos {y : ℝ} (hy : y ≠ 0) : 0 < expBackwardCost y := by
  rw [expBackwardCost_eq]
  exact mul_pos (exp_pos y) (expForwardCost_pos hy)

/-- Moving farther from zero on either ray increases both costs. -/
theorem expCosts_mono {y z : ℝ} (h : 0 ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ 0) :
    expForwardCost z ≤ expForwardCost y ∧ expBackwardCost z ≤ expBackwardCost y := by
  have ha : 0 ≤ (1 - exp (-z)) * (y - z) ∧ 0 ≤ z * (exp y - exp z) := by
    rcases h with ⟨hz, hy⟩ | ⟨hy, hz⟩
    · exact ⟨mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hz)))
        (sub_nonneg.mpr hy), mul_nonneg hz (sub_nonneg.mpr (exp_le_exp.mpr hy))⟩
    · exact ⟨mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (one_le_exp_iff.mpr (neg_nonneg.mpr hz))) (sub_nonpos.mpr hy),
        mul_nonneg_of_nonpos_of_nonpos hz (sub_nonpos.mpr (exp_le_exp.mpr hy))⟩
  have hb (a : ℝ) := mul_nonneg (exp_pos a).le (expForwardCost_nonneg (y - z))
  unfold expForwardCost at hb
  have hf := hb (-z)
  have hg := hb y
  rw [mul_add, mul_sub, ← exp_add, show -z + -(y - z) = -y by ring] at hf
  rw [mul_add, mul_sub, ← exp_add, show y + -(y - z) = z by ring] at hg
  unfold expForwardCost expBackwardCost
  constructor
  · linarith only [hf, ha.1]
  · linarith only [hg, ha.2]

/-- On the complement of an open interval containing zero, each cost is
bounded below by the smaller of its two endpoint values. -/
theorem expCosts_outside {a b y : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hy : y ≤ a ∨ b ≤ y) :
    min (expForwardCost a) (expForwardCost b) ≤ expForwardCost y ∧
    min (expBackwardCost a) (expBackwardCost b) ≤ expBackwardCost y := by
  rcases hy with he | he
  · have hh := expCosts_mono (Or.inr ⟨he, ha⟩)
    exact ⟨min_le_of_left_le hh.1, min_le_of_left_le hh.2⟩
  · have hh := expCosts_mono (Or.inl ⟨hb, he⟩)
    exact ⟨min_le_of_right_le hh.1, min_le_of_right_le hh.2⟩

/-- For a symmetric interval the better forward endpoint is positive
and the better backward endpoint is negative. -/
theorem expCosts_symmetric {r : ℝ} (hr : 0 ≤ r) :
    expForwardCost r ≤ expForwardCost (-r) ∧ expBackwardCost (-r) ≤ expBackwardCost r := by
  have hf := self_le_sinh_iff.mpr hr
  have hb := tanh_le_self hr
  rw [sinh_eq] at hf
  rw [tanh_eq, div_le_iff₀ (by positivity)] at hb
  unfold expForwardCost expBackwardCost
  rw [neg_neg]
  constructor <;> linarith


/-- The gap at `t` factors in two ways according to which exponential
weight is used. -/
theorem expCosts_factor (x t : ℝ) :
    let D := exp x * x - (1 + t) * exp x + exp t
    expForwardCost (x - t) * exp x = D ∧ expBackwardCost (x - t) * exp t = D := by
  have he : exp (x - t) * exp t = exp x := by rw [← exp_add, sub_add_cancel]
  have hh : exp (-(x - t)) * exp x = exp t := by
    rw [← exp_add, show -(x - t) + x = t by ring]
  dsimp only [expForwardCost, expBackwardCost]
  rw [add_mul, sub_mul, hh, add_mul 1 _ (exp t), mul_right_comm (exp (x - t)), he]
  constructor <;> ring


end Real
