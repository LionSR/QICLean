/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.ExponentialWindow
import QICLean.Analysis.Real.ExponentialTangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import QICLean.Init.EmptyIndex

/-!
# Error from the three contact points of the exponential bound

A transfer in either exterior ray is compared with the adjacent endpoint.
An interior transfer is compared with the tangent point. The loss from the
optimal value controls the change of the square root of the exponential
weight. There is also a cost for the left ray before the two endpoints
come into balance.
-/

@[expose] public section

namespace Real

/-- Assign an energy to the contact point in its part of the line. -/
noncomputable def expWindowAtom (r z y : ℝ) : ℝ :=
  if y ≤ -r then -r else if r ≤ y then r else -z

/-- The extra cost of the negative ray before balance. -/
noncomputable def expWindowLeftCost (r z : ℝ) : ℝ := 2 * (sinh r - r * exp z)

theorem expWindowLeftCost_nonneg {r z : ℝ} (hr : 0 < r) (hk : z ≤ expWindowBalance r) :
    0 ≤ expWindowLeftCost r z := by
  rw [expWindowLeftCost, ← expForwardCost_endpoint_sub]
  exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (expForwardCost_endpoint_le hr hk))

theorem expWindowLeftCost_eq_zero_iff {r z : ℝ} (hr : 0 < r) :
    expWindowLeftCost r z = 0 ↔ z = expWindowBalance r := by
  rw [expWindowLeftCost, mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0),
    sub_eq_zero, eq_comm, mul_comm r, ← eq_div_iff hr.ne', expWindowBalance]
  constructor
  · intro h
    rw [← h, log_exp]
  · intro h
    rw [h, exp_log (div_pos (sinh_pos_iff.mpr hr) hr)]

private theorem expWindow_error_at (y v z : ℝ)
    (h : 0 ≤ (exp z - exp (-v)) * (y - v)) :
    exp z * (1 - z - y + expForwardCost (v + z)) +
      (exp (-y / 2) - exp (-v / 2)) ^ 2 ≤ exp (-y) := by
  have hh := exp_half_sub_sq_le_tangent_error (-v) (-y)
  rw [← neg_sub (exp (-y / 2)) (exp (-v / 2)), neg_sq] at hh
  have he : exp z * exp (-(v + z)) = exp (-v) := by
    rw [← exp_add, show z + -(v + z) = -v by ring]
  unfold expForwardCost
  linarith only [hh, h, he]

/-- The gap from the supporting line controls the amplitude change under
assignment to contact points, and the extra cost of the negative ray. -/
theorem expWindow_error {r z : ℝ} (hr : 0 < r) (hz : 0 ≤ z)
    (hk : z ≤ expWindowBalance r) (y : ℝ) :
    exp z * (1 - z - y + if y ≤ -r ∨ r ≤ y then expForwardCost (r + z) else 0) +
      (if y ≤ -r then expWindowLeftCost r z else 0) +
      (exp (-y / 2) - exp (-expWindowAtom r z y / 2)) ^ 2 ≤ exp (-y) := by
  by_cases hl : y ≤ -r
  · have hh : exp z ≤ exp (- -r) :=
      exp_le_exp.mpr (by linarith [(expWindowBalance_mem hr).2])
    have he := expWindow_error_at y (-r) z
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) (sub_nonpos.mpr hl))
    rw [expWindowAtom, ite_eq_left hl, ite_eq_left hl, ite_eq_left (Or.inl hl),
      expWindowLeftCost, ← expForwardCost_endpoint_sub]
    linarith only [he]
  · rw [expWindowAtom, ite_eq_right hl, ite_eq_right hl, add_zero]
    by_cases hu : r ≤ y
    · have hh : exp (-r) ≤ exp z := exp_le_exp.mpr (by linarith)
      rw [ite_eq_left hu, ite_eq_left (Or.inr hu)]
      exact expWindow_error_at y r z (mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hu))
    · have he := expWindow_error_at y (-z) z (by rw [neg_neg, sub_self, zero_mul])
      rw [ite_eq_right hu, ite_eq_right (not_or.mpr ⟨hl, hu⟩)]
      simpa only [neg_add_cancel, expForwardCost, neg_zero, exp_zero, sub_self, add_zero] using he


/-- The supporting line, including the two different endpoint costs,
is exact at the assigned contact point. -/
theorem expWindow_eq_at_atom {r z y : ℝ} (hy : y = expWindowAtom r z y) :
    exp z * (1 - z - y + if y ≤ -r ∨ r ≤ y then expForwardCost (r + z) else 0) +
      (if y ≤ -r then expWindowLeftCost r z else 0) = exp (-y) := by
  have he : exp z * (1 - z - y + expForwardCost (y + z)) = exp (-y) := by
    rw [expForwardCost, show 1 - z - y + (exp (-(y + z)) - 1 + (y + z)) =
      exp (-(y + z)) by ring, ← exp_add, show z + -(y + z) = -y by ring]
  unfold expWindowAtom at hy
  by_cases hl : y ≤ -r
  · rw [ite_eq_left hl] at hy
    rw [ite_eq_left (Or.inl hl), ite_eq_left hl, expWindowLeftCost,
      ← expForwardCost_endpoint_sub, ← he, hy]
    ring
  · rw [ite_eq_right hl] at hy
    rw [ite_eq_right hl, add_zero, ← he]
    by_cases hu : r ≤ y
    · rw [ite_eq_left hu] at hy
      rw [ite_eq_left (Or.inr hu), hy]
    · rw [ite_eq_right hu] at hy
      rw [ite_eq_right (not_or.mpr ⟨hl, hu⟩), hy, neg_add_cancel, expForwardCost, neg_zero,
        exp_zero, sub_self, add_zero, add_zero, add_zero]


end Real
