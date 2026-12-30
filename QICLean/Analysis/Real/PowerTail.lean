/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Power tails without rounding the exponent

A one-step bound from the logarithmic tangent inequality telescopes
at every real exponent `1+q > 1`. No improper integral is needed.
-/

@[expose] public section

namespace Real

/-- A single step of the integral comparison for inverse powers. -/
theorem inv_rpow_succ_le_sub {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    1 / (x + 1) ^ (q + 1) ≤ 1 / (q * x ^ q) - 1 / (q * (x + 1) ^ q) := by
  have hy : 0 < x + 1 := by positivity
  have hs : 1 / (x + 1) ≤ log ((x + 1) / x) := by
    have h := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div hx.ne' hy.ne'] at h
    rw [log_div hy.ne' hx.ne']
    linarith [show 1 / (x + 1) + x / (x + 1) = 1 by field_simp; ring]
  have h : q / (x + 1) + 1 ≤ (x + 1) ^ q / x ^ q := by
    rw [← div_rpow hy.le hx.le, rpow_def_of_pos (div_pos hy hx)]
    apply le_trans _ (add_one_le_exp _)
    rw [div_eq_mul_one_div, mul_comm q]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hs hq.le) _
  rw [rpow_add hy, rpow_one]
  have h₁ := rpow_pos_of_pos hx q
  have h₂ := rpow_pos_of_pos hy q
  field_simp at h ⊢
  linarith

/-- The inverse-power tail from distances strictly beyond `l`. -/
theorem sum_inv_rpow_tail_le {q : ℝ} (hq : 0 < q) (l n : ℕ) :
    (∑ d ∈ Finset.range n, if l < d then 1 / ((d : ℝ) + 1) ^ (q + 1) else (0 : ℝ)) ≤
      1 / (q * ((l : ℝ) + 1) ^ q) := by
  let f := fun d : ℕ ↦ 1 / (q * ((max (l + 1) d : ℕ) : ℝ) ^ q)
  calc
    _ ≤ ∑ d ∈ Finset.range n, (f d - f (d + 1)) := by
      refine Finset.sum_le_sum fun d _ ↦ ?_
      unfold f
      split
      · rename_i hd
        rw [max_eq_right hd, max_eq_right (by omega : l + 1 ≤ d + 1), Nat.cast_add,
          Nat.cast_one]
        exact inv_rpow_succ_le_sub hq (by exact_mod_cast (by omega : 0 < d))
      rename_i hd
      rw [max_eq_left (by omega : d ≤ l + 1), max_eq_left (by omega : d + 1 ≤ l + 1), sub_self]
    _ = f 0 - f n := Finset.sum_range_sub' _ _
    _ ≤ f 0 := sub_le_self _ (by unfold f; positivity)
    _ = _ := by simp only [f, Nat.max_zero, Nat.cast_add, Nat.cast_one]

end Real
