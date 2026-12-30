/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.Cycle.SplitSteps
import Mathlib.Algebra.BigOperators.Fin

/-!
# Prices for the alternating slopes

Start all prices at one half. Add nonnegative multiples of the
difference between the two powers on the rising arc. The multipliers
on the two parity classes are complementary, so their sum is explicit.
-/

@[expose] public section

open Finset Real

namespace Incidence.AlternatingStaircase

variable {m k : ℕ}
local notation "Site" => Fin (4 * m + 3)
local notation "rot" => finRotate (4 * m + 3)
variable (q : OddSlopes m k)

/-- Surplus above the uniform price of one half. -/
noncomputable def surplus (j : ℕ) : ℝ :=
  if j ≤ 2 * m + 1 then
    (if j % 2 = 0 then ((j / 2 : ℕ) : ℝ) else (m : ℝ) - ↑(j / 2 : ℕ)) * (q.v ^ k - q.u ^ k)
  else 0

theorem surplus_nonneg (j : ℕ) : 0 ≤ surplus q j := by
  unfold surplus
  split
  · apply mul_nonneg _ (sub_nonneg.mpr (pow_le_pow_left₀ (zero_le_one.trans q.one_le) q.ordered k))
    split
    · positivity
    exact sub_nonneg.mpr (Nat.cast_le.mpr (by omega))
  exact le_rfl

theorem surplus_of_ge {j : ℕ} (hj : 2 * m + 1 ≤ j) : surplus q j = 0 := by
  rcases hj.eq_or_lt with rfl | h
  · simp [surplus, show (2 * m + 1) / 2 = m by omega]
  rw [surplus, ite_eq_right h.not_ge]

private theorem surplus_pair {j : ℕ} (hj : j ≤ m) :
    surplus q (2 * j) + surplus q (2 * j + 1) = m * (q.v ^ k - q.u ^ k) := by
  simp only [surplus, ite_eq_left (show 2 * j ≤ 2 * m + 1 by omega),
    ite_eq_left (show 2 * j + 1 ≤ 2 * m + 1 by omega),
    ite_eq_left (show (2 * j) % 2 = 0 by omega),
    ite_eq_right (show ¬(2 * j + 1) % 2 = 0 by omega),
    show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]
  ring

private theorem surplus_sum {r : ℕ} (hr : r ≤ m + 1) :
    ∑ j ∈ range (2 * r), surplus q j = r * (m * (q.v ^ k - q.u ^ k)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih (by omega), add_assoc,
      surplus_pair q (by omega : r ≤ m), Nat.cast_succ, add_mul, one_mul]

/-- Vertex price in the fractional matching problem. -/
noncomputable def price (i : Site) : ℝ := 1 / 2 + surplus q i.val

theorem half_le_price (i : Site) : 1 / 2 ≤ price q i :=
  le_add_of_nonneg_right (surplus_nonneg q i.val)

/-- The total price exceeds the integral value by precisely one half. -/
theorem sum_price : ∑ i, price q i = q.matched + 1 / 2 := by
  have ht : ∑ i ∈ range (4 * m + 3), surplus q i = q.bonus := by
    rw [show 4 * m + 3 = 2 * (m + 1) + (2 * m + 1) by omega, sum_range_add,
      surplus_sum q le_rfl, sum_eq_zero (fun i _ ↦ surplus_of_ge q (by omega)),
      add_zero, Nat.cast_add, Nat.cast_one, q.bonus_eq]
    exact congrArg ((m + 1 : ℝ) * ·) (by linarith only [q.small_jump])
  unfold price
  rw [sum_add_distrib, Fin.sum_univ_eq_sum_range (surplus q), ht, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  unfold OddSlopes.matched
  push_cast
  ring

end Incidence.AlternatingStaircase
