/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.ResetTimeRatio
import Mathlib.Tactic.Linarith

/-!
# Two-candidate recovery for the last surviving step

The stopping test uses only the estimated count and a power of nine.
One comparison of integer powers then recovers the exact step.
-/

@[expose] public section

open Real Finset Filter
open scoped Topology

namespace Matrix

variable {K p : ℝ}

/-- The precision condition is checked against the estimate itself. -/
theorem attenuationTime_le_estimate_add_one (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) (h : 2 * (⌈attenuationEstimate K p n⌉₊ + 1) ≤ 9 ^ (n + 1)) :
    attenuationTime K p ≤ ⌈attenuationEstimate K p n⌉₊ + 1 := by
  let k := ⌈attenuationEstimate K p n⌉₊
  have hh : 2 * ((k : ℝ) + 1) ≤ 9 ^ (n + 1) := by exact_mod_cast h
  have ha : (1 / 9 : ℝ) ^ (n + 1) * (2 * ((k : ℝ) + 1)) ≤ 1 := by
    rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hh
  have hb : (k : ℝ) ≤ logPrecision n ^ 2 * ((k : ℝ) + 1) := by
    unfold logPrecision
    nlinarith only [ha, mul_nonneg (sq_nonneg ((1 / 9 : ℝ) ^ (n + 1)))
      (show 0 ≤ (k : ℝ) + 1 by positivity)]
  rw [attenuationTime, Nat.ceil_le, Nat.cast_add, Nat.cast_one]
  exact le_of_mul_le_mul_left (((attenuationEstimate_bounds hK hp n).1.trans
    (Nat.le_ceil _)).trans hb) (pow_pos (logPrecision_mem n).1 2)

/-- Exact time after one comparison, valid also when the power test holds at equality. -/
theorem attenuationTime_eq_estimate_ite (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) (h : 2 * (⌈attenuationEstimate K p n⌉₊ + 1) ≤ 9 ^ (n + 1)) :
    attenuationTime K p =
      if K * p ^ ⌈attenuationEstimate K p n⌉₊ ≤ 1 then ⌈attenuationEstimate K p n⌉₊
      else ⌈attenuationEstimate K p n⌉₊ + 1 := by
  simp only [← attenuationTime_le_iff (zero_lt_one.trans_le hK) hp]
  have hl := ceil_attenuationEstimate_le hK hp n
  have hu := attenuationTime_le_estimate_add_one hK hp n h
  split <;> omega

/-- A logarithmic number of corrections in the true step count always
suffices, with the same constants for every dimension and noise level. -/
theorem attenuationEstimate_stopping_test (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) (h : 2 * (attenuationTime K p + 1) ≤ 9 ^ (n + 1)) :
    2 * (⌈attenuationEstimate K p n⌉₊ + 1) ≤ 9 ^ (n + 1) := by
  have := ceil_attenuationEstimate_le hK hp n
  omega

/-- The dimension-free stopping check terminates for any admissible parameters. -/
theorem eventually_attenuationEstimate_stopping_test (hK : 1 ≤ K)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, 2 * (⌈attenuationEstimate K p n⌉₊ + 1) ≤ 9 ^ (n + 1) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 * (attenuationTime K p + 1))
    (show 1 < (9 : ℕ) by decide)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact attenuationEstimate_stopping_test hK hp n
    (hm.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))

end Matrix
