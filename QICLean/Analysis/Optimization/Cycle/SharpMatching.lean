/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.Cycle.StepPrices

/-!
# Attaining the two-slope bound

Adjacent prices add up to the reward on every edge. Prices at the
ends of the closing edge take the smallest value, so the general
parity certificate determines both optimal values.
-/

@[expose] public section

open Finset Real

namespace Incidence.AlternatingStaircase

variable {m k : ℕ}
local notation "Site" => Fin (4 * m + 3)
local notation "rot" => finRotate (4 * m + 3)
variable (q : OddSlopes m k)

private theorem price_pair {j : ℕ} (hj : j < 2 * m + 1) :
    1 / 2 + surplus q j + (1 / 2 + surplus q (j + 1)) =
      if j % 2 = 0 then q.u ^ k else q.v ^ k := by
  rw [surplus, surplus, ite_eq_left hj.le, ite_eq_left (by omega : j + 1 ≤ 2 * m + 1)]
  by_cases h : j % 2 = 0
  · rw [ite_eq_left h, ite_eq_right (by omega : ¬(j + 1) % 2 = 0), ite_eq_left h,
      show (j + 1) / 2 = j / 2 by omega]
    linarith only [q.small_jump]
  rw [ite_eq_right h, ite_eq_left (by omega : (j + 1) % 2 = 0), ite_eq_right h,
    show (j + 1) / 2 = j / 2 + 1 by omega]
  push_cast
  linarith only [q.small_jump]

/-- The balanced price certificate is tight on every pair. -/
theorem reward_eq_prices (i : Site) :
    (edge m i).medianCost (profile q) ^ k = ∑ x ∈ edge m i, price q x := by
  have hn : rot i ≠ i := CyclicPairs.rotate_ne (n := 4 * m + 2) (by omega) i
  rw [reward, edge, CyclicPairs.edge, sum_pair hn.symm]
  by_cases hi : i = Fin.last _
  · rw [hi, finRotate_last]
    norm_num [price, surplus, show ¬4 * m + 2 < 2 * m + 1 by omega,
      show ¬4 * m + 2 ≤ 2 * m + 1 by omega]
  have hr : (rot i).val = i.val + 1 := coe_finRotate_of_ne_last hi
  simp only [price, hr]
  split
  · exact (price_pair q (by assumption)).symm
  rw [surplus_of_ge q (by omega : 2 * m + 1 ≤ i.val), surplus_of_ge q (by omega)]
  norm_num

theorem cover :
    Cover (edge m) (fun i ↦ (edge m i).medianCost (profile q) ^ k) (price q) :=
  ⟨fun x ↦ (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (half_le_price q x),
    fun i ↦ (reward_eq_prices q i).le⟩

theorem half_packing (m : ℕ) : Packing (edge m) 1 (fun _ ↦ 1 / 2) :=
  CyclicPairs.half_packing (n := 4 * m + 2) (by omega)

/-- **Exact optima** on the alternating staircase.
The factor from balanced rounding is attained. -/
theorem optima :
    let w := fun i ↦ (edge m i).medianCost (profile q) ^ k
    matchingValue (edge m) w = q.matched ∧
      (∑ i, (1 / 2 : ℝ) * w i) = (1 + q.excess) * q.matched ∧
      (∑ i, (1 / 2 : ℝ) * w i) = ∑ x, (1 : Site → ℝ) x * price q x := by
  have hl : (edge m (Fin.last (4 * m + 2))).medianCost (profile q) ^ k = 2 * (1 / 2) := by
    rw [reward, Fin.val_last, ite_eq_right (by omega)]
    norm_num
  obtain ⟨h₁, h₂⟩ := CyclicPairs.sharp (n := 4 * m + 2) (by omega) (by omega)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (half_le_price q) (reward_eq_prices q) hl
  refine ⟨add_right_cancel (h₂.trans (sum_price q)), ?_,
    by simpa only [Pi.one_apply, one_mul] using h₁⟩
  rw [h₁, sum_price q, add_mul, q.excess_mul_matched, one_mul]

end Incidence.AlternatingStaircase
