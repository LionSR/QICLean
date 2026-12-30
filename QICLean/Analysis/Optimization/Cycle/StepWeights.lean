/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CycleCost
public import QICLean.Analysis.Real.MedianPairs
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A family of scalar fields on odd cycles

The field rises in `2m` equal steps and falls in `2m+1` unit
steps. The even number of large steps is essential for equality
in the odd cycle bound.
-/

@[expose] public section

open Finset Real

namespace Incidence.Staircase

variable {m k : ℕ}
local notation "Site" => Fin (4 * m + 1)
local notation "rot" => finRotate (4 * m + 1)

/-- One edge per site in cyclic order. -/
def edge (m : ℕ) (i : Fin (4 * m + 1)) : Finset (Fin (4 * m + 1)) :=
  {i, finRotate _ i}

/-- The upward slope is the unique one that balances the extra
unit step in the descending part. -/
noncomputable def slope (m : ℕ) : ℝ := 1 + 1 / (2 * (m : ℝ))

/-- Piecewise linear profile around the ring. -/
noncomputable def profile (m : ℕ) (i : Fin (4 * m + 1)) : ℝ :=
  if i.val < 2 * m then i.val * slope m else 4 * (m : ℝ) + 1 - i.val

/-- Labels of upward steps. -/
def rising (m : ℕ) : Finset (Fin (4 * m + 1)) :=
  Iio ⟨2 * m, by omega⟩

theorem mem_rising {i : Site} : i ∈ rising m ↔ i.val < 2 * m := mem_Iio

theorem card_rising (m : ℕ) : (rising m).card = 2 * m := Fin.card_Iio _

theorem rotate_ne (hm : 0 < m) (i : Site) : rot i ≠ i := by
  by_cases hi : i = Fin.last _
  · rw [hi, finRotate_last]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  intro h
  have := coe_finRotate_of_ne_last hi
  rw [h] at this
  omega

theorem edge_card (hm : 0 < m) (i : Site) : (edge m i).card = 2 :=
  card_pair (rotate_ne hm i).symm

theorem slope_ge_one (m : ℕ) : 1 ≤ slope m := le_add_of_nonneg_right (by positivity)

private theorem profile_up (hm : 0 < m) {i : Site} (h : i.val ≤ 2 * m) :
    profile m i = i.val * slope m := by
  unfold profile
  rcases h.eq_or_lt with he | hl
  · rw [he, ite_eq_right (lt_irrefl _)]
    push_cast
    unfold slope
    have hn : (0 : ℝ) < m := by exact_mod_cast hm
    field_simp
    ring
  rw [ite_eq_left hl]

/-- Signed changes are constant on each of the two arcs. -/
theorem change (hm : 0 < m) (i : Site) :
    profile m (rot i) - profile m i = if i ∈ rising m then slope m else -1 := by
  simp only [mem_rising]
  by_cases hi : i = Fin.last _
  · rw [hi, finRotate_last]
    have h : 0 < 2 * m := by omega
    simp [profile, h, show ¬4 * m < 2 * m by omega]
  have hr := coe_finRotate_of_ne_last hi
  by_cases h : i.val < 2 * m
  · rw [ite_eq_left h, profile_up hm (by omega : (rot i).val ≤ 2 * m),
      profile_up hm h.le, hr]
    push_cast
    ring
  rw [profile, profile, ite_eq_right (by omega : ¬(rot i).val < 2 * m), ite_eq_right h,
    ite_eq_right h, hr]
  push_cast
  ring

/-- Edge rewards at every positive order. -/
theorem reward (hm : 0 < m) (i : Site) (k : ℕ) :
    (edge m i).medianCost (profile m) ^ k = if i ∈ rising m then slope m ^ k else 1 := by
  rw [edge, medianCost_pair, abs_sub_comm, change hm]
  split
  · rw [abs_of_nonneg (zero_le_one.trans (slope_ge_one m))]
  simp

/-- The value of a matching using half the upward steps and `m`
downward steps. -/
noncomputable def matched (m k : ℕ) : ℝ := m * (1 + slope m ^ k)

theorem matched_pos (hm : 0 < m) (k : ℕ) : 0 < matched m k := by
  unfold matched slope
  positivity

theorem sum_reward (hm : 0 < m) (J : Finset (Fin (4 * m + 1))) (k : ℕ) :
    ∑ i ∈ J, (edge m i).medianCost (profile m) ^ k =
      J.card + ((J ∩ rising m).card : ℝ) * (slope m ^ k - 1) := by
  calc
    _ = ∑ i ∈ J, (1 + if i ∈ rising m then slope m ^ k - 1 else 0) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [reward hm]
      split <;> ring
    _ = _ := by rw [sum_add_distrib, sum_ite_mem, sum_const, sum_const]; simp

theorem total_reward (hm : 0 < m) (k : ℕ) :
    ∑ i, (edge m i).medianCost (profile m) ^ k = 2 * matched m k + 1 := by
  rw [sum_reward hm, univ_inter, card_rising, card_univ, Fintype.card_fin]
  unfold matched
  push_cast
  ring

/-- Exactly one half unit is lost by enforcing integrality. -/
theorem cycleExcess_mul_matched (hm : 0 < m) (k : ℕ) :
    cycleExcess (2 * m) k * matched m k = 1 / 2 := by
  have hn : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : 0 < 1 + slope m ^ k :=
    add_pos_of_pos_of_nonneg one_pos (pow_nonneg (zero_le_one.trans (slope_ge_one _)) _)
  unfold cycleExcess matched
  push_cast
  rw [show (1 + 1 / (2 * (m : ℝ))) = slope m from rfl]
  field_simp

end Incidence.Staircase
