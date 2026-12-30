/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.Cycle.AlternatingSteps

/-!
# A sharp family for odd cycle losses

Half weight on every edge fills every site. Alternating prices on the
increasing arc and constant prices on the other arc pay exactly for
each edge. This certifies the fractional optimum.
-/

@[expose] public section

open Finset Real

namespace Incidence.Staircase

variable {m k : ℕ}
local notation "Site" => Fin (4 * m + 1)
local notation "rot" => finRotate (4 * m + 1)

/-- Alternating large and small prices on the upward arc. -/
noncomputable def price (m k : ℕ) (i : Fin (4 * m + 1)) : ℝ :=
  if i.val < 2 * m ∧ i.val % 2 = 1 then slope m ^ k - 1 / 2 else 1 / 2

theorem price_nonneg (m k : ℕ) (i : Fin (4 * m + 1)) : 0 ≤ price m k i := by
  unfold price
  split
  · linarith [one_le_pow₀ (slope_ge_one m) (n := k)]
  norm_num

/-- Every edge is tight in the dual problem. -/
theorem reward_eq_prices (hm : 0 < m) (i : Site) (k : ℕ) :
    (edge m i).medianCost (profile m) ^ k = ∑ x ∈ edge m i, price m k x := by
  rw [reward hm, edge, sum_pair (rotate_ne hm i).symm]
  by_cases hi : i = Fin.last _
  · rw [hi, finRotate_last]
    norm_num [mem_rising, price, show ¬4 * m < 2 * m by omega]
  have hn := coe_finRotate_of_ne_last hi
  simp only [mem_rising, price, hn]
  split_ifs <;> first | omega | ring

theorem cover (hm : 0 < m) (k : ℕ) :
    Cover (edge m) (fun i ↦ (edge m i).medianCost (profile m) ^ k) (price m k) :=
  ⟨price_nonneg m k, fun i ↦ (reward_eq_prices hm i k).le⟩

/-- Uniform half weights saturate every site. -/
theorem half_load (hm : 0 < m) (x : Site) :
    ∑ i with x ∈ edge m i, (1 / 2 : ℝ) = 1 := by
  have he : univ.filter (fun i ↦ x ∈ edge m i) = {x, (rot).symm x} := by
    ext i
    simp only [edge, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      Equiv.eq_symm_apply]
    simp [eq_comm]
  have hn : x ≠ (rot).symm x := fun h ↦ rotate_ne hm x ((rot).eq_symm_apply.mp h)
  rw [he, sum_pair hn]
  norm_num

theorem half_packing (hm : 0 < m) :
    Packing (edge m) 1 (fun _ ↦ 1 / 2) :=
  ⟨by simp, fun x ↦ (half_load hm x).le⟩

/-- Exact primal and dual values, in terms of the ordinary matching. -/
theorem fractional_eq (hm : 0 < m) (k : ℕ) :
    let d := fun i ↦ (edge m i).medianCost (profile m) ^ k
    let M := matchingValue (edge m) d
    (∑ i, (1 / 2 : ℝ) * d i) = (1 + cycleExcess (2 * m) k) * M ∧
    (∑ i, (1 / 2 : ℝ) * d i) = ∑ x, (1 : Site → ℝ) x * price m k x := by
  refine ⟨?_, ((half_packing hm).eq_iff (cover hm k)).mpr
    ⟨fun x _ ↦ half_load hm x, fun i _ ↦ reward_eq_prices hm i k⟩⟩
  rw [← mul_sum, total_reward hm, matchingValue_eq hm, add_mul, cycleExcess_mul_matched hm]
  ring

end Incidence.Staircase
