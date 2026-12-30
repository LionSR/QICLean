/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.Cycle.StepWeights
public import QICLean.Analysis.Optimization.DisjointTerms

/-!
# The maximum matching in the staircase cycle

The entire cycle allows `2m` disjoint edges. All large jumps live
on a path of `2m+1` vertices, so at most `m` can be selected.
Both constraints are saturated by alternating matchings.
-/

@[expose] public section

open Finset Real

namespace Incidence.Staircase

variable {m k : ℕ}
local notation "Site" => Fin (4 * m + 1)
local notation "rot" => finRotate (4 * m + 1)

private theorem rising_card_le (hm : 0 < m) {J : Finset (Fin (4 * m + 1))}
    (hj : IsMatching (edge m) J) : (J ∩ rising m).card ≤ m := by
  let D := J ∩ rising m
  have hd : IsMatching (edge m) D := hj.mono inter_subset_left
  let p : Site := ⟨2 * m, by omega⟩
  have hs : D.biUnion (edge m) ⊆ Iic p := by
    refine biUnion_subset.mpr fun i hi ↦ ?_
    have hu := mem_rising.mp (mem_inter.mp hi).2
    have hn : i ≠ Fin.last _ := by
      intro he
      rw [he, Fin.val_last] at hu
      omega
    refine insert_subset (mem_Iic.mpr (show i.val ≤ 2 * m by omega))
      (singleton_subset_iff.mpr (mem_Iic.mpr ?_))
    change (rot i).val ≤ 2 * m
    rw [coe_finRotate_of_ne_last hn]
    omega
  have hc := card_le_card hs
  rw [card_biUnion hd.disjoint, Fin.card_Iic] at hc
  simp only [edge_card hm, sum_const, smul_eq_mul, p] at hc
  change D.card ≤ m
  omega

/-- Upper certificate from the two vertex counts. -/
theorem sum_le_matched (hm : 0 < m) {J : Finset (Fin (4 * m + 1))}
    (hj : IsMatching (edge m) J) (k : ℕ) :
    ∑ i ∈ J, (edge m i).medianCost (profile m) ^ k ≤ matched m k := by
  have ht := hj.card_mul_le (n := 2) (fun i _ ↦ (edge_card hm i).ge)
  rw [Fintype.card_fin] at ht
  have hJ : (J.card : ℝ) ≤ 2 * m := by exact_mod_cast (show J.card ≤ 2 * m by omega)
  have hd : ((J ∩ rising m).card : ℝ) ≤ m := Nat.cast_le.mpr (rising_card_le hm hj)
  rw [sum_reward hm]
  refine (add_le_add hJ (mul_le_mul_of_nonneg_right hd
    (sub_nonneg.mpr (one_le_pow₀ (slope_ge_one m))))).trans_eq ?_
  unfold matched
  ring

/-- **Exact integral value** for every derivative order.
Remove the final unit step. The two alternating matchings on the
remaining path together exhaust twice the upper bound. -/
theorem matchingValue_eq (hm : 0 < m) (k : ℕ) :
    matchingValue (edge m) (fun i ↦ (edge m i).medianCost (profile m) ^ k) = matched m k := by
  refine le_antisymm (matchingValue_le_iff.mpr fun J h ↦ sum_le_matched hm h k) ?_
  have h := CyclicPairs.cut_le (n := 4 * m) (fun i ↦ (edge m i).medianCost (profile m) ^ k)
  rw [total_reward hm, reward hm] at h
  simp only [mem_rising, Fin.val_last, ite_eq_right (show ¬4 * m < 2 * m by omega),
    add_sub_cancel_right] at h
  exact le_of_mul_le_mul_left h zero_lt_two

end Incidence.Staircase
