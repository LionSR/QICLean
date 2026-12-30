/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Supports through a specified point

Fix the point first, then count the other sites. A bound of `k` on
the size of the support leaves a polynomial of degree `k-1` in the
size of its neighbourhood. This count is attained on the full family.
-/

@[expose] public section

open Finset

namespace Nat

/-- Number of subsets of size at most `k` containing a prescribed
point of a nonempty `v`-element set. -/
def incidentCount (v k : ℕ) : ℕ := ∑ j ∈ range k, (v - 1).choose j

@[simp] theorem incidentCount_zero (v : ℕ) : incidentCount v 0 = 0 := by
  simp [incidentCount]

@[simp] theorem incidentCount_one (v : ℕ) : incidentCount v 1 = 1 := by
  simp [incidentCount]

theorem incidentCount_two {v : ℕ} (hv : 1 ≤ v) : incidentCount v 2 = v := by
  simp only [incidentCount, sum_range_succ, sum_range_zero, choose_zero_right,
    choose_one_right]
  omega

theorem incidentCount_mono {v w j k : ℕ} (hv : v ≤ w) (hk : j ≤ k) :
    incidentCount v j ≤ incidentCount w k :=
  (sum_le_sum (s := range j) fun i _ ↦ choose_le_choose i (Nat.sub_le_sub_right hv 1)).trans
    (sum_le_sum_of_subset (range_mono hk))

theorem incidentCount_eq_pow {v k : ℕ} (hv : 1 ≤ v) (hk : v ≤ k) :
    incidentCount v k = 2 ^ (v - 1) := by
  rw [← sum_range_choose]
  symm
  exact sum_subset (range_mono (by omega)) fun j _ hj ↦
    choose_eq_zero_of_lt (by rw [mem_range, not_lt] at hj; omega)

theorem incidentCount_le_pow {v : ℕ} (hv : 1 ≤ v) (k : ℕ) :
    incidentCount v k ≤ 2 ^ (v - 1) :=
  (incidentCount_mono (le_refl v) (le_max_right v k)).trans_eq
    (incidentCount_eq_pow hv (le_max_left v k))

/-- For `(k+1)`-body terms the exponent in the neighbourhood size is `k`. -/
theorem incidentCount_le_pow_arity {v : ℕ} (hv : 1 ≤ v) (k : ℕ) :
    incidentCount v (k + 1) ≤ v ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [incidentCount, sum_range_succ]
    have h := (choose_le_pow (v - 1) (k + 1)).trans
      (by rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) k) :
        (v - 1) ^ (k + 1) ≤ v ^ k * (v - 1))
    refine (Nat.add_le_add ih h).trans_eq ?_
    rw [pow_succ, Nat.mul_sub, Nat.mul_one, Nat.add_sub_of_le
      (Nat.le_mul_of_pos_right _ hv)]

end Nat

namespace Finset

variable {V : Type*} [DecidableEq V] {B : Finset V} {x : V}

/-- All subsets of `B` through `x` of size at most `k`. -/
def incidentSubsets (B : Finset V) (x : V) (k : ℕ) : Finset (Finset V) :=
  B.powerset.filter fun Z ↦ x ∈ Z ∧ Z.card ≤ k

@[simp] theorem mem_incidentSubsets {Z : Finset V} {k : ℕ} :
    Z ∈ B.incidentSubsets x k ↔ Z ⊆ B ∧ x ∈ Z ∧ Z.card ≤ k := by
  simp [incidentSubsets]

/-- Exact weighted sum by deletion of the prescribed point. -/
theorem sum_incidentSubsets {M : Type*} [AddCommMonoid M] (hx : x ∈ B) (k : ℕ)
    (w : ℕ → M) :
    ∑ Z ∈ B.incidentSubsets x k, w Z.card =
      ∑ j ∈ range k, (B.card - 1).choose j • w (j + 1) := by
  have hm : Set.MapsTo (fun Z : Finset V ↦ Z.card - 1) (B.incidentSubsets x k)
      (range k) := by
    intro Z hZ
    obtain ⟨_, hz, hk⟩ := mem_incidentSubsets.mp hZ
    have := card_pos.mpr ⟨x, hz⟩
    exact mem_range.mpr (by dsimp; omega)
  rw [← sum_fiberwise_of_maps_to (g := fun Z : Finset V ↦ Z.card - 1)
    (t := range k) (fun _ h ↦ hm h)]
  refine sum_congr rfl fun j hj ↦ ?_
  calc
    _ = ∑ _Z ∈ (B.incidentSubsets x k).filter (fun Z ↦ Z.card - 1 = j), w (j + 1) := by
      refine sum_congr rfl fun Z hZ ↦ congrArg w ?_
      obtain ⟨hZ, hj⟩ := mem_filter.mp hZ
      have := card_pos.mpr ⟨x, (mem_incidentSubsets.mp hZ).2.1⟩
      omega
    _ = _ := ?_
  rw [sum_const, ← card_erase_of_mem hx, ← card_powersetCard]
  refine congrArg (fun l : ℕ ↦ l • w (j + 1)) ?_
  refine card_bij (fun Z _ ↦ Z.erase x) ?_ ?_ ?_
  · intro Z hZ
    obtain ⟨hZ, hj⟩ := mem_filter.mp hZ
    obtain ⟨hB, hZ, _⟩ := mem_incidentSubsets.mp hZ
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ hB, (card_erase_of_mem hZ).trans hj⟩
  · intro Z hZ W hW he
    have hz := (mem_incidentSubsets.mp (mem_filter.mp hZ).1).2.1
    have hw := (mem_incidentSubsets.mp (mem_filter.mp hW).1).2.1
    rw [← insert_erase hz, he, insert_erase hw]
  · intro Z hZ
    obtain ⟨hb, hc⟩ := mem_powersetCard.mp hZ
    have hn : x ∉ Z := fun h ↦ notMem_erase x B (hb h)
    refine ⟨insert x Z, mem_filter.mpr ?_, erase_insert hn⟩
    rw [mem_incidentSubsets, card_insert_of_notMem hn, hc]
    exact ⟨⟨insert_subset hx (hb.trans (erase_subset x B)), mem_insert_self _ _,
      mem_range.mp hj⟩, rfl⟩

/-- Exact cardinality, even when the arity exceeds the size of the ambient set. -/
theorem card_incidentSubsets (hx : x ∈ B) (k : ℕ) :
    (B.incidentSubsets x k).card = B.card.incidentCount k := by
  simpa [Nat.incidentCount] using sum_incidentSubsets hx k (fun _ ↦ (1 : ℕ))

end Finset
