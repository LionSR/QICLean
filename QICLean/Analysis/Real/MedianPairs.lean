/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.MedianCost
import Mathlib.Data.Finset.Union

/-!
# Costs of subsets and disjoint families

A pair costs the absolute difference of its values. Any disjoint
family of subsets can be paid for with the budget of its union.
-/

@[expose] public section

namespace Finset

variable {V ι : Type*} {T : ι → Finset V} {I : Finset ι} {D S : Finset V} {f : V → ℝ}

theorem medianCost_mono (h : D ⊆ S) (f : V → ℝ) : D.medianCost f ≤ S.medianCost f := by
  obtain ⟨a, _, ha⟩ := S.exists_medianReversal f
  rw [ha.medianCost_eq]
  exact (medianCost_le _ _ a).trans
    (sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ abs_nonneg _)

theorem medianCost_eq_zero_iff (S : Finset V) (f : V → ℝ) :
    S.medianCost f = 0 ↔ ∃ c, ∀ x ∈ S, f x = c := by
  constructor
  · obtain ⟨a, _, ha⟩ := S.exists_medianReversal f
    rw [ha.medianCost_eq, sum_eq_zero_iff_of_nonneg (fun x _ ↦ abs_nonneg _)]
    exact fun h ↦ ⟨a, fun x hx ↦ sub_eq_zero.mp (abs_eq_zero.mp (h x hx))⟩
  rintro ⟨c, h⟩
  exact le_antisymm ((medianCost_le S f c).trans_eq
    (sum_eq_zero fun x hx ↦ by rw [h _ hx, sub_self, abs_zero])) (medianCost_nonneg _ _)

/-- Edge reward as a two-site cost, including loops. -/
theorem medianCost_pair [DecidableEq V] (x y : V) (f : V → ℝ) :
    ({x, y} : Finset V).medianCost f = |f x - f y| := by
  by_cases h : x = y
  · subst y
    rw [sub_self, abs_zero, medianCost_eq_zero_iff]
    exact ⟨f x, by simp⟩
  apply le_antisymm
  · simpa [h] using medianCost_le ({x, y} : Finset V) f (f y)
  obtain ⟨a, _, ha⟩ := ({x, y} : Finset V).exists_medianReversal f
  rw [ha.medianCost_eq, sum_pair h]
  exact (abs_sub_le _ a _).trans_eq (by rw [abs_sub_comm a])

theorem abs_sub_le_medianCost {x y : V} (hx : x ∈ S) (hy : y ∈ S) (f : V → ℝ) :
    |f x - f y| ≤ S.medianCost f := by
  classical
  rw [← medianCost_pair]
  exact medianCost_mono (insert_subset hx (singleton_subset_iff.mpr hy)) f

/-- Disjoint supports can use a common center. -/
theorem sum_medianCost_le
    (hd : Set.Pairwise (↑I) fun i j ↦ Disjoint (T i) (T j)) (hs : ∀ i ∈ I, T i ⊆ S)
    (f : V → ℝ) : ∑ i ∈ I, (T i).medianCost f ≤ S.medianCost f := by
  classical
  obtain ⟨a, _, ha⟩ := S.exists_medianReversal f
  rw [ha.medianCost_eq]
  refine (sum_le_sum fun i _ ↦ medianCost_le (T i) f a).trans ?_
  rw [← sum_biUnion hd]
  exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr hs) fun _ _ _ ↦ abs_nonneg _

end Finset
