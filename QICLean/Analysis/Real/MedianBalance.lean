/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.MedianSeminorm
import Mathlib.Tactic.Linarith

/-!
# Optimal balanced contrasts

A single disjoint pair of equal-sized site sets supports the
median seminorm for every increasing transform. Their union has
even size, so odd arities gain an entire site in power bounds.
-/

@[expose] public section

open Equiv

namespace Finset

variable {V : Type*} {S D E : Finset V} {f : V → ℝ}

/-- A balanced contrast is bounded by the deviation from any reference. -/
theorem balanced_le_sum (hd : D ⊆ S) (he : E ⊆ S) (h : Disjoint D E)
    (hn : D.card = E.card) (f : V → ℝ) (c : ℝ) :
    (∑ x ∈ D, f x) - ∑ x ∈ E, f x ≤ ∑ x ∈ S, |f x - c| := by
  classical
  calc
    _ = (∑ x ∈ D, (f x - c)) + ∑ x ∈ E, (c - f x) := by
      simp only [sum_sub_distrib, sum_const, hn]
      abel
    _ ≤ ∑ x ∈ D ∪ E, |f x - c| := by
      rw [sum_union h]
      exact add_le_add (sum_le_sum fun _ _ ↦ le_abs_self _)
        (sum_le_sum fun _ _ ↦ (le_abs_self _).trans_eq (abs_sub_comm _ _))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (union_subset hd he) fun _ _ _ ↦ abs_nonneg _

theorem balanced_le_medianCost (hd : D ⊆ S) (he : E ⊆ S) (h : Disjoint D E)
    (hn : D.card = E.card) (f : V → ℝ) :
    (∑ x ∈ D, f x) - ∑ x ∈ E, f x ≤ S.medianCost f := by
  obtain ⟨m, _, hm⟩ := S.exists_medianReversal f
  rw [hm.medianCost_eq]
  exact balanced_le_sum hd he h hn f m

/-- A simultaneous maximizer for all monotone transforms, with zero
contribution even after ties merge. -/
theorem exists_balanced_medianCost (S : Finset V) (f : V → ℝ) :
    ∃ D ⊆ S, ∃ E ⊆ S, Disjoint D E ∧ D.card = E.card ∧
      ∀ u : ℝ → ℝ, Monotone u →
        S.medianCost (u ∘ f) = (∑ x ∈ D, u (f x)) - ∑ x ∈ E, u (f x) := by
  classical
  obtain ⟨m, π, h⟩ := S.exists_medianReversal f
  let D := S.filter fun x ↦ f (π x) < f x
  let E := S.filter fun x ↦ f x < f (π x)
  have hd : D ⊆ S := filter_subset _ _
  have he : E ⊆ S := filter_subset _ _
  have hde : Disjoint D E :=
    disjoint_left.mpr fun _ hx hy ↦ (mem_filter.mp hx).2.not_ge (mem_filter.mp hy).2.le
  have hi (x : V) : π (π x) = x := by
    rw [← h.inv_eq]
    exact (congrArg (fun σ : Perm V ↦ σ (π⁻¹ x)) h.inv_eq).trans (π.apply_symm_apply x)
  have hh (x : V) : x ∈ D ↔ π x ∈ E := by
    simp only [D, E, mem_filter, hi, ← h.mem_iff]
  have hn := card_equiv π hh
  refine ⟨D, hd, E, he, hde, hn, fun u hu ↦ ?_⟩
  rw [(h.map hu).medianCost_eq, ← sum_subset (union_subset hd he) (by
    intro x hx hn
    have heq : f x = f (π x) := le_antisymm
      (not_lt.mp fun hl ↦ hn (mem_union_left _ (mem_filter.mpr ⟨hx, hl⟩)))
      (not_lt.mp fun hl ↦ hn (mem_union_right _ (mem_filter.mpr ⟨hx, hl⟩)))
    have hm : f x = m := by
      rcases h.between x hx with h | h <;> linarith
    simp [hm]), sum_union hde]
  have h₁ : ∑ x ∈ D, |(u ∘ f) x - u m| = ∑ x ∈ D, (u (f x) - u m) := by
    refine sum_congr rfl fun x hx ↦ abs_of_nonneg (sub_nonneg.mpr (hu ?_))
    rcases h.between x (hd hx) with h | h
    · exact False.elim ((mem_filter.mp hx).2.not_ge (h.1.trans h.2))
    exact h.2
  have h₂ : ∑ x ∈ E, |(u ∘ f) x - u m| = ∑ x ∈ E, (u m - u (f x)) := by
    refine sum_congr rfl fun x hx ↦ ?_
    rw [abs_sub_comm]
    refine abs_of_nonneg (sub_nonneg.mpr (hu ?_))
    rcases h.between x (he hx) with h | h
    · exact h.1
    exact False.elim ((mem_filter.mp hx).2.not_ge (h.1.trans h.2))
  rw [h₁, h₂, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, hn]
  abel

/-- The entire cost lives on an even subset, possibly empty. -/
theorem exists_even_medianCost (S : Finset V) (f : V → ℝ) :
    ∃ A ⊆ S, Even A.card ∧ A.medianCost f = S.medianCost f := by
  classical
  obtain ⟨D, hd, E, he, h, hn, hu⟩ := S.exists_balanced_medianCost f
  have hs := union_subset hd he
  refine ⟨D ∪ E, hs, ⟨E.card, by rw [card_union_of_disjoint h, hn]⟩,
    le_antisymm (medianCost_mono hs f) ?_⟩
  exact (hu id monotone_id).trans_le
    (balanced_le_medianCost subset_union_left subset_union_right h hn f)

end Finset
