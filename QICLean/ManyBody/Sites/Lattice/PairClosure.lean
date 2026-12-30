/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.DisjointTerms
public import QICLean.Analysis.Real.MedianPairs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.EquivFin

/-!
# The graph of pairs within a family of supports

The pair reward uses the same sites and retains just the two-element
subsets of the original supports. It ignores multiplicities.
-/

@[expose] public section

open Finset Incidence

namespace ManyBody

variable {V ι α : Type*} {T : ι → Finset V} {R : α → Finset V} {S : Finset V}

/-- Pairs of distinct sites that occur together. -/
def availablePairs (T : ι → Finset V) : Set (Finset V) :=
  {s | s.card = 2 ∧ ∃ i, s ⊆ T i}

/-- Maximum matching reward on the graph of available pairs. -/
noncomputable def pairMatching (T : ι → Finset V) (f : V → ℝ) (k : ℕ) : ℝ :=
  matchingValue (fun p : availablePairs T ↦ p.val) (fun p ↦ p.val.medianCost f ^ k)

theorem mem_availablePairs [DecidableEq V] {i : ι} {x y : V}
    (hx : x ∈ T i) (hy : y ∈ T i) (hne : x ≠ y) : {x, y} ∈ availablePairs T :=
  ⟨card_pair hne, i, insert_subset hx (singleton_subset_iff.mpr hy)⟩

theorem exists_availablePair [DecidableEq V]
    (i : ι) (x : V) (hx : x ∈ T i) (y : V) (hy : y ∈ T i) (hne : x ≠ y) :
    ∃ p : availablePairs T, p.val = {x, y} :=
  ⟨⟨_, mem_availablePairs hx hy hne⟩, rfl⟩

theorem availablePairs_represented [DecidableEq V]
    (hr : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → ∃ a, R a = {x, y}) (p : availablePairs T) :
    ∃ a, R a = p.val := by
  obtain ⟨s, h, i, hs⟩ := p
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp h
  exact hr i x (hs (by simp)) y (hs (by simp)) hxy

variable [Finite V]

theorem pairMatching_nonneg (T : ι → Finset V) (f : V → ℝ) (k : ℕ) :
    0 ≤ pairMatching T f k := by
  classical
  let := Fintype.ofFinite V
  exact matchingValue_nonneg _ _

/-- At first order no family of pairs in a region can cost more
than the total absolute deviation on that region. -/
theorem pairMatching_le_medianCost (hs : ∀ i, T i ⊆ S) (f : V → ℝ) :
    pairMatching T f 1 ≤ S.medianCost f := by
  classical
  let := Fintype.ofFinite V
  rw [pairMatching, matchingValue_le_iff]
  intro I hi
  simp only [pow_one]
  refine sum_medianCost_le hi.disjoint (fun p _ ↦ ?_) f
  obtain ⟨i, h⟩ := p.property.2
  exact h.trans (hs i)

end ManyBody
