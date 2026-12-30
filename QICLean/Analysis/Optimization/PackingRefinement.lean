/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.WeightedMatching
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators

/-!
# Refinement of a packing

Any term may be replaced by a disjoint family of subterms of the
same weight without increasing a single site load. Crossing pair
refinements can then be rounded and relabeled.
-/

@[expose] public section

open Finset

namespace Incidence

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {κ : ι → Type*} [∀ i, Fintype (κ i)] {S : (i : ι) → κ i → Finset V}
  {b : V → ℝ} {w : ι → ℝ} {B : ℝ} {Γ : Finset V}

/-- Disjoint refinement retains the weight of the original support
on every one of its subterms. -/
theorem Packing.refine (hw : Packing T b w) (hs : ∀ i j, S i j ⊆ T i)
    (hd : ∀ i, Pairwise fun j k ↦ Disjoint (S i j) (S i k)) :
    Packing (fun p : Sigma κ ↦ S p.1 p.2) b (fun p ↦ w p.1) := by
  classical
  refine ⟨fun p ↦ hw.1 p.1, fun x ↦ le_trans ?_ (hw.2 x)⟩
  rw [sum_filter, Fintype.sum_sigma, sum_filter]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hx : x ∈ T i
  · dsimp only
    rw [ite_eq_left hx, ← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left (hw.1 i) (Nat.cast_le_one.mpr (card_le_one_iff.mpr ?_))
    intro j k hj hk
    by_contra hjk
    exact disjoint_left.mp (hd i hjk) (mem_filter.mp hj).2 (mem_filter.mp hk).2
  have hn (j : κ i) : x ∉ S i j := fun he ↦ hx (hs i j he)
  simp [hx, hn]

/-- A family `R` need only contain all the refining pairs to bound
their fractional reward by an ordinary matching in `R`. -/
theorem Packing.refined_matching_le [Finite V]
    {α : Type*} [Finite α] {R : α → Finset V}
    (hw : Packing T (fun _ ↦ B) w) (hb : 0 ≤ B) (hs : ∀ i j, S i j ⊆ T i)
    (hd : ∀ i, Pairwise fun j k ↦ Disjoint (S i j) (S i k))
    (hc : ∀ i j, ∃ x ∈ Γ, ∃ y ∉ Γ, S i j = {x, y})
    (hr : ∀ i j, ∃ a, R a = S i j) (f : Finset V → ℝ) :
    ∑ i, w i * ∑ j, f (S i j) ≤ B * matchingValue R (fun a ↦ f (R a)) := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨J, _, hj, h⟩ := (hw.refine hs hd).exists_matching (I := univ) hb
    (fun p _ ↦ hc p.1 p.2) f
  obtain ⟨K, _, hk, he⟩ := hj.lift (T := R) (I := univ)
    (fun p _ ↦ (hr p.1 p.2).imp fun a ha ↦ ⟨mem_univ _, ha⟩) f
  rw [Fintype.sum_sigma, ← he] at h
  simp only [Finset.mul_sum]
  exact h.trans (mul_le_mul_of_nonneg_left (hk.sum_le _) hb)

end Incidence
