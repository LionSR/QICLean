/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.DisjointTerms
public import QICLean.Analysis.Optimization.PairPacking

/-!
# Weighted bipartite matching with parallel terms

Rounding the symmetric matrix to one permutation selects a matching
by retaining only the moves directed out of the prescribed cut.
-/

@[expose] public section

open Finset Equiv

namespace Incidence

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {Γ : Finset V} {I : Finset ι} {w : ι → ℝ} {B : ℝ}

omit [Fintype ι] in
/-- Retaining just the forward crossings of any permutation gives
a matching on the prescribed labels. -/
theorem exists_crossing_matching (σ : Perm V) (Γ : Finset V)
    (he : ∀ x, σ x ≠ x → ∃ i ∈ I, T i = {x, σ x}) (f : Finset V → ℝ) :
    ∃ J ⊆ I, IsMatching T J ∧
      ∑ i ∈ J, f (T i) = ∑ x with x ∈ Γ ∧ σ x ∉ Γ, f {x, σ x} := by
  let J := univ.filter fun x ↦ x ∈ Γ ∧ σ x ∉ Γ
  have hd : IsMatching (fun x ↦ ({x, σ x} : Finset V)) J := by
    refine ⟨by simp, ?_⟩
    intro x hx y hy hxy
    obtain ⟨-, hx, hx'⟩ := mem_filter.mp hx
    obtain ⟨-, hy, hy'⟩ := mem_filter.mp hy
    have h₁ := ne_of_mem_of_not_mem hx hy'
    have h₂ := ne_of_mem_of_not_mem hy hx'
    simp [disjoint_left, h₁, h₂.symm, hxy]
  refine hd.lift (fun x hx ↦ he x ?_) f
  obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hx
  exact (ne_of_mem_of_not_mem h₁ h₂).symm

omit [Fintype V] in
/-- **Weighted matching integrality.** The budget is common to the
sites. The edge profit can be an arbitrary function of the support.
Only the terms counted in `I` must be crossing pairs. -/
theorem Packing.exists_matching [Finite V] (hw : Packing T (fun _ ↦ B) w) (hb : 0 ≤ B)
    (ht : ∀ i ∈ I, ∃ x ∈ Γ, ∃ y ∉ Γ, T i = {x, y}) (f : Finset V → ℝ) :
    ∃ J ⊆ I, IsMatching T J ∧ ∑ i ∈ I, w i * f (T i) ≤ B * ∑ i ∈ J, f (T i) := by
  let := Fintype.ofFinite V
  let p (x y : V) := if x ∈ Γ ∧ y ∉ Γ then f {x, y} else 0
  have hp (x : V) : p x x = 0 := by simp [p]
  have h₂ (i) (hi : i ∈ I) : (T i).card = 2 := by
    obtain ⟨x, hx, y, hy, he⟩ := ht i hi
    rw [he, card_pair (ne_of_mem_of_not_mem hx hy)]
  obtain ⟨σ, hσ, hsum⟩ := hw.exists_perm hb h₂ hp
  obtain ⟨J, hj, hm, he⟩ := exists_crossing_matching σ Γ hσ f
  refine ⟨J, hj, hm, ?_⟩
  rw [he, sum_filter]
  refine le_trans (le_of_eq (sum_congr rfl fun i hi ↦ ?_)) hsum
  obtain ⟨x, hx, y, hy, he⟩ := ht i hi
  simp [he, p, hx, hy, ne_of_mem_of_not_mem hx hy]

omit [Fintype V] in
theorem Packing.sum_le_matchingValue [Finite V] (hw : Packing T (fun _ ↦ B) w) (hb : 0 ≤ B)
    (ht : ∀ i ∈ I, ∃ x ∈ Γ, ∃ y ∉ Γ, T i = {x, y}) (f : Finset V → ℝ) :
    ∑ i ∈ I, w i * f (T i) ≤ B * matchingValue T (fun i ↦ f (T i)) := by
  obtain ⟨J, _, hm, hs⟩ := hw.exists_matching hb ht f
  exact hs.trans (mul_le_mul_of_nonneg_left (hm.sum_le _) hb)

end Incidence
