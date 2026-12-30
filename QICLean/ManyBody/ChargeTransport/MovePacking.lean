/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.SplitMoves
public import QICLean.Analysis.Optimization.PackingRefinement

/-!
# Upper bounds from the graph of allowed pairs

Replace each transition by disjoint pairs crossing a common cut,
then round one packing of all these pairs. The load can be charged
at the actual number of moved particles or any available upper bound.
-/

@[expose] public section

open Finset Incidence

namespace ManyBody

variable {V ι α : Type*} [Finite V] [DecidableEq V] [Fintype ι] [Finite α]
  {T : ι → Finset V} {R : α → Finset V} {w : ι → ℝ} {k : ℕ} {B : ℝ}
  {D : Finset V} {E : ι → Finset V}

/-- All the moves begin in `D` and are confined to their respective
supports. The comparison graph need only contain the available pairs. -/
theorem sum_moves_le_matchingValue
    (he : ∀ i, D.card = (E i).card)
    (ha : ∀ i, D \ E i ⊆ T i) (h' : ∀ i, E i \ D ⊆ T i)
    (hr : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → ∃ a, R a = {x, y})
    (hb : 0 ≤ B) (hw : ∀ i, 0 ≤ w i) (hk : 0 < k)
    (hp : ∀ x, ∑ i with x ∈ T i, w i * ((D \ E i).card : ℝ) ^ (k - 1) ≤ B)
    (f : V → ℝ) :
    ∑ i, w i * |(∑ x ∈ D, f x) - ∑ x ∈ E i, f x| ^ k ≤
      B * matchingValue R (fun a ↦ (R a).medianCost f ^ k) := by
  let W (i : ι) := w i * ((D \ E i).card : ℝ) ^ (k - 1)
  have hW : Packing T (fun _ ↦ B) W :=
    ⟨fun i ↦ mul_nonneg (hw i) (by positivity), hp⟩
  let S (i) := movePair (he i)
  have hs i x : S i x ⊆ T i := movePair_subset (he i) (ha i) (h' i) x
  have hc i x : ∃ a ∈ D, ∃ b ∉ D, S i x = {a, b} := movePair_crosses (he i) x
  have ht i x : ∃ a, R a = S i x := by
    obtain ⟨a, ha, b, hb, he⟩ := hc i x
    have hi := hs i x
    rw [he] at hi ⊢
    exact hr i a (hi (by simp)) b (hi (by simp)) (ne_of_mem_of_not_mem ha hb)
  refine le_trans ?_ (hW.refined_matching_le hb hs (fun i ↦ movePair_disjoint (he i)) hc ht
    (fun s ↦ s.medianCost f ^ k))
  refine sum_le_sum fun i _ ↦ ?_
  unfold W
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_sum_sub_pow_le_moves (he i) f hk) (hw i)

/-- Bounding the moved count by the smaller side of the term
preserves the dependence on the common occupation cut. -/
theorem sum_moves_le_of_cut_load
    (he : ∀ i, D.card = (E i).card)
    (ha : ∀ i, D \ E i ⊆ T i) (h' : ∀ i, E i \ D ⊆ T i)
    (hr : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → ∃ a, R a = {x, y})
    (hb : 0 ≤ B) (hw : ∀ i, 0 ≤ w i) (hk : 0 < k)
    (hp : ∀ x, ∑ i with x ∈ T i, w i * (cutMultiplicity D (T i) : ℝ) ^ (k - 1) ≤ B)
    (f : V → ℝ) :
    ∑ i, w i * |(∑ x ∈ D, f x) - ∑ x ∈ E i, f x| ^ k ≤
      B * matchingValue R (fun a ↦ (R a).medianCost f ^ k) := by
  refine sum_moves_le_matchingValue he ha h' hr hb hw hk (fun x ↦ ?_) f
  refine le_trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)) (hp x)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (moved_le_cutMultiplicity (he i) (ha i) (h' i))) _

end ManyBody
