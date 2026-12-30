/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.BoxCrossing
public import QICLean.ManyBody.Sites.Lattice.CirculantCrossing
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.Algebra.Combinatorics.HallCover

/-!
# Removing a sharp number of sites to separate a lattice cut

The pairs at distance at most `r` across a cut form a bipartite graph.
A minimum vertex cover is an optimal separator. The disjoint pairs of
a matching have unit incident budget, so the weighted crossing theorem
bounds the size of the cover by `r` times the number of cut edges.
No rounding loss and no enlargement of the interaction radius are needed.
-/

@[expose] public section

open Finset SimpleGraph

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A U : Finset V} {r : ℕ}

/-- A minimum separator and a matching of the same size. -/
theorem exists_cut_separator_matching (G : SimpleGraph V) (A : Finset V) (r : ℕ) :
    ∃ U : Finset V, IsGraphSeparated G (A \ U) (Aᶜ \ U) r ∧
      ∃ M : Finset A, ∃ f : M ↪ V, (∀ i, f i ∉ A ∧ G.edist i.val.val (f i) ≤ r) ∧
        M.card = U.card := by
  classical
  let N (i : A) := univ.filter fun y ↦ y ∉ A ∧ G.edist i.val y ≤ r
  obtain ⟨U, hu, M, f, hf, he⟩ := exists_cover_and_matching A N
    (fun _ _ h ↦ (mem_filter.mp h).2.1)
  refine ⟨U, ?_, M, f, fun i ↦ (mem_filter.mp (hf i)).2, he⟩
  intro x hx y hy
  obtain ⟨hxA, hxU⟩ := mem_sdiff.mp hx
  obtain ⟨hyA, hyU⟩ := mem_sdiff.mp hy
  exact lt_of_not_ge fun h ↦ hyU ((hu ⟨x, hxA⟩ y
    (mem_filter.mpr ⟨mem_univ _, mem_compl.mp hyA, h⟩)).resolve_left hxU)

/-- Every term of diameter at most `r` fits into one of the two clusters
obtained by adjoining the separator to each of the remaining regions. -/
theorem IsGraphSeparated.support_split (h : IsGraphSeparated G (A \ U) (Aᶜ \ U) r)
    {Z : Finset V} (hZ : ∀ x ∈ Z, ∀ y ∈ Z, G.edist x y ≤ r) :
    Z ⊆ A \ U ∪ U ∨ Z ⊆ U ∪ (Aᶜ \ U) := by
  by_cases hleft : Z ⊆ A \ U ∪ U
  · exact .inl hleft
  obtain ⟨y, hy, hy'⟩ := not_subset.mp hleft
  have hyo : y ∈ Aᶜ \ U := by
    simp only [mem_sdiff, mem_union, mem_compl] at hy' ⊢
    tauto
  right
  intro x hx
  by_cases hxo : x ∈ A \ U
  · exact ((h x hxo y hyo).not_ge (hZ x hx y hy)).elim
  simp only [mem_sdiff, mem_union, mem_compl] at hxo ⊢
  tauto

omit [Fintype V] in
private theorem matching_incidence (A : Finset V) (M : Finset A) (f : M ↪ V)
    (hf : ∀ i, f i ∉ A) (x : V) :
    ∑ _i ∈ univ.filter (fun i : M ↦ x ∈ ({i.val.val, f i} : Finset V)), (1 : ℝ) ≤ 1 := by
  have hc : (univ.filter (fun i : M ↦ x ∈ ({i.val.val, f i} : Finset V))).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro i j hi hj
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact Subtype.ext (Subtype.ext (hi.symm.trans hj))
    · exact (hf j ((hi.symm.trans hj) ▸ i.val.property)).elim
    · exact (hf i ((hj.symm.trans hi) ▸ j.val.property)).elim
    exact f.injective (hi.symm.trans hj)
  simpa using hc

/-- A unit-budget crossing bound gives a genuine separator of the same cost.
It suffices to test on disjoint two-site supports. -/
theorem exists_cut_separator_of_crossing_bound (G : SimpleGraph V) (A : Finset V)
    (r k : ℕ)
    (h : ∀ (M : Finset A) (S : M → Finset V),
      (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, G.edist x y ≤ r) →
      (∀ x, ∑ _i ∈ univ.filter (fun i ↦ x ∈ S i), (1 : ℝ) ≤ 1) →
      ∑ i ∈ univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)),
        (1 : ℝ) * cutMultiplicity A (S i) ≤ k) :
    ∃ U : Finset V, IsGraphSeparated G (A \ U) (Aᶜ \ U) r ∧ U.card ≤ k := by
  obtain ⟨U, hu, M, f, hf, he⟩ := exists_cut_separator_matching G A r
  refine ⟨U, hu, he ▸ ?_⟩
  let S (i : M) : Finset V := {i.val.val, f i}
  have hd (i : M) : ∀ x ∈ S i, ∀ y ∈ S i, G.edist x y ≤ r := by
    intro x hx y hy
    simp only [S, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp
    · exact (hf i).2
    · rw [edist_comm]; exact (hf i).2
    simp
  have hb := h M S hd (matching_incidence A M f (fun i ↦ (hf i).1))
  have hm := (sum_weight_crossing_le_mul_cutMultiplicity A S (fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one)).trans hb
  have hu' : univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)) = univ := by
    apply filter_true_of_mem
    intro i _
    exact ⟨⟨_, mem_insert_self _ _, i.val.property⟩, ⟨_, by simp [S], (hf i).1⟩⟩
  rw [hu'] at hm
  simpa using hm

/-- **Open box separator theorem.** Only `r` sites per cut edge,
independently of dimension, aspect ratio and distance to the walls. -/
theorem integerBoxGraph.exists_cut_separator {D : ℕ} {a b : Fin D → ℤ}
    (A : Finset (integerBox a b)) (r : ℕ) :
    ∃ U : Finset (integerBox a b), IsGraphSeparated (integerBoxGraph a b) (A \ U) (Aᶜ \ U) r ∧
      U.card ≤ r * (edgeBoundary (integerBoxGraph a b) A).card := by
  apply exists_cut_separator_of_crossing_bound
  intro M S hd hs
  simp only [integerBoxGraph.edist, Nat.cast_le] at hd
  simpa only [Nat.cast_mul, mul_one] using
    integerBoxGraph.sum_weight_mul_cutMultiplicity_le_edgeBoundary A S (fun _ ↦ 1) 1 r
      (fun _ ↦ zero_le_one) zero_le_one hd hs

/-- **Abelian Cayley graph separator theorem.** Includes rectangular tori,
jumps of order two and disconnected graphs. -/
theorem exists_cut_separator_circulant [AddCommGroup V] (T : Set V) (A : Finset V) (r : ℕ) :
    ∃ U : Finset V, IsGraphSeparated (circulantGraph T) (A \ U) (Aᶜ \ U) r ∧
      U.card ≤ r * (edgeBoundary (circulantGraph T) A).card := by
  apply exists_cut_separator_of_crossing_bound
  intro M S hd hs
  simpa only [Nat.cast_mul, mul_one] using
    sum_weight_mul_cutMultiplicity_le_circulant A T S (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) zero_le_one hd hs

end ManyBody
