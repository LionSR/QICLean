/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

/-!
# Bipartite vertex covers with matching witnesses

Apply Hall's marriage theorem with a supply of dummy vertices equal
to the largest deficiency. The maximizing set determines a cover,
while discarding dummy partners gives a matching of the same size.
-/

@[expose] public section

namespace Finset

variable {ι X : Type*} [DecidableEq X]

/-- Hall's theorem with a prescribed bound on the number of unmatched vertices. -/
theorem exists_partial_transversal [Fintype ι] (N : ι → Finset X) (k : ℕ)
    (h : ∀ S : Finset ι, S.card ≤ (S.biUnion N).card + k) :
    ∃ M : Finset ι, ∃ f : M ↪ X, (∀ x, f x ∈ N x.val) ∧ Fintype.card ι ≤ M.card + k := by
  classical
  let T (x : ι) := (N x).disjSum (univ : Finset (Fin k))
  have hh : ∀ S : Finset ι, S.card ≤ (S.biUnion T).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have hs : (S.biUnion N).disjSum (univ : Finset (Fin k)) ⊆ S.biUnion T := by
      intro z hz
      rcases mem_disjSum.mp hz with ⟨y, hy, rfl⟩ | ⟨j, hj, rfl⟩
      · obtain ⟨u, hu, hy'⟩ := mem_biUnion.mp hy
        exact mem_biUnion.mpr ⟨u, hu, mem_disjSum.mpr (.inl ⟨y, hy', rfl⟩)⟩
      exact mem_biUnion.mpr ⟨x, hx, mem_disjSum.mpr (.inr ⟨j, hj, rfl⟩)⟩
    exact (h S).trans (by simpa only [card_disjSum, card_fin] using card_le_card hs)
  obtain ⟨g, hg, hgN⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hh
  let M := univ.filter fun i ↦ (g i).isLeft
  let f (i : M) := (g i.val).getLeft (mem_filter.mp i.property).2
  have hf (i : M) : Sum.inl (f i) = g i.val := Sum.inl_getLeft _ _
  have hinj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    apply hg
    rw [← hf i, ← hf j, he]
  refine ⟨M, ⟨f, hinj⟩, ?_, ?_⟩
  · intro i
    have he := hgN i.val
    rw [← hf] at he
    simpa [T] using he
  let D := univ.filter fun i ↦ ¬ (g i).isLeft
  have hd : D.image g ⊆ (∅ : Finset X).disjSum (univ : Finset (Fin k)) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    have hn := (mem_filter.mp hi).2
    rcases mem_disjSum.mp (hgN i) with ⟨y, _, he⟩ | ⟨j, hj, he⟩
    · exact (hn (Sum.isLeft_iff.mpr ⟨y, he.symm⟩)).elim
    exact mem_disjSum.mpr (.inr ⟨j, hj, he⟩)
  have hb := card_le_card hd
  rw [card_image_of_injective _ hg, card_disjSum, card_empty, zero_add, card_fin] at hb
  have hc : M.card + D.card = Fintype.card ι :=
    (card_filter_add_card_filter_not _).trans card_univ
  omega

omit [DecidableEq X] in
/-- Every matching in a bipartite cut injects into any set hitting every pair. -/
theorem card_matching_le_card_cover (A : Finset X) {M : Finset A}
    (f : M ↪ X) (hr : ∀ i, f i ∉ A) (U : Finset X)
    (hu : ∀ i : M, i.val.val ∈ U ∨ f i ∈ U) : M.card ≤ U.card := by
  classical
  let g (i : M) := if i.val.val ∈ U then i.val.val else f i
  have hg (i : M) : g i ∈ U := by
    unfold g
    split
    · assumption
    exact (hu i).resolve_left (by assumption)
  have hi : Function.Injective g := by
    intro i j h
    unfold g at h
    split_ifs at h
    · exact Subtype.ext (Subtype.ext h)
    · exact (hr j (h ▸ i.val.property)).elim
    · exact (hr i (h.symm ▸ j.val.property)).elim
    exact f.injective h
  have hs : univ.image g ⊆ U := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact hg i
  simpa only [card_image_of_injective _ hi, card_univ, Fintype.card_coe] using card_le_card hs

omit [DecidableEq X] in
/-- **Kőnig's theorem across a cut.** For an arbitrary family of allowed partners
outside `A`, a minimum vertex cover and a maximum matching have the same size. -/
theorem exists_cover_and_matching (A : Finset X) (N : A → Finset X)
    (hN : ∀ i, ∀ y ∈ N i, y ∉ A) :
    ∃ U : Finset X, (∀ i : A, ∀ y ∈ N i, i.val ∈ U ∨ y ∈ U) ∧
      ∃ M : Finset A, ∃ f : M ↪ X, (∀ i, f i ∈ N i.val) ∧ M.card = U.card := by
  classical
  obtain ⟨W, _, hw⟩ := (univ : Finset (Finset A)).exists_max_image
    (fun S ↦ (S.card : ℤ) - (S.biUnion N).card) univ_nonempty
  let k := W.card - (W.biUnion N).card
  have hk : ∀ S : Finset A, S.card ≤ (S.biUnion N).card + k := by
    intro S
    have he := hw S (mem_univ _)
    unfold k
    omega
  obtain ⟨M, f, hf, hm⟩ := exists_partial_transversal N k hk
  let U := (A \ W.image Subtype.val) ∪ W.biUnion N
  have hu (i : A) (y : X) (hy : y ∈ N i) : i.val ∈ U ∨ y ∈ U := by
    by_cases hi : i ∈ W
    · exact .inr (mem_union_right _ (mem_biUnion.mpr ⟨i, hi, hy⟩))
    refine .inl (mem_union_left _ (mem_sdiff.mpr ⟨i.property, ?_⟩))
    intro hj
    obtain ⟨j, hj, he⟩ := mem_image.mp hj
    exact hi (Subtype.ext he ▸ hj)
  have hr (i : M) : f i ∉ A := hN _ _ (hf i)
  refine ⟨U, hu, M, f, hf, le_antisymm
    (card_matching_le_card_cover A f hr U fun i ↦ hu i.val _ (hf i)) ?_⟩
  rw [Fintype.card_coe] at hm
  by_cases he : (W.biUnion N).card ≤ W.card
  · have hw' : W.image Subtype.val ⊆ A := image_subset_iff.mpr fun i _ ↦ i.property
    have hn := card_le_card hw'
    have hb := card_union_le (A \ W.image Subtype.val) (W.biUnion N)
    rw [card_sdiff_of_subset hw', card_image_of_injective _ Subtype.val_injective] at hb
    rw [card_image_of_injective _ Subtype.val_injective] at hn
    unfold k at hm
    exact hb.trans (by omega)
  have hn := hw ∅ (mem_univ _)
  simp only [card_empty, biUnion_empty] at hn
  exact False.elim (by omega)

end Finset
