/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.DisjointTerms
public import QICLean.ManyBody.Sites.Lattice.CutBudget
import QICLean.Algebra.Combinatorics.HallCover

/-!
# Matching certificates on a prescribed cut

Whenever each crossing pair occurs as its own support, the unit capacity
is an integer. Its witnesses are an ordinary matching of terms and a site
cover of the same cardinality. Additional many-site terms may coexist
with the pairs.
-/

@[expose] public section

open Finset Incidence

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] {T : ι → Finset V}
  {Γ U : Finset V} {I : Finset ι}

/-- The crossing graph is bipartite even when the original graph is not. -/
structure IsCutMatching (T : ι → Finset V) (Γ : Finset V) (I : Finset ι) (U : Finset V) :
    Prop where
  /-- Chosen supports are crossing pairs. -/
  pairs : ∀ i ∈ I, ∃ x ∈ Γ, ∃ y ∉ Γ, T i = {x, y}
  /-- Every site occurs in at most one chosen support. -/
  disjoint : Set.Pairwise (↑I) fun i j ↦ Disjoint (T i) (T j)
  /-- The sites in `U` meet every crossing pair in every support. -/
  cover : ∀ i, ∀ x ∈ T i, x ∈ Γ → ∀ y ∈ T i, y ∉ Γ → x ∈ U ∨ y ∈ U
  /-- No gap between the two integral certificates. -/
  card_eq : I.card = U.card

/-- Apply the matching theorem to the actual list of possible pairs.
Supports entirely on one side are unrestricted. -/
theorem exists_cutMatching [Finite V]
    (hp : ∀ i, ∀ x ∈ T i, x ∈ Γ → ∀ y ∈ T i, y ∉ Γ → ∃ j, T j = {x, y}) :
    ∃ I U, IsCutMatching T Γ I U := by
  classical
  let := Fintype.ofFinite V
  let N (x : Γ) := univ.filter fun y ↦ y ∉ Γ ∧ ∃ i, x.val ∈ T i ∧ y ∈ T i
  obtain ⟨U, hu, M, g, hg, hM⟩ := exists_cover_and_matching Γ N
    (fun _ _ hy ↦ (mem_filter.mp hy).2.1)
  have hy (i : M) : g i ∉ Γ := (mem_filter.mp (hg i)).2.1
  have ex (i : M) : ∃ j, T j = {i.val.val, g i} := by
    obtain ⟨k, hx, hx'⟩ := (mem_filter.mp (hg i)).2.2
    exact hp k _ hx i.val.property _ hx' (hy i)
  choose p h using ex
  have hd : Pairwise fun i j ↦ Disjoint (T (p i)) (T (p j)) := by
    intro i j hij
    rw [h, h]
    refine disjoint_left.mpr fun x hi hj ↦ ?_
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact hij (Subtype.ext (Subtype.ext (hi.symm.trans hj)))
    · exact hy j ((hi.symm.trans hj) ▸ i.val.property)
    · exact hy i ((hj.symm.trans hi) ▸ j.val.property)
    exact hij (g.injective (hi.symm.trans hj))
  have hinj : Function.Injective p := by
    intro i j he
    by_contra hij
    have hx : i.val.val ∈ T (p i) := by rw [h]; simp
    exact disjoint_left.mp (hd hij) hx (he ▸ hx)
  refine ⟨univ.image p, U, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact ⟨_, j.val.property, _, hy j, h j⟩
  · intro i hi j hj hij
    obtain ⟨i, _, rfl⟩ := mem_image.mp hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hj
    exact hd (fun he ↦ hij (congrArg p he))
  · exact fun i x hx hx' y hy' hy'' ↦ hu ⟨x, hx'⟩ y
      (mem_filter.mpr ⟨mem_univ _, hy'', i, hx, hy'⟩)
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, hM]

/-- Two-site interactions automatically contain every crossing pair. -/
theorem exists_cutMatching_of_pairs [Finite V] (T : ι → Finset V)
    (h : ∀ i, (T i).card ≤ 2) (Γ : Finset V) :
    ∃ I U, IsCutMatching T Γ I U := by
  refine exists_cutMatching fun i x hx h₁ y hy h₂ ↦ ⟨i, Eq.symm ?_⟩
  exact eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
    (by rw [card_pair (ne_of_mem_of_not_mem h₁ h₂)]; exact h i)

namespace IsCutMatching

theorem multiplicity (h : IsCutMatching T Γ I U) (i : ι) (hi : i ∈ I) :
    cutMultiplicity Γ (T i) = 1 := by
  obtain ⟨x, hx, y, hy, he⟩ := h.pairs i hi
  rw [he]
  have h₁ := (cutMultiplicity_pos Γ {x, y}).mpr
    ⟨⟨x, by simp, hx⟩, ⟨y, by simp, hy⟩⟩
  have h₂ := two_mul_cutMultiplicity_le Γ {x, y}
  rw [card_pair (ne_of_mem_of_not_mem hx hy)] at h₂
  omega

theorem matching (h : IsCutMatching T Γ I U) : IsMatching T I := by
  refine ⟨fun i hi ↦ ?_, h.disjoint⟩
  obtain ⟨x, _, y, _, e⟩ := h.pairs i hi
  rw [e]
  simp

variable [Fintype ι] [DecidableEq ι]

theorem packing (h : IsCutMatching T Γ I U) :
    Packing T 1 (fun i ↦ if i ∈ I then 1 else 0) :=
  packing_of_disjoint h.disjoint zero_le_one

/-- The matching realizes every positive moment at its cardinality. -/
theorem cutMoment_eq (h : IsCutMatching T Γ I U) {k : ℕ} (hk : 0 < k) :
    cutMoment T Γ (fun i ↦ if i ∈ I then 1 else 0) k = (I.card : ℝ) := by
  rw [cutMoment_eq_sum _ _ _ hk]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  refine (sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun i hi ↦ ?_).trans (by simp)
  rw [h.multiplicity i hi, Nat.cast_one, one_pow]

omit [DecidableEq ι] in
theorem cutCapacity_eq [Finite V] (h : IsCutMatching T Γ I U) :
    cutCapacity T Γ 1 = (I.card : ℝ) := by
  classical
  refine le_antisymm ?_ ((h.cutMoment_eq one_pos).ge.trans (cutMoment_le_cutCapacity _ h.packing))
  refine (cutCapacity_le_of_cover (b := 1) (fun _ ↦ zero_le_one) U h.cover).trans_eq ?_
  simp [h.card_eq]

end IsCutMatching

end ManyBody
