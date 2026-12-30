/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.SupportFamily
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union

/-!
# Matching lower bounds from a binary cube

Among the axes to be used, choose `⌈r/2⌉` common axes and distribute
the others in blocks of `⌊r/2⌋`. Each point other than the origin
turns on the common axes and one block. The union of the axis sets
recovers the entire choice from the support alone.
-/

@[expose] public section

open Finset

namespace ManyBody

variable {I V : Type*} [DecidableEq I] [Fintype V] [DecidableEq V]

private theorem common_core_cover {C A : Finset I} {k u : ℕ} (hc : C ⊆ A)
    (hn : A.card = C.card + (k + 1) * u) :
    ∃ P : Finset (Finset I), P.card ≤ k + 1 ∧ P.biUnion id = A ∧
      ∀ B ∈ P, C ⊆ B ∧ B.card ≤ C.card + u := by
  induction k generalizing A with
  | zero =>
    refine ⟨{A}, by simp, by simp, ?_⟩
    simp [hc, hn]
  | succ k ih =>
    rw [Nat.succ_mul] at hn
    obtain ⟨U, hu, hu'⟩ := exists_subset_card_eq
      (show u ≤ (A \ C).card by rw [card_sdiff_of_subset hc]; omega)
    have hus : U ⊆ A := hu.trans sdiff_subset
    have hcs : C ⊆ A \ U := fun i hi ↦ mem_sdiff.mpr
      ⟨hc hi, fun h ↦ (mem_sdiff.mp (hu h)).2 hi⟩
    obtain ⟨P, hp, hp', hP⟩ := ih hcs (by rw [card_sdiff_of_subset hus]; omega)
    refine ⟨insert (C ∪ U) P, (card_insert_le _ _).trans (Nat.succ_le_succ hp), ?_, ?_⟩
    · rw [biUnion_insert, id, hp', union_assoc, union_sdiff_of_subset hus, union_eq_right.mpr hc]
    · intro B hB
      rcases mem_insert.mp hB with rfl | hB
      · exact ⟨subset_union_left, (card_union_le _ _).trans_eq (by rw [hu'])⟩
      exact hP B hB

variable {G : SimpleGraph V} {e : Finset I → V}

private theorem realize_axes {k r : ℕ} {A : Finset I}
    (hA : A.card = Nat.axisCount (k + 2) r)
    (hs : ∀ C B, C ⊆ B → G.edist (e C) (e B) ≤ ((B.card - C.card : ℕ) : ℕ∞))
    {g : V → Finset I} (hg : Function.LeftInverse g e) :
    ∃ Z ∈ supportFamily G (e ∅) r (k + 2), Z.biUnion g = A := by
  rw [Nat.axisCount_add_two] at hA
  obtain ⟨C, hc, hn⟩ := exists_subset_card_eq (by omega : r - r / 2 ≤ A.card)
  obtain ⟨P, hp, hp', hP⟩ := common_core_cover (u := r / 2) (k := k) hc
    (by rw [Nat.succ_mul]; omega)
  have hrad (x : V) (hx : x ∈ P.image e) :
      G.edist (e ∅) x ≤ r ∧ G.edist (e C) x ≤ ((r / 2 : ℕ) : ℕ∞) := by
    obtain ⟨B, hb, rfl⟩ := mem_image.mp hx
    obtain ⟨hsb, hb'⟩ := hP B hb
    exact ⟨(hs _ B (empty_subset _)).trans (Nat.cast_le.mpr (by simp; omega)),
      (hs C B hsb).trans (Nat.cast_le.mpr (by omega))⟩
  refine ⟨insert (e ∅) (P.image e), mem_supportFamily.mpr
    ⟨mem_insert_self _ _, (card_insert_le _ _).trans
      (Nat.succ_le_succ (card_image_le.trans hp)), ?_⟩, ?_⟩
  · intro x hx y hy
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · simp
    · exact (hrad _ hy).1
    · rw [G.edist_comm]
      exact (hrad _ hx).1
    exact (edist_le_two_mul_of_mem_graphBall (mem_graphBall.mpr (hrad _ hx).2)
      (mem_graphBall.mpr (hrad _ hy).2)).trans (Nat.cast_le.mpr (Nat.mul_div_le _ _))
  · rw [biUnion_insert, hg _, empty_union, ← hp']
    ext i
    simp [hg _]

omit [DecidableEq I] in
/-- **Matching dimension exponent.** Any injective copy of the binary
cube with nested distances at most their Hamming lengths realizes
at least one admissible support per set of `axisCount k r` coordinates. -/
theorem choose_le_card_supportFamily_of_cube [Fintype I]
    (he : Function.Injective e)
    (hs : ∀ C B, C ⊆ B → G.edist (e C) (e B) ≤ ((B.card - C.card : ℕ) : ℕ∞))
    (r k : ℕ) :
    (Fintype.card I).choose (Nat.axisCount (k + 2) r) ≤
      (supportFamily G (e ∅) r (k + 2)).card := by
  classical
  obtain ⟨g, hg⟩ := he.hasLeftInverse
  rw [← card_univ, ← card_powersetCard]
  refine le_trans (card_le_card ?_) (card_image_le (f := fun Z ↦ Z.biUnion g))
  intro A hA
  exact mem_image.mpr (realize_axes (mem_powersetCard.mp hA).2 hs hg)

end ManyBody
