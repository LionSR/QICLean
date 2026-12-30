/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Wire.Geometry

/-!
# Distinct spectator sets in logarithmic width

Mark both ends of an interval and choose an arbitrary subset of
the internal sites. Complementary choices have the same union
and the same intersection.
-/

@[expose] public section

open Finset

namespace ManyBody.Wire

variable {d L n m w : ℕ} [NeZero L]

/-- The two endpoints and an arbitrary choice of internal heights. -/
def heights (u : Finset (Fin m)) : Finset ℕ :=
  insert 1 (insert (m + 2) (u.image fun i ↦ i.val + 2))

theorem mem_heights {u : Finset (Fin m)} {t : ℕ} (ht : t ∈ heights u) :
    1 ≤ t ∧ t ≤ m + 2 := by
  simp only [heights, mem_insert, mem_image] at ht
  rcases ht with rfl | rfl | ⟨i, -, rfl⟩ <;> omega

theorem heights_injective : Function.Injective (heights (m := m)) := by
  have h (u : Finset (Fin m)) (i : Fin m) : i.val + 2 ∈ heights u ↔ i ∈ u := by
    simp only [heights, mem_insert, mem_image, Nat.add_right_cancel_iff, Fin.val_inj]
    have hi := i.isLt
    simp [show i.val + 2 ≠ 1 by omega, hi.ne]
  intro u v huv
  ext i
  rw [← h u i, ← h v i, huv]

/-- The spectator spins attached to an edge. -/
def tags (d L : ℕ) [NeZero L] (e : Edge n) (u : Finset (Fin m)) : Finset (Site d L) :=
  (heights u).image (point d L (column e))

theorem card_tags_le (e : Edge n) (u : Finset (Fin m)) : (tags d L e u).card ≤ m + 2 := by
  apply card_image_le.trans
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact card_image_le.trans (by simpa using u.card_le_univ)

/-- In the indicated dimensions the height-to-site map does not wrap. -/
theorem tag_eq_iff (hL : 8 * (2 * n + 1) ≤ L) (hm : m ≤ 2 * n) {e f : Edge n} {s t : ℕ}
    {u v : Finset (Fin m)} (hs : s ∈ heights u) (ht : t ∈ heights v) :
    point d L (column e) s = point d L (column f) t ↔ e = f ∧ s = t := by
  have he := edge_pos e
  have hf := edge_pos f
  have hs' := mem_heights hs
  have ht' := mem_heights ht
  rw [point_eq_iff (by omega) (by omega) (by omega) (by omega), column_injective.eq_iff]

theorem tags_injective (hL : 8 * (2 * n + 1) ≤ L) (hm : m ≤ 2 * n)
    {e f : Edge n} {u v : Finset (Fin m)}
    (h : tags d L e u = tags d L f v) : e = f ∧ u = v := by
  have hv (u : Finset (Fin m)) : 1 ∈ heights u := mem_insert_self _ _
  have h₁ : point d L (column e) 1 ∈ tags d L f v := by
    rw [← h]
    exact mem_image_of_mem _ (hv _)
  obtain ⟨t, ht, ht'⟩ := mem_image.mp h₁
  have hef := ((tag_eq_iff hL hm ht (hv u)).mp ht').1
  subst f
  refine ⟨rfl, heights_injective (Finset.Subset.antisymm ?_ ?_)⟩
  · intro a ha
    obtain ⟨b, hb, hba⟩ := mem_image.mp (show point d L (column e) a ∈ tags d L e v from
      h ▸ mem_image_of_mem _ ha)
    exact ((tag_eq_iff hL hm hb ha).mp hba).2 ▸ hb
  · intro b hb
    obtain ⟨a, ha, hab⟩ := mem_image.mp (show point d L (column e) b ∈ tags d L e u from
      h.symm ▸ mem_image_of_mem _ hb)
    exact ((tag_eq_iff hL hm ha hb).mp hab).2 ▸ ha

theorem tags_union_compl (d L : ℕ) [NeZero L] (e : Edge n) (u : Finset (Fin m)) :
    tags d L e u ∪ tags d L e uᶜ = tags d L e (univ : Finset (Fin m)) := by
  unfold tags heights
  rw [← image_union, ← insert_union_distrib, ← insert_union_distrib,
    ← image_union, union_compl]

theorem tags_inter_compl (hL : 8 * (2 * n + 1) ≤ L) (hm : m ≤ 2 * n)
    (e : Edge n) (u : Finset (Fin m)) :
    tags d L e u ∩ tags d L e uᶜ = tags d L e (∅ : Finset (Fin m)) := by
  ext x
  rw [mem_inter]
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h₁
    obtain ⟨b, hb, hba⟩ := mem_image.mp h₂
    have he := ((tag_eq_iff hL hm hb ha).mp hba).2
    subst b
    refine mem_image_of_mem _ ?_
    simp only [heights, mem_insert, mem_image, mem_compl] at ha hb ⊢
    rcases ha with h | h | ⟨i, hi, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    rcases hb with h | h | ⟨j, hj, he⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    exact (hj ((Fin.ext (Nat.add_right_cancel he)).symm ▸ hi)).elim
  · intro hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    simp [heights] at ha
    constructor <;> apply mem_image_of_mem <;> simp [heights] <;> tauto

end ManyBody.Wire
