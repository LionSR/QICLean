/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Wire.Tags
public import QICLean.ManyBody.Sites.SupportDiameter

/-!
# Geometry of the actual interaction supports

The support identifies its edge and its mask. Its diameter lies
in an interval of constant length. Containment in the near strip
implements deletion of just the two bridge couplings.
-/

@[expose] public section

open Finset

namespace ManyBody.Wire

variable {d L n m w : ℕ} [NeZero L]

/-- One support label per choice of edge and mask. -/
abbrev Label (n m : ℕ) := Edge n × Finset (Fin m)

/-- Sites of an exchange and its spectator rotations. -/
def sites (d L : ℕ) [NeZero L] (i : Label n m) : Finset (Site d L) :=
  {axis d L n (src i.1), axis d L n (dst i.1)} ∪ tags d L i.1 i.2

private theorem above_axis (hL : 8 * (2 * n + 1) ≤ L) (hm : m ≤ 2 * n)
    {e : Edge n} {u : Finset (Fin m)} {x : Site d L} (hx : x ∈ tags d L e u) : x 1 ≠ 0 := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
  have := mem_heights ht
  change (t : ZMod L) ≠ 0
  intro h
  have hh := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hh
  omega

theorem disjoint_pair_tags (d : ℕ) (hL : 8 * (2 * n + 1) ≤ L) (hm : m ≤ 2 * n)
    (e : Edge n) (u : Finset (Fin m)) :
    Disjoint ({axis d L n (src e), axis d L n (dst e)} : Finset (Site d L)) (tags d L e u) := by
  refine disjoint_left.mpr fun x hx ht ↦ ?_
  have h := above_axis hL hm ht
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl <;> exact h (by change ((0 : ℕ) : ZMod L) = 0; simp)

/-- Even after grouping by support, the terms are all distinct. -/
theorem sites_injective (d : ℕ) (hL : 8 * (2 * n + 1) ≤ L) (hm : m ≤ 2 * n) :
    Function.Injective (sites (n := n) (m := m) d L) := by
  have h (i : Label n m) : (sites d L i).filter (fun x ↦ x 1 ≠ 0) = tags d L i.1 i.2 := by
    ext x
    rw [mem_filter, sites, mem_union]
    refine ⟨fun hx ↦ hx.1.resolve_left ?_, fun hx ↦ ⟨Or.inr hx, above_axis hL hm hx⟩⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl) <;> exact hx.2 (by change ((0 : ℕ) : ZMod L) = 0; simp)
  intro i j hij
  have he := tags_injective (d := d) (e := i.1) (u := i.2) (f := j.1) (v := j.2) hL hm
    (by rw [← h, ← h, hij])
  exact Prod.ext he.1 he.2

theorem sites_card_le (d L : ℕ) [NeZero L] (i : Label n m) : (sites d L i).card ≤ m + 4 := by
  have hp : (insert (axis d L n (src i.1)) {axis d L n (dst i.1)} : Finset _).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  exact (card_union_le _ _).trans (by have := card_tags_le (d := d) (L := L) i.1 i.2; omega)

theorem sites_diameter (d : ℕ) (hL : 8 * (2 * n + 1) ≤ L) (hm : m ≤ 2 * n)
    (i : Label n m) :
    (↑(m + 1) : ℕ∞) ≤ supportDiameter (torusGraph (d + 2) L) (sites d L i) ∧
    supportDiameter (torusGraph (d + 2) L) (sites d L i) ≤ ↑(m + 5) := by
  have he := edge_pos i.1
  have ho : offset n (src i.1) = src i.1 := ite_eq_right (by omega)
  have hd := offset_le he.2.1
  constructor
  · have ht {t} (h : t ∈ heights i.2) : point d L (column i.1) t ∈ sites d L i :=
      mem_union_right _ (mem_image_of_mem _ h)
    have h₁ := ht (t := 1) (by simp [heights])
    have h₂ := ht (t := m + 2) (by simp [heights])
    refine le_trans ?_ (edist_le_supportDiameter h₁ h₂)
    rw [edist_point d (by omega) (by omega) (by omega) (by omega), Nat.cast_le]
    omega
  · have hmem (x) (hx : x ∈ sites d L i) :
        ∃ a s, x = point d L a s ∧ src i.1 ≤ a ∧ a ≤ offset n (dst i.1) ∧ s ≤ m + 2 := by
      simp only [sites, mem_union, mem_insert, mem_singleton] at hx
      have hd' : dst i.1 ≤ offset n (dst i.1) := by unfold offset; split <;> omega
      rcases hx with (rfl | rfl) | ht
      · exact ⟨_, _, rfl, by omega⟩
      · exact ⟨_, _, rfl, by omega⟩
      obtain ⟨t, ht', rfl⟩ := mem_image.mp ht
      exact ⟨_, _, rfl, he.2.2.2.1, he.2.2.2.2.1, (mem_heights ht').2⟩
    refine supportDiameter_le_iff.mpr fun x hx y hy ↦ ?_
    obtain ⟨a, s, rfl, h₁⟩ := hmem x hx
    obtain ⟨b, t, rfl, h₂⟩ := hmem y hy
    rw [edist_point d (by omega) (by omega) (by omega) (by omega), Nat.cast_le]
    omega

theorem sites_subset_iff (d : ℕ) (hw : 2 * n + 1 ≤ w) (hw' : w ≤ 2 * n + 2) (hL : 8 * w ≤ L)
    (i : Label n m) :
    sites d L i ⊆ torusStrip 0 0 w ↔ kept i.1 := by
  have he := edge_pos i.1
  have ho : offset n (src i.1) = src i.1 := ite_eq_right (by omega)
  have hd := offset_le he.2.1
  have hiff : offset n (dst i.1) ≤ w ↔ kept i.1 := by
    unfold offset dst kept
    split_ifs <;> omega
  refine ⟨fun h ↦ hiff.mp ?_, fun h x hx ↦ ?_⟩
  · exact (point_mem_strip (d := d) (L := L) (t := 0) (by omega)).mp
      (h (by simp [sites, axis]))
  · have hw'' := hiff.mpr h
    simp only [sites, mem_union, mem_insert, mem_singleton] at hx
    rcases hx with (rfl | rfl) | ht
    · exact (point_mem_strip (by omega)).mpr (by omega)
    · exact (point_mem_strip (by omega)).mpr hw''
    obtain ⟨t, -, rfl⟩ := mem_image.mp ht
    exact (point_mem_strip (by omega)).mpr (by omega)

theorem sites_not_subset_far (d : ℕ) (hw : 2 * n + 1 ≤ w) (hL : 8 * w ≤ L)
    {c : ZMod L} (hc : (c - ↑(L / 2)).valMinAbs.natAbs ≤ 1) (i : Label n m) :
    ¬ sites d L i ⊆ torusStrip 0 c w :=
  fun h ↦ axis_src_notMem_far d i.1 hw hL hc (h (by simp [sites]))

end ManyBody.Wire
