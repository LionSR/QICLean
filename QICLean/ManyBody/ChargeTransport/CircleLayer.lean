/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Charge
public import QICLean.ManyBody.Sites.CircleCoordinate

/-!
# Translations and layers of a charge along a circle

Let a graph have a coordinate `π` on the circle `ℤ_L` and a translation along it, see
`ManyBody.IsCircleTranslation`. For a charge `Q_D = ∑_{Z ⊆ D} q_Z` with terms of range `R`, the
layer at `a` is the sum of the terms whose region lies in the half circle `{0 ≤ π x - a < L / 2}`
that starts at `a` and meets the slice `{π x = a}`. A translation moves the charge of the half
circle by the layer at `0` and a sum of terms near the slice `L / 2`, and each layer to the next;
for `L ≥ 4 R + 2` every term with a nonempty region lies in exactly one layer, so that the layers
add up to the total charge without its term for the empty region. For on-site charges the layer at
`a` is the charge of the slice `a`.

## Main definitions

* `ManyBody.layerCharge` — the layer of a charge at a slice.

## Main results

* `ManyBody.IsCircleTranslation.conj_totalCharge_circleHalf_sub` — the charge moved by a
  translation.
* `ManyBody.IsCircleTranslation.conj_layerCharge` — a translation moves each layer to the next.
* `ManyBody.sum_layerCharge` — the layers add up to the total charge.
* `ManyBody.layerCharge_onSiteCharge` — the layers of on-site charges are the slices.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec: flsm`, eq. `translation`.
-/

@[expose] public section

open Matrix

namespace ManyBody

variable {V : Type*} [Fintype V] {L : ℕ} {G : SimpleGraph V}
  {π : V → ZMod L} {s : Equiv.Perm V} {a : ZMod L} {x : V}

/-! ### Translates of slices and half circles -/

namespace IsCircleTranslation

/-- The charge of the translated half circle: a translation removes the slice at `0` and adds the
slice at `L / 2`. -/
theorem sum_circleHalf_translate [NeZero L] {M : Type*} [AddCommGroup M]
    (h : IsCircleTranslation G π s)
    (q : V → M) : ∑ x ∈ circleHalf π 0, q (s x) =
      ∑ x ∈ circleHalf π 0, q x - ∑ x ∈ circleSlice π 0, q x +
        ∑ x ∈ circleSlice π ((L / 2 : ℕ) : ZMod L), q x := by
  have hL := NeZero.pos L
  have hhalf : ((L / 2 : ℕ) : ZMod L).val = L / 2 := ZMod.val_natCast_of_lt (by omega)
  have h1 : ∑ x ∈ circleHalf π 0, q (s x) =
      ∑ x, if (π x - 1).val < L / 2 then q x else 0 := by
    rw [circleHalf, Finset.sum_filter,
      ← Equiv.sum_comp s fun x ↦ if (π x - 1).val < L / 2 then q x else 0]
    simp [h.map_apply]
  rw [h1, sub_add_eq_add_sub, eq_sub_iff_add_eq, circleHalf, circleSlice, circleSlice,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sub_zero]
  have hx := (π x).val_lt
  have h2 : π x = ((L / 2 : ℕ) : ZMod L) ↔ (π x).val = L / 2 := by
    conv_rhs => rw [← hhalf, (ZMod.val_injective L).eq_iff]
  by_cases h0 : π x = 0
  · have h3 : ¬ ((0 : ZMod L) - 1).val < L / 2 := by
      rcases Nat.lt_or_ge L 2 with hL2 | hL2
      · omega
      · obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
        rw [zero_sub, ZMod.val_neg_one]
        omega
    simp only [h2]
    rw [h0, ite_eq_right h3, ite_eq_left rfl, ZMod.val_zero]
    rcases Nat.eq_zero_or_pos (L / 2) with h | h
    · simp [h]
    · simp [h, h.ne]
  · have hpos : 0 < (π x).val := Nat.pos_of_ne_zero fun h ↦ h0 ((ZMod.val_eq_zero _).mp h)
    have h3 : (π x - 1).val = (π x).val - 1 := by
      have h1L : (1 : ZMod L).val = 1 := by
        rw [ZMod.val_one'' (by omega)]
      rw [ZMod.val_sub (by omega), h1L]
    simp only [h2]
    rw [h3, ite_eq_right h0, add_zero]
    split_ifs <;> first | omega | simp

theorem apply_mem_circleHalf (h : IsCircleTranslation G π s) :
    s x ∈ circleHalf π (a + 1) ↔ x ∈ circleHalf π a := by
  simp only [mem_circleHalf, h.map_apply, add_sub_add_right_eq_sub]

theorem apply_mem_circleSlice (h : IsCircleTranslation G π s) :
    s x ∈ circleSlice π (a + 1) ↔ x ∈ circleSlice π a := by
  simp only [mem_circleSlice, h.map_apply, add_left_inj]

end IsCircleTranslation

/-- The slice `a` lies in the half circle that starts at `a`. -/
theorem circleSlice_subset_circleHalf (hL : 2 ≤ L) (a : ZMod L) :
    circleSlice π a ⊆ circleHalf π a := fun x hx ↦ by
  rw [mem_circleSlice] at hx
  rw [mem_circleHalf, hx, sub_self, ZMod.val_zero]
  omega

private theorem val_sub_one [NeZero L] (y : ZMod L) :
    (y - 1).val = if y = 0 then L - 1 else y.val - 1 := by
  split_ifs with h
  · subst h
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
    rw [zero_sub, ZMod.val_neg_one]
    omega
  · have hL : L ≠ 1 := fun h1 ↦ by
      subst h1
      exact h (Subsingleton.elim _ _)
    have hpos : 0 < y.val := Nat.pos_of_ne_zero fun h0 ↦ h ((ZMod.val_eq_zero _).mp h0)
    rw [ZMod.val_sub (by rw [ZMod.val_one'' hL]; omega), ZMod.val_one'' hL]

/-- A site of the half circle that starts at `a` lies in the one that starts at `a + 1` unless it
lies in the slice `a`. -/
theorem mem_circleHalf_add_one_iff [NeZero L] (hx : x ∈ circleHalf π a) :
    x ∈ circleHalf π (a + 1) ↔ π x ≠ a := by
  rw [mem_circleHalf] at hx ⊢
  rw [← sub_sub, val_sub_one]
  split_ifs with h
  · rw [h, ZMod.val_zero] at hx
    simp only [sub_eq_zero.mp h, ne_eq, not_true_eq_false, iff_false, not_lt]
    omega
  · exact iff_of_true (by omega) fun h' ↦ h (sub_eq_zero.mpr h')

/-- A site of the half circle that starts at `a + 1` lies in the one that starts at `a` unless it
lies in the slice `a + L / 2`. -/
theorem eq_of_mem_circleHalf_add_one [NeZero L] (hx : x ∈ circleHalf π (a + 1))
    (hx' : x ∉ circleHalf π a) : π x = a + ((L / 2 : ℕ) : ZMod L) := by
  rw [mem_circleHalf] at hx hx'
  rw [← sub_sub, val_sub_one] at hx
  have := NeZero.pos L
  split_ifs at hx with h
  · rw [h, ZMod.val_zero] at hx'
    omega
  · rw [← sub_eq_iff_eq_add', ← ZMod.natCast_zmod_val (π x - a)]
    congr 1
    omega

/-! ### Layers -/

section Layer

variable [DecidableEq V] {n : Type*} {q : Finset V → Matrix n n ℂ}

/-- **The layer of a charge at the slice `a`**: the sum of the terms `q_Z` whose region `Z` lies
in the half circle that starts at `a` and meets the slice `a`. For on-site charges it is the
charge `Q_{[a]}` of the slice, the charge that a translation moves through the boundary of the half
circle in Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec: flsm`, eq.
`translation`. -/
noncomputable def layerCharge (q : Finset V → Matrix n n ℂ) (π : V → ZMod L)
    (a : ZMod L) : Matrix n n ℂ :=
  ∑ Z with Z ⊆ circleHalf π a ∧ ¬Disjoint Z (circleSlice π a), q Z

theorem totalCharge_eq_sum_filter (q : Finset V → Matrix n n ℂ)
    (D : Finset V) : totalCharge q D = ∑ Z with Z ⊆ D, q Z := by
  rw [totalCharge]
  congr 1
  ext Z
  simp

/-- Conjugation by a translation of a sum of covariant terms. -/
private theorem conj_sum_filter [Fintype n] {W : Matrix n n ℂ}
    (hcov : ∀ Z, W * q Z * Wᴴ = q (Z.image s))
    {c c' : Finset V → Prop} [DecidablePred c] [DecidablePred c']
    (hc : ∀ Z, c' (Z.image s) ↔ c Z) :
    W * (∑ Z with c Z, q Z) * Wᴴ = ∑ Z with c' Z, q Z := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl fun Z _ ↦ hcov Z, Finset.sum_filter,
    Finset.sum_filter, ← Equiv.sum_comp (Equiv.finsetCongr s)
      (fun Z ↦ if c' Z then q Z else 0)]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  simp only [Equiv.finsetCongr_apply, Finset.map_eq_image, Equiv.coe_toEmbedding, hc]

private theorem image_subset_circleHalf_iff (h : IsCircleTranslation G π s) {Z : Finset V} :
    Z.image s ⊆ circleHalf π (a + 1) ↔ Z ⊆ circleHalf π a := by
  simp only [Finset.subset_iff, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, h.apply_mem_circleHalf]

/-- A translation moves the charge of the half circle that starts at `a` to the next one. -/
theorem IsCircleTranslation.conj_totalCharge_circleHalf [Fintype n]
    (h : IsCircleTranslation G π s) {W : Matrix n n ℂ}
    (hcov : ∀ Z, W * q Z * Wᴴ = q (Z.image s)) (a : ZMod L) :
    W * totalCharge q (circleHalf π a) * Wᴴ = totalCharge q (circleHalf π (a + 1)) := by
  rw [totalCharge_eq_sum_filter, totalCharge_eq_sum_filter]
  exact conj_sum_filter hcov fun Z ↦ image_subset_circleHalf_iff h

/-- **A translation moves each layer to the next.** -/
theorem IsCircleTranslation.conj_layerCharge [Fintype n] (h : IsCircleTranslation G π s)
    {W : Matrix n n ℂ}
    (hcov : ∀ Z, W * q Z * Wᴴ = q (Z.image s)) (a : ZMod L) :
    W * layerCharge q π a * Wᴴ = layerCharge q π (a + 1) := by
  refine conj_sum_filter hcov fun Z ↦ and_congr (image_subset_circleHalf_iff h) ?_
  simp only [Finset.not_disjoint_iff, Finset.mem_image, exists_exists_and_eq_and,
    h.apply_mem_circleSlice]

omit [DecidableEq V] in
/-- A region of the half circle avoids the slice `0` exactly when it lies in the half circle that
starts at `1`. -/
private theorem subset_circleHalf_one_iff [NeZero L] {Z : Finset V} (hZ : Z ⊆ circleHalf π 0) :
    Z ⊆ circleHalf π 1 ↔ Disjoint Z (circleSlice π 0) := by
  rw [Finset.disjoint_left]
  refine forall₂_congr fun x hx ↦ ?_
  rw [← zero_add (1 : ZMod L), mem_circleHalf_add_one_iff (hZ hx), mem_circleSlice]

/-- The charge of the half circle without its layer at `0` is the sum of the terms that avoid the
slice `0`. -/
theorem totalCharge_circleHalf_sub_layerCharge :
    totalCharge q (circleHalf π 0) - layerCharge q π 0 =
      ∑ Z with Z ⊆ circleHalf π 0 ∧ Disjoint Z (circleSlice π 0), q Z := by
  rw [totalCharge_eq_sum_filter, layerCharge, sub_eq_iff_eq_add',
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  by_cases h0 : Z ⊆ circleHalf π 0 <;> by_cases h1 : Disjoint Z (circleSlice π 0) <;> simp [h0, h1]

/-- **The charge moved by a translation**: the translation of the charge of the half circle differs
from it by minus the layer at `0` and the sum of the terms in the half circle that starts at `1`
which leave the half circle, near the slice `L / 2`. Bachmann, Bols, De Roeck and Fraas,
arXiv:2001.06458, eq. `translation`, for charges of finite range. -/
theorem IsCircleTranslation.conj_totalCharge_circleHalf_sub [NeZero L] [Fintype n]
    (h : IsCircleTranslation G π s) {W : Matrix n n ℂ}
    (hcov : ∀ Z, W * q Z * Wᴴ = q (Z.image s)) :
    W * totalCharge q (circleHalf π 0) * Wᴴ - totalCharge q (circleHalf π 0) =
      -layerCharge q π 0 + ∑ Z with Z ⊆ circleHalf π 1 ∧ ¬Z ⊆ circleHalf π 0, q Z := by
  rw [h.conj_totalCharge_circleHalf hcov, zero_add, layerCharge, totalCharge_eq_sum_filter,
    totalCharge_eq_sum_filter, ← sub_eq_zero]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun Z _ ↦ ?_
  by_cases h0 : Z ⊆ circleHalf π 0
  · have h2 := subset_circleHalf_one_iff h0
    by_cases h1 : Z ⊆ circleHalf π 1
    · simp [h0, h1, h2.mp h1]
    · simp [h0, h1, show ¬Disjoint Z (circleSlice π 0) from fun hd ↦ h1 (h2.mpr hd)]
  · by_cases h1 : Z ⊆ circleHalf π 1 <;> simp [h0, h1]

omit [DecidableEq V] in
/-- Two layers containing the same region are equal. -/
private theorem eq_of_layer [NeZero L] {Z : Finset V} {a b : ZMod L}
    (ha : Z ⊆ circleHalf π a ∧ ¬Disjoint Z (circleSlice π a))
    (hb : Z ⊆ circleHalf π b ∧ ¬Disjoint Z (circleSlice π b)) : a = b := by
  obtain ⟨x, hxZ, hx⟩ := Finset.not_disjoint_iff.mp ha.2
  obtain ⟨y, hyZ, hy⟩ := Finset.not_disjoint_iff.mp hb.2
  rw [mem_circleSlice] at hx hy
  have h1 := mem_circleHalf.mp (hb.1 hxZ)
  have h2 := mem_circleHalf.mp (ha.1 hyZ)
  rw [hx] at h1
  rw [hy] at h2
  by_contra hab
  have : NeZero (a - b) := ⟨sub_ne_zero.mpr hab⟩
  have h3 := ZMod.val_neg_of_ne_zero (a - b)
  rw [neg_sub] at h3
  have := (a - b).val_lt
  omega

omit [DecidableEq V] in
/-- A nonzero term with a nonempty region lies in a layer. -/
private theorem exists_layer {R : ℕ}
    (hπ : ∀ x y, ((π y - π x).valMinAbs.natAbs : ℕ∞) ≤ G.edist x y)
    (hq : HasChargeRange G q R) (hL : 4 * R + 2 ≤ L)
    {Z : Finset V} (hZ : q Z ≠ 0) (hne : Z.Nonempty) :
    ∃ a, Z ⊆ circleHalf π a ∧ ¬Disjoint Z (circleSlice π a) := by
  obtain ⟨z₀, hz₀⟩ := hne
  set t : V → ℤ := fun z ↦ (π z - π z₀).valMinAbs with ht
  obtain ⟨z₁, hz₁, hmin⟩ := Z.exists_min_image t ⟨z₀, hz₀⟩
  refine ⟨π z₁, fun z hz ↦ ?_, Finset.not_disjoint_iff.mpr ⟨z₁, hz₁, mem_circleSlice.mpr rfl⟩⟩
  have hb (z) (hz : z ∈ Z) : |t z| ≤ R := by
    have h := (hπ z₀ z).trans (hq Z hZ z₀ hz₀ z hz)
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  have h1 : π z - π z₁ = ((t z - t z₁ : ℤ) : ZMod L) := by
    push_cast
    simp only [ht, ZMod.coe_valMinAbs]
    ring
  have h2 : 0 ≤ t z - t z₁ := sub_nonneg.mpr (hmin z hz)
  have h3 := abs_le.mp (hb z hz)
  have h4 := abs_le.mp (hb z₁ hz₁)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h2
  rw [mem_circleHalf, h1, hk, Int.cast_natCast, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- **The layers add up to the total charge** without its term for the empty region, for terms of
range `R` and `L ≥ 4 R + 2`: every term with a nonempty region lies in exactly one layer. -/
theorem sum_layerCharge [NeZero L] {R : ℕ}
    (hπ : ∀ x y, ((π y - π x).valMinAbs.natAbs : ℕ∞) ≤ G.edist x y)
    (hq : HasChargeRange G q R) (hL : 4 * R + 2 ≤ L) :
    ∑ a, layerCharge q π a = ∑ Z with Z.Nonempty, q Z := by
  simp only [layerCharge, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  by_cases hZ : q Z = 0
  · simp [hZ]
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨a, ha⟩ := exists_layer hπ hq hL hZ hne
  rw [ite_eq_left hne, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
    fun b _ hb ↦ ite_eq_right fun hb' ↦ hb (eq_of_layer hb' ha), ite_eq_left ha]

omit [DecidableEq V] in
/-- The total charge without its term for the empty region. -/
theorem totalCharge_univ_sub (q : Finset V → Matrix n n ℂ) :
    totalCharge q Finset.univ - q ∅ = ∑ Z with Z.Nonempty, q Z := by
  classical
  have h : ∑ Z with ¬Z.Nonempty, q Z = q ∅ :=
    Finset.sum_eq_single_of_mem ∅ (by simp) fun Z hZ hne ↦
      absurd (Finset.ne_empty_iff_nonempty.mp hne) (Finset.mem_filter.mp hZ).2
  rw [totalCharge_eq_sum_filter, Finset.filter_true_of_mem fun Z _ ↦ Finset.subset_univ Z,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ Finset.Nonempty, h, add_sub_cancel_right]

/-- **The layers of on-site charges** are the charges of the slices in the half circles. -/
theorem layerCharge_onSiteCharge (q : V → Matrix n n ℂ) (π : V → ZMod L) (a : ZMod L) :
    layerCharge (onSiteCharge q) π a = regionCharge q (circleHalf π a ∩ circleSlice π a) := by
  rw [layerCharge, regionCharge,
    ← Finset.sum_subset (s₁ := (circleHalf π a ∩ circleSlice π a).map
      ⟨({·}), Finset.singleton_injective⟩)
    (fun Z hZ ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hZ
      rw [Finset.mem_inter] at hv
      simpa [Finset.singleton_subset_iff] using hv)
    (fun Z hZ hZ' ↦ onSiteCharge_eq_zero q fun v hv ↦ hZ' (by
      subst hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.singleton_subset_iff,
        Finset.disjoint_singleton_left, not_not] at hZ
      exact Finset.mem_map_of_mem _ (Finset.mem_inter.mpr hZ))), Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ ↦ onSiteCharge_singleton q v

end Layer

end ManyBody
