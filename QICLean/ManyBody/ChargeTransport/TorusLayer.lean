/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Torus

/-!
# Translations and layers of the torus

The translation by one site in a direction `j` of the torus `ℤ_L^d` and the hyperplane slices
`{x_j = a}`. For a charge `Q_D = ∑_{Z ⊆ D} q_Z` with terms of range `R`, the layer at the slice
`a` is the sum of the terms whose region lies in the half torus `{0 ≤ x_j - a < L / 2}` that starts
at `a` and meets the slice `a`. A translation moves the charge of the half torus by the layer at
`0` and a sum of terms near the slice `L / 2`, and each layer to the next; for `L ≥ 4 R + 2` every
term with a nonempty region lies in exactly one layer, so that the layers add up to the total
charge without its term for the empty region. For on-site charges the layer at `a` is the charge
of the slice `a`.

## Main definitions

* `ManyBody.torusShift` — the translation by one site in a direction of the torus.
* `ManyBody.torusSlice` — the hyperplane slice with a given coordinate.
* `ManyBody.halfTorusFrom` — the half torus that starts at a slice.
* `ManyBody.layerCharge` — the layer of a charge at a slice.

## Main results

* `ManyBody.conj_totalCharge_halfTorus_sub` — the charge moved by a translation.
* `ManyBody.conj_layerCharge` — a translation moves each layer to the next.
* `ManyBody.sum_layerCharge` — the layers add up to the total charge.
* `ManyBody.layerCharge_onSiteCharge` — the layers of on-site charges are the slices.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec: flsm`, eq. `translation`.
-/

@[expose] public section

open Matrix

namespace ManyBody

variable {d L : ℕ}

/-- The translation `x ↦ x + e_j` of the torus. -/
def torusShift (L : ℕ) (j : Fin d) : Equiv.Perm (Fin d → ZMod L) :=
  Equiv.addRight (Pi.single j 1)

theorem torusShift_apply (j : Fin d) (x : Fin d → ZMod L) :
    torusShift L j x = x + Pi.single j 1 := rfl

/-- The hyperplane slice `{x | x_j = a}` of the torus. Bachmann, Bols, De Roeck and Fraas,
arXiv:1810.07351, Section `sec: example two`, where it is denoted `[a]`. -/
def torusSlice [NeZero L] (j : Fin d) (a : ZMod L) : Finset (Fin d → ZMod L) := {x | x j = a}

section Shift

variable [NeZero L]

theorem mem_torusSlice {j : Fin d} {a : ZMod L} {x : Fin d → ZMod L} :
    x ∈ torusSlice j a ↔ x j = a := by simp [torusSlice]

theorem torusSlice_subset_torusStrip (j : Fin d) (a : ZMod L) (w : ℕ) :
    torusSlice j a ⊆ torusStrip j a w := fun x hx ↦ by
  rw [mem_torusSlice] at hx
  simp [mem_torusStrip, hx]

/-- The translate of a region is contained in its neighbourhood of radius `1`. -/
theorem image_torusShift_subset (j : Fin d) (S : Finset (Fin d → ZMod L)) :
    S.image (torusShift L j) ⊆ graphNeighborhood (torusGraph d L) S 1 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  refine mem_graphNeighborhood.mpr ⟨x, hx, ?_⟩
  rcases eq_or_ne x (torusShift L j x) with h | h
  · rw [← h, SimpleGraph.edist_self]
    exact zero_le
  · refine (SimpleGraph.edist_eq_one_iff_adj.mpr ?_).le
    rw [torusGraph, SimpleGraph.circulantGraph_adj]
    exact ⟨h, Or.inr ⟨j, by rw [torusShift_apply, add_sub_cancel_left]⟩⟩

/-- The charge of the translated half torus: a translation removes the slice at `0` and adds the
slice at `L / 2`. -/
theorem sum_halfTorus_torusShift {M : Type*} [AddCommGroup M] (q : (Fin d → ZMod L) → M)
    (j : Fin d) : ∑ x ∈ halfTorus j, q (torusShift L j x) =
      ∑ x ∈ halfTorus j, q x - ∑ x ∈ torusSlice j 0, q x +
        ∑ x ∈ torusSlice j ((L / 2 : ℕ) : ZMod L), q x := by
  have hL := NeZero.pos L
  have hhalf : ((L / 2 : ℕ) : ZMod L).val = L / 2 := ZMod.val_natCast_of_lt (by omega)
  have h1 : ∑ x ∈ halfTorus j, q (torusShift L j x) =
      ∑ x, if (x j - 1).val < L / 2 then q x else 0 := by
    rw [halfTorus, Finset.sum_filter,
      ← Equiv.sum_comp (torusShift L j) fun x ↦ if (x j - 1).val < L / 2 then q x else 0]
    simp [torusShift_apply]
  rw [h1, sub_add_eq_add_sub, eq_sub_iff_add_eq, halfTorus, torusSlice, torusSlice,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := (x j).val_lt
  have h2 : x j = ((L / 2 : ℕ) : ZMod L) ↔ (x j).val = L / 2 := by
    conv_rhs => rw [← hhalf, (ZMod.val_injective L).eq_iff]
  by_cases h0 : x j = 0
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
  · have hpos : 0 < (x j).val := Nat.pos_of_ne_zero fun h ↦ h0 ((ZMod.val_eq_zero _).mp h)
    have h3 : (x j - 1).val = (x j).val - 1 := by
      have h1L : (1 : ZMod L).val = 1 := by
        rw [ZMod.val_one'' (by omega)]
      rw [ZMod.val_sub (by omega), h1L]
    simp only [h2]
    rw [h3, ite_eq_right h0, add_zero]
    split_ifs <;> first | omega | simp

end Shift

/-! ### The half torus that starts at a slice -/

section Half

variable [NeZero L] {j : Fin d} {a : ZMod L} {x : Fin d → ZMod L}

/-- The half torus `{x | 0 ≤ x_j - a < L / 2}` that starts at the slice `a`; for `a = 0` it is
`halfTorus j`. -/
def halfTorusFrom (j : Fin d) (a : ZMod L) : Finset (Fin d → ZMod L) := {x | (x j - a).val < L / 2}

theorem mem_halfTorusFrom : x ∈ halfTorusFrom j a ↔ (x j - a).val < L / 2 := by
  simp [halfTorusFrom]

theorem halfTorusFrom_zero (j : Fin d) : halfTorusFrom j (0 : ZMod L) = halfTorus j := by
  ext x
  simp [halfTorusFrom, halfTorus]

omit [NeZero L] in
theorem torusShift_apply_self (j : Fin d) (x : Fin d → ZMod L) : torusShift L j x j = x j + 1 := by
  simp [torusShift_apply]

theorem torusShift_mem_halfTorusFrom :
    torusShift L j x ∈ halfTorusFrom j (a + 1) ↔ x ∈ halfTorusFrom j a := by
  simp only [mem_halfTorusFrom, torusShift_apply_self, add_sub_add_right_eq_sub]

theorem torusShift_mem_torusSlice :
    torusShift L j x ∈ torusSlice j (a + 1) ↔ x ∈ torusSlice j a := by
  simp only [mem_torusSlice, torusShift_apply_self, add_left_inj]

/-- The slice `a` lies in the half torus that starts at `a`. -/
theorem torusSlice_subset_halfTorusFrom (hL : 2 ≤ L) (j : Fin d) (a : ZMod L) :
    torusSlice j a ⊆ halfTorusFrom j a := fun x hx ↦ by
  rw [mem_torusSlice] at hx
  rw [mem_halfTorusFrom, hx, sub_self, ZMod.val_zero]
  omega

private theorem val_sub_one (y : ZMod L) : (y - 1).val = if y = 0 then L - 1 else y.val - 1 := by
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

/-- A site of the half torus that starts at `a` lies in the one that starts at `a + 1` unless it
lies in the slice `a`. -/
theorem mem_halfTorusFrom_add_one_iff (hx : x ∈ halfTorusFrom j a) :
    x ∈ halfTorusFrom j (a + 1) ↔ x j ≠ a := by
  rw [mem_halfTorusFrom] at hx ⊢
  rw [← sub_sub, val_sub_one]
  split_ifs with h
  · rw [h, ZMod.val_zero] at hx
    simp only [sub_eq_zero.mp h, ne_eq, not_true_eq_false, iff_false, not_lt]
    omega
  · exact iff_of_true (by omega) fun h' ↦ h (sub_eq_zero.mpr h')

/-- A site of the half torus that starts at `a + 1` lies in the one that starts at `a` unless it
lies in the slice `a + L / 2`. -/
theorem eq_of_mem_halfTorusFrom_add_one (hx : x ∈ halfTorusFrom j (a + 1))
    (hx' : x ∉ halfTorusFrom j a) : x j = a + ((L / 2 : ℕ) : ZMod L) := by
  rw [mem_halfTorusFrom] at hx hx'
  rw [← sub_sub, val_sub_one] at hx
  have := NeZero.pos L
  split_ifs at hx with h
  · rw [h, ZMod.val_zero] at hx'
    omega
  · rw [← sub_eq_iff_eq_add', ← ZMod.natCast_zmod_val (x j - a)]
    congr 1
    omega

end Half

/-! ### Layers -/

section Layer

variable [NeZero L] {n : Type*} {q : Finset (Fin d → ZMod L) → Matrix n n ℂ} {j : Fin d}

/-- **The layer of a charge at the slice `a`**: the sum of the terms `q_Z` whose region `Z` lies
in the half torus that starts at `a` and meets the slice `a`. For on-site charges it is the
charge `Q_{[a]}` of the slice, the charge that a translation moves through the boundary of the half
torus in Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec: flsm`, eq.
`translation`. -/
noncomputable def layerCharge (q : Finset (Fin d → ZMod L) → Matrix n n ℂ) (j : Fin d)
    (a : ZMod L) : Matrix n n ℂ :=
  ∑ Z with Z ⊆ halfTorusFrom j a ∧ ¬Disjoint Z (torusSlice j a), q Z

theorem totalCharge_eq_sum_filter (q : Finset (Fin d → ZMod L) → Matrix n n ℂ)
    (D : Finset (Fin d → ZMod L)) : totalCharge q D = ∑ Z with Z ⊆ D, q Z := by
  rw [totalCharge]
  congr 1
  ext Z
  simp

/-- Conjugation by a translation of a sum of covariant terms. -/
private theorem conj_sum_filter [Fintype n] {W : Matrix n n ℂ}
    (hcov : ∀ Z, W * q Z * Wᴴ = q (Z.image (torusShift L j)))
    {c c' : Finset (Fin d → ZMod L) → Prop} [DecidablePred c] [DecidablePred c']
    (hc : ∀ Z, c' (Z.image (torusShift L j)) ↔ c Z) :
    W * (∑ Z with c Z, q Z) * Wᴴ = ∑ Z with c' Z, q Z := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl fun Z _ ↦ hcov Z, Finset.sum_filter,
    Finset.sum_filter, ← Equiv.sum_comp (Equiv.finsetCongr (torusShift L j))
      (fun Z ↦ if c' Z then q Z else 0)]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  simp only [Equiv.finsetCongr_apply, Finset.map_eq_image, Equiv.coe_toEmbedding, hc]

private theorem image_subset_halfTorusFrom_iff {Z : Finset (Fin d → ZMod L)} {a : ZMod L} :
    Z.image (torusShift L j) ⊆ halfTorusFrom j (a + 1) ↔ Z ⊆ halfTorusFrom j a := by
  simp only [Finset.subset_iff, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, torusShift_mem_halfTorusFrom]

/-- A translation moves the charge of the half torus that starts at `a` to the next one. -/
theorem conj_totalCharge_halfTorusFrom [Fintype n] {W : Matrix n n ℂ}
    (hcov : ∀ Z, W * q Z * Wᴴ = q (Z.image (torusShift L j))) (a : ZMod L) :
    W * totalCharge q (halfTorusFrom j a) * Wᴴ = totalCharge q (halfTorusFrom j (a + 1)) := by
  rw [totalCharge_eq_sum_filter, totalCharge_eq_sum_filter]
  exact conj_sum_filter hcov fun Z ↦ image_subset_halfTorusFrom_iff

/-- **A translation moves each layer to the next.** -/
theorem conj_layerCharge [Fintype n] {W : Matrix n n ℂ}
    (hcov : ∀ Z, W * q Z * Wᴴ = q (Z.image (torusShift L j))) (a : ZMod L) :
    W * layerCharge q j a * Wᴴ = layerCharge q j (a + 1) := by
  refine conj_sum_filter hcov fun Z ↦ and_congr image_subset_halfTorusFrom_iff ?_
  simp only [Finset.not_disjoint_iff, Finset.mem_image, exists_exists_and_eq_and,
    torusShift_mem_torusSlice]

/-- A region of the half torus avoids the slice `0` exactly when it lies in the half torus that
starts at `1`. -/
private theorem subset_halfTorusFrom_one_iff {Z : Finset (Fin d → ZMod L)} (hZ : Z ⊆ halfTorus j) :
    Z ⊆ halfTorusFrom j 1 ↔ Disjoint Z (torusSlice j 0) := by
  rw [← halfTorusFrom_zero] at hZ
  rw [Finset.disjoint_left]
  refine forall₂_congr fun x hx ↦ ?_
  rw [← zero_add (1 : ZMod L), mem_halfTorusFrom_add_one_iff (hZ hx), mem_torusSlice]

/-- The charge of the half torus without its layer at `0` is the sum of the terms that avoid the
slice `0`. -/
theorem totalCharge_halfTorus_sub_layerCharge :
    totalCharge q (halfTorus j) - layerCharge q j 0 =
      ∑ Z with Z ⊆ halfTorus j ∧ Disjoint Z (torusSlice j 0), q Z := by
  rw [totalCharge_eq_sum_filter, layerCharge, halfTorusFrom_zero, sub_eq_iff_eq_add',
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  by_cases h0 : Z ⊆ halfTorus j <;> by_cases h1 : Disjoint Z (torusSlice j 0) <;> simp [h0, h1]

/-- **The charge moved by a translation**: the translation of the charge of the half torus differs
from it by minus the layer at `0` and the sum of the terms in the half torus that starts at `1`
which leave the half torus, near the slice `L / 2`. Bachmann, Bols, De Roeck and Fraas,
arXiv:2001.06458, eq. `translation`, for charges of finite range. -/
theorem conj_totalCharge_halfTorus_sub [Fintype n] {W : Matrix n n ℂ}
    (hcov : ∀ Z, W * q Z * Wᴴ = q (Z.image (torusShift L j))) :
    W * totalCharge q (halfTorus j) * Wᴴ - totalCharge q (halfTorus j) =
      -layerCharge q j 0 + ∑ Z with Z ⊆ halfTorusFrom j 1 ∧ ¬Z ⊆ halfTorus j, q Z := by
  rw [← halfTorusFrom_zero, conj_totalCharge_halfTorusFrom hcov, zero_add, layerCharge,
    halfTorusFrom_zero, totalCharge_eq_sum_filter, totalCharge_eq_sum_filter, ← sub_eq_zero]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun Z _ ↦ ?_
  by_cases h0 : Z ⊆ halfTorus j
  · have h := subset_halfTorusFrom_one_iff h0
    by_cases h1 : Z ⊆ halfTorusFrom j 1
    · simp [h0, h1, h.mp h1]
    · simp [h0, h1, show ¬Disjoint Z (torusSlice j 0) from fun hd ↦ h1 (h.mpr hd)]
  · by_cases h1 : Z ⊆ halfTorusFrom j 1 <;> simp [h0, h1]

/-- Two layers containing the same region are equal. -/
private theorem eq_of_layer {Z : Finset (Fin d → ZMod L)} {a b : ZMod L}
    (ha : Z ⊆ halfTorusFrom j a ∧ ¬Disjoint Z (torusSlice j a))
    (hb : Z ⊆ halfTorusFrom j b ∧ ¬Disjoint Z (torusSlice j b)) : a = b := by
  obtain ⟨x, hxZ, hx⟩ := Finset.not_disjoint_iff.mp ha.2
  obtain ⟨y, hyZ, hy⟩ := Finset.not_disjoint_iff.mp hb.2
  rw [mem_torusSlice] at hx hy
  have h1 := mem_halfTorusFrom.mp (hb.1 hxZ)
  have h2 := mem_halfTorusFrom.mp (ha.1 hyZ)
  rw [hx] at h1
  rw [hy] at h2
  by_contra hab
  have : NeZero (a - b) := ⟨sub_ne_zero.mpr hab⟩
  have h3 := ZMod.val_neg_of_ne_zero (a - b)
  rw [neg_sub] at h3
  have := (a - b).val_lt
  omega

/-- A nonzero term with a nonempty region lies in a layer. -/
private theorem exists_layer {R : ℕ} (hq : HasChargeRange (torusGraph d L) q R) (hL : 4 * R + 2 ≤ L)
    {Z : Finset (Fin d → ZMod L)} (hZ : q Z ≠ 0) (hne : Z.Nonempty) :
    ∃ a, Z ⊆ halfTorusFrom j a ∧ ¬Disjoint Z (torusSlice j a) := by
  obtain ⟨z₀, hz₀⟩ := hne
  set t : (Fin d → ZMod L) → ℤ := fun z ↦ (z j - z₀ j).valMinAbs with ht
  obtain ⟨z₁, hz₁, hmin⟩ := Z.exists_min_image t ⟨z₀, hz₀⟩
  refine ⟨z₁ j, fun z hz ↦ ?_, Finset.not_disjoint_iff.mpr ⟨z₁, hz₁, mem_torusSlice.mpr rfl⟩⟩
  have hb (z) (hz : z ∈ Z) : |t z| ≤ R := by
    have h := (natAbs_valMinAbs_sub_le_torusGraph_edist j z₀ z).trans (hq Z hZ z₀ hz₀ z hz)
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  have h1 : z j - z₁ j = ((t z - t z₁ : ℤ) : ZMod L) := by
    push_cast
    simp only [ht, ZMod.coe_valMinAbs]
    ring
  have h2 : 0 ≤ t z - t z₁ := sub_nonneg.mpr (hmin z hz)
  have h3 := abs_le.mp (hb z hz)
  have h4 := abs_le.mp (hb z₁ hz₁)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h2
  rw [mem_halfTorusFrom, h1, hk, Int.cast_natCast, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- **The layers add up to the total charge** without its term for the empty region, for terms of
range `R` and `L ≥ 4 R + 2`: every term with a nonempty region lies in exactly one layer. -/
theorem sum_layerCharge {R : ℕ}
    (hq : HasChargeRange (torusGraph d L) q R) (hL : 4 * R + 2 ≤ L) (j : Fin d) :
    ∑ a, layerCharge q j a = ∑ Z with Z.Nonempty, q Z := by
  simp only [layerCharge, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  by_cases hZ : q Z = 0
  · simp [hZ]
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨a, ha⟩ := exists_layer (j := j) hq hL hZ hne
  rw [ite_eq_left hne, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
    fun b _ hb ↦ ite_eq_right fun hb' ↦ hb (eq_of_layer hb' ha), ite_eq_left ha]

/-- The total charge without its term for the empty region. -/
theorem totalCharge_univ_sub (q : Finset (Fin d → ZMod L) → Matrix n n ℂ) :
    totalCharge q Finset.univ - q ∅ = ∑ Z with Z.Nonempty, q Z := by
  have h : ∑ Z with ¬Z.Nonempty, q Z = q ∅ :=
    Finset.sum_eq_single_of_mem ∅ (by simp) fun Z hZ hne ↦
      absurd (Finset.ne_empty_iff_nonempty.mp hne) (Finset.mem_filter.mp hZ).2
  rw [totalCharge_eq_sum_filter, Finset.filter_true_of_mem fun Z _ ↦ Finset.subset_univ Z,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ Finset.Nonempty, h, add_sub_cancel_right]

/-- **The layers of on-site charges** are the charges of the slices in the half tori. -/
theorem layerCharge_onSiteCharge (q : (Fin d → ZMod L) → Matrix n n ℂ) (j : Fin d) (a : ZMod L) :
    layerCharge (onSiteCharge q) j a = regionCharge q (halfTorusFrom j a ∩ torusSlice j a) := by
  rw [layerCharge, regionCharge,
    ← Finset.sum_subset (s₁ := (halfTorusFrom j a ∩ torusSlice j a).map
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
