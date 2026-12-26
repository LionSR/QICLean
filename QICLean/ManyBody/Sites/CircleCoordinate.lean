/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.GraphBall
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Graphs with a coordinate on a circle

Let `π : V → ℤ_L` be a coordinate on the vertices of a graph which does not increase distances. The
strips of vertices with coordinate near a point of the circle and the half circles `{0 ≤ π x - a <
L / 2}` cut the graph into two parts with two distant boundaries. A translation of the graph along
the circle is a permutation that moves every vertex by at most one step and increases the coordinate
by one. The examples are the discrete tori with one of their coordinates, and the products
`ℤ_L □ G` of a circle with any graph `G`.

## Main definitions

* `ManyBody.circleSlice`, `ManyBody.circleStrip`, `ManyBody.circleHalf` — the vertices with a given
  coordinate, with a coordinate near a given one, and with a coordinate in a half circle.
* `ManyBody.IsCircleTranslation` — a translation of a graph along a circle.
* `ManyBody.circleShift` — the translation of a product of a circle and a set.

## Main results

* `ManyBody.le_natAbs_valMinAbs_sub_of_mem_circleStrip` — the two boundaries of a half circle are
  distant.
* `ManyBody.subset_circleHalf_or_subset_circleStrip` — a set of small diameter that crosses the
  boundary of a half circle lies near one of its two ends.
* `ManyBody.isCircleTranslation_boxProd` — the translation of the product of a circle with a graph.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: spatiall setup`.
* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec: flsm`.
-/

@[expose] public section

namespace ManyBody

variable {V : Type*} {L : ℕ}

/-! ### Distances on the circle -/

/-- The triangle inequality on the circle. -/
theorem natAbs_valMinAbs_sub_le (a b c : ZMod L) :
    (a - c).valMinAbs.natAbs ≤ (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := by
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

/-- The coordinates `0` and `L / 2` are at distance `L / 2` on the circle. -/
theorem natAbs_valMinAbs_half : (((L / 2 : ℕ) : ZMod L)).valMinAbs.natAbs = L / 2 := by
  rw [ZMod.valMinAbs_natCast_of_le_half le_rfl, Int.natAbs_natCast]

/-- The point `1` of the circle is at distance at most one from `0`. -/
theorem natAbs_valMinAbs_one_le [NeZero L] : ((1 : ZMod L)).valMinAbs.natAbs ≤ 1 := by
  rcases Nat.lt_or_ge L 2 with hL | hL
  · have hL1 : L = 1 := by have := NeZero.ne L; omega
    subst hL1
    rw [Subsingleton.elim (1 : ZMod 1) 0]
    simp
  · have := ZMod.valMinAbs_natCast_of_le_half (n := L) (a := 1) (by omega)
    rw [Nat.cast_one] at this
    simp [this]

/-- On the circle, a step of length at most `R` from `[0, L / 2)` to `[L / 2, L)` starts within `R`
of `0` or of `L / 2`. -/
private theorem natAbs_valMinAbs_le_or_of_crossing [NeZero L] {R : ℕ} {a b : ZMod L}
    (ha : a.val < L / 2) (hb : L / 2 ≤ b.val) (hab : (b - a).valMinAbs.natAbs ≤ R) :
    (a - 0).valMinAbs.natAbs ≤ R ∨ (a - ((L / 2 : ℕ) : ZMod L)).valMinAbs.natAbs ≤ R := by
  have hbL := b.val_lt
  have hh : ((L / 2 : ℕ) : ZMod L).val = L / 2 := ZMod.val_natCast_of_lt (by omega)
  rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub (by omega)] at hab
  rw [sub_zero, ← ZMod.natAbs_valMinAbs_neg (a - _), neg_sub, ZMod.valMinAbs_natAbs_eq_min,
    ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub (by omega), hh]
  omega

/-- The `r`-neighbourhood of a set of diameter at most `R` has diameter at most `R + 2 r`. -/
theorem edist_le_of_mem_graphNeighborhood [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {R r : ℕ} (hS : ∀ x ∈ S, ∀ y ∈ S, G.edist x y ≤ R) :
    ∀ x ∈ graphNeighborhood G S r, ∀ y ∈ graphNeighborhood G S r,
      G.edist x y ≤ ((R + 2 * r : ℕ) : ℕ∞) := fun x hx y hy ↦ by
  obtain ⟨a, ha, hax⟩ := mem_graphNeighborhood.mp hx
  obtain ⟨b, hb, hby⟩ := mem_graphNeighborhood.mp hy
  calc G.edist x y ≤ G.edist x b + G.edist b y := G.edist_triangle
    _ ≤ G.edist x a + G.edist a b + G.edist b y := add_le_add_left G.edist_triangle _
    _ ≤ r + R + r :=
        add_le_add (add_le_add (SimpleGraph.edist_comm.trans_le hax) (hS a ha b hb)) hby
    _ = ((R + 2 * r : ℕ) : ℕ∞) := by push_cast; ring

/-! ### Slices, strips and half circles -/

section Regions

variable [Fintype V]

/-- The slice `{x | π x = a}` of the vertices with coordinate `a`. -/
def circleSlice (π : V → ZMod L) (a : ZMod L) : Finset V := {x | π x = a}

/-- The strip of vertices whose coordinate is within `w` of `a` on the circle. -/
def circleStrip (π : V → ZMod L) (a : ZMod L) (w : ℕ) : Finset V :=
  {x | (π x - a).valMinAbs.natAbs ≤ w}

/-- The vertices `{x | 0 ≤ π x - a < L / 2}` whose coordinate is in the half circle that starts at
`a`. -/
def circleHalf (π : V → ZMod L) (a : ZMod L) : Finset V := {x | (π x - a).val < L / 2}

variable {π : V → ZMod L} {a b : ZMod L} {x y : V}

@[simp]
theorem mem_circleSlice : x ∈ circleSlice π a ↔ π x = a := by simp [circleSlice]

theorem mem_circleStrip {w : ℕ} : x ∈ circleStrip π a w ↔ (π x - a).valMinAbs.natAbs ≤ w := by
  simp [circleStrip]

theorem mem_circleHalf : x ∈ circleHalf π a ↔ (π x - a).val < L / 2 := by simp [circleHalf]

theorem circleSlice_subset_circleStrip (π : V → ZMod L) (a : ZMod L) (w : ℕ) :
    circleSlice π a ⊆ circleStrip π a w := fun x hx ↦ by
  rw [mem_circleSlice] at hx
  simp [mem_circleStrip, hx]

theorem circleStrip_subset {w w' : ℕ} (h : w + (a - b).valMinAbs.natAbs ≤ w') :
    circleStrip π a w ⊆ circleStrip π b w' := fun x hx ↦ by
  rw [mem_circleStrip] at hx ⊢
  exact (natAbs_valMinAbs_sub_le _ a _).trans (by omega)

/-- Vertices in the strips around `0` and around `L / 2` have distant coordinates. -/
theorem le_natAbs_valMinAbs_sub_of_mem_circleStrip {w w' : ℕ}
    (hx : x ∈ circleStrip π 0 w) (hy : y ∈ circleStrip π ((L / 2 : ℕ) : ZMod L) w') :
    L / 2 - (w + w') ≤ (π y - π x).valMinAbs.natAbs := by
  rw [mem_circleStrip] at hx hy
  have h1 := natAbs_valMinAbs_sub_le ((L / 2 : ℕ) : ZMod L) (π y) 0
  have h2 := natAbs_valMinAbs_sub_le (π y) (π x) 0
  rw [sub_zero, natAbs_valMinAbs_half, ← ZMod.natAbs_valMinAbs_neg, neg_sub] at h1
  omega

/-- The neighbourhood of a strip is contained in the wider strip, for a coordinate that does not
increase distances. -/
theorem graphNeighborhood_circleStrip_subset [DecidableEq V] {G : SimpleGraph V}
    (hπ : ∀ x y, ((π y - π x).valMinAbs.natAbs : ℕ∞) ≤ G.edist x y) (a : ZMod L) (w r : ℕ) :
    graphNeighborhood G (circleStrip π a w) r ⊆ circleStrip π a (w + r) := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_graphNeighborhood.mp hy
  rw [mem_circleStrip] at hx ⊢
  have h1 : (π y - π x).valMinAbs.natAbs ≤ r := by exact_mod_cast (hπ x y).trans hxy
  have h2 := natAbs_valMinAbs_sub_le (π y) (π x) a
  omega

/-- A set of diameter at most `R` lies inside the half circle that starts at `0`, outside it, or in
one of the strips of half width `2 R` around the coordinates `0` and `L / 2`. -/
theorem subset_circleHalf_or_subset_circleStrip [NeZero L] {G : SimpleGraph V}
    (hπ : ∀ x y, ((π y - π x).valMinAbs.natAbs : ℕ∞) ≤ G.edist x y) {R : ℕ} {S : Finset V}
    (hS : ∀ x ∈ S, ∀ y ∈ S, G.edist x y ≤ R) :
    S ⊆ circleHalf π 0 ∨ Disjoint S (circleHalf π 0) ∨ S ⊆ circleStrip π 0 (2 * R) ∨
      S ⊆ circleStrip π ((L / 2 : ℕ) : ZMod L) (2 * R) := by
  classical
  by_cases h₁ : S ⊆ circleHalf π 0
  · exact Or.inl h₁
  by_cases h₂ : Disjoint S (circleHalf π 0)
  · exact Or.inr (Or.inl h₂)
  obtain ⟨y, hyS, hy⟩ := Finset.not_subset.mp h₁
  obtain ⟨x, hxS, hx⟩ := Finset.not_disjoint_iff.mp h₂
  have hdist (z : V) (hz : z ∈ S) : (π z - π x).valMinAbs.natAbs ≤ R := by
    exact_mod_cast (hπ x z).trans (hS x hxS z hz)
  have hsub {a : ZMod L} (ha : (π x - a).valMinAbs.natAbs ≤ R) : S ⊆ circleStrip π a (2 * R) :=
    fun z hz ↦ by
      rw [mem_circleStrip]
      have := natAbs_valMinAbs_sub_le (π z) (π x) a
      have := hdist z hz
      omega
  rw [mem_circleHalf, sub_zero] at hx hy
  rcases natAbs_valMinAbs_le_or_of_crossing hx (not_lt.mp hy) (hdist y hyS) with h | h
  exacts [Or.inr (Or.inr (Or.inl (hsub h))), Or.inr (Or.inr (Or.inr (hsub h)))]

end Regions

/-! ### Translations along the circle -/

/-- **A translation of a graph along a circle.** The coordinate `π : V → ℤ_L` changes by at most one
along every edge, and the permutation `s` of the vertices moves every vertex by at most one step and
increases its coordinate by one. For the product of a circle with a graph this is the shift along
the circle in Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec: flsm`. -/
structure IsCircleTranslation (G : SimpleGraph V) (π : V → ZMod L) (s : Equiv.Perm V) : Prop where
  /-- The coordinate changes by at most one along every edge. -/
  natAbs_valMinAbs_sub_le_one : ∀ x y, G.Adj x y → (π y - π x).valMinAbs.natAbs ≤ 1
  /-- The translation increases the coordinate by one. -/
  map_apply : ∀ x, π (s x) = π x + 1
  /-- The translation moves every vertex by at most one step. -/
  edist_apply_le : ∀ x, G.edist x (s x) ≤ 1

namespace IsCircleTranslation

variable {G : SimpleGraph V} {π : V → ZMod L} {s : Equiv.Perm V}

/-- The coordinates of two vertices are no further apart than the vertices. -/
theorem natAbs_valMinAbs_sub_le_edist (h : IsCircleTranslation G π s) (x y : V) :
    ((π y - π x).valMinAbs.natAbs : ℕ∞) ≤ G.edist x y := by
  simpa using SimpleGraph.natAbs_valMinAbs_sub_le_edist (Γ := G) (by decide : 0 < (1 : ℕ)) π
    h.natAbs_valMinAbs_sub_le_one x y

/-- The translate of a region is contained in its neighbourhood of radius `1`. -/
theorem image_subset [Fintype V] [DecidableEq V] (h : IsCircleTranslation G π s) (S : Finset V) :
    S.image s ⊆ graphNeighborhood G S 1 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact mem_graphNeighborhood.mpr ⟨x, hx, by exact_mod_cast h.edist_apply_le x⟩

/-- All slices have the same number of vertices. -/
theorem card_circleSlice_eq [Fintype V] [NeZero L] (h : IsCircleTranslation G π s) (a : ZMod L) :
    (circleSlice π a).card = (circleSlice π 0).card := by
  have hstep (a : ZMod L) : (circleSlice π (a + 1)).card = (circleSlice π a).card :=
    (Finset.card_equiv s fun x ↦ by simp [h.map_apply]).symm
  rw [← ZMod.natCast_zmod_val a]
  induction a.val with
  | zero => rw [Nat.cast_zero]
  | succ n ih => rw [Nat.cast_succ, hstep, ih]

/-- The number of vertices is the length of the circle times the number of vertices in a slice. -/
theorem card_eq_mul [Fintype V] [NeZero L] (h : IsCircleTranslation G π s) :
    Fintype.card V = L * (circleSlice π 0).card := by
  classical
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)]
  exact (Finset.sum_congr rfl fun a _ ↦ h.card_circleSlice_eq a).trans (by simp [ZMod.card])

end IsCircleTranslation

/-- The translation `(a, x) ↦ (a + 1, x)` of a product of the circle `ℤ_L` and a set. -/
def circleShift (L : ℕ) (V : Type*) : Equiv.Perm (ZMod L × V) :=
  (Equiv.addRight 1).prodCongr (Equiv.refl V)

theorem circleShift_apply (x : ZMod L × V) : circleShift L V x = (x.1 + 1, x.2) := rfl

/-- A slice of the product of a circle and a set has as many elements as the set. -/
theorem card_circleSlice_fst [NeZero L] [Fintype V] (a : ZMod L) :
    (circleSlice (Prod.fst : ZMod L × V → ZMod L) a).card = Fintype.card V := by
  rw [show circleSlice (Prod.fst : ZMod L × V → ZMod L) a = {a} ×ˢ Finset.univ by
    ext x
    rw [mem_circleSlice, Finset.mem_product, Finset.mem_singleton]
    simp, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ]

/-- **The product of a circle with a graph** is translated along the circle. Bachmann, Bols, De
Roeck and Fraas, arXiv:2001.06458, Section `sec: flsm`. -/
theorem isCircleTranslation_boxProd [NeZero L] (G : SimpleGraph V) :
    IsCircleTranslation (SimpleGraph.circulantGraph {(1 : ZMod L)} □ G) Prod.fst
      (circleShift L V) where
  natAbs_valMinAbs_sub_le_one x y hxy := by
    rcases SimpleGraph.boxProd_adj.mp hxy with ⟨h, -⟩ | ⟨-, h⟩
    · obtain ⟨-, h | h⟩ := (SimpleGraph.circulantGraph_adj _ _ _).mp h <;>
        rw [Set.mem_singleton_iff] at h
      · rw [← ZMod.natAbs_valMinAbs_neg, neg_sub, h]
        exact natAbs_valMinAbs_one_le
      · rw [h]
        exact natAbs_valMinAbs_one_le
    · simp [h]
  map_apply _ := rfl
  edist_apply_le x := by
    rw [SimpleGraph.edist_boxProd, circleShift_apply, SimpleGraph.edist_self, add_zero]
    rcases eq_or_ne x.1 (x.1 + 1) with h | h
    · rw [← h, SimpleGraph.edist_self]
      exact zero_le
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr
        ((SimpleGraph.circulantGraph_adj _ _ _).mpr ⟨h, Or.inr (by simp)⟩)).le

end ManyBody
