/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Complex.Exponential
public import QICLean.Algebra.Combinatorics.LatticeDiameter
import QICLean.Algebra.Combinatorics.GateIncidence
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Finite integer boxes `Λ ⊆ ℤ^D`, `ℓ¹` geometry, and exponential decay sums

This module formalizes the finite integer box
`Λ = integerBox a b = ∏_{k=1}^D ([a_k, b_k] ∩ ℤ) ⊆ ℤ^D` equipped with the `ℓ¹`
(nearest-neighbor graph) distance `ManyBody.l1Dist`, inner boundary `ManyBody.boxBoundary`,
region-to-region distance `ManyBody.regionDist`, and site-to-region distance
`ManyBody.siteRegionDist`.

## Main definitions

* `ManyBody.integerBox` — the finite box `∏_{k=1}^D ([a_k, b_k] ∩ ℤ)` in `ℤ^D`.
* `ManyBody.l1Dist` — the `ℓ¹` graph distance on `ℤ^D`.
* `ManyBody.boxBoundary` — the inner boundary `∂A` of a region `A ⊆ Λ`.
* `ManyBody.regionDist` — the graph distance `dist(A, C)` between two regions in `Λ`.
* `ManyBody.siteRegionDist` — the graph distance `dist(A, y)` from a site to a region in `Λ`.

## Main results

* `ManyBody.exists_mem_boxBoundary_geodesic` — any `ℓ¹` geodesic from `x ∈ A` to `y ∉ A`
  inside the box passes through `∂A`.
* `ManyBody.exists_mem_boxBoundary_l1Dist_eq_siteRegionDist` — the distance from `y ∉ A` to a
  nonempty region `A` is achieved at a site of `∂A`.
* `ManyBody.card_l1Ball_le` — every `ℓ¹` ball of radius `r` in `Λ` has at most `(2 r + 1)^D` sites.
* `ManyBody.sum_weight_crossing_le` — the total weight of range-`r_H` terms crossing `∂A` is at
  most `(2 r_H + 1)^D · J · |∂A|`.
* `ManyBody.sum_exp_neg_l1Dist_le` — the geometric-series bound on `∑ y ∈ Λ, exp(-α · dist(x, y))`.
* `ManyBody.sum_exp_neg_siteRegionDist_le` — exponential sum bound over `C` in terms of `|∂A|`
  and `exp(-η · dist(A, C))`.

## References

* Isaac H. Kim, *Global Markov property of quantum Gibbs states* (`hexagon:2612.03328v1`),
  Sections 2, 4 (Eqs. 359–361), and 5.
-/

@[expose] public section

namespace ManyBody

/-! ### Core definitions -/

/-- A finite box `Λ = ∏_{k=1}^D ([a_k, b_k] ∩ ℤ)` in `ℤ^D`. -/
def integerBox {D : ℕ} (a b : Fin D → ℤ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun k ↦ Finset.Icc (a k) (b k)

/-- The `ℓ¹` (nearest-neighbor graph) distance on `ℤ^D`. -/
def l1Dist {D : ℕ} (x y : Fin D → ℤ) : ℕ :=
  ∑ k : Fin D, (x k - y k).natAbs

/-- The inner boundary `∂A` of a region `A` in a finite box `Λ = integerBox a b`:
sites in `A` having a nearest neighbor in `Λ \ A`. -/
def boxBoundary {D : ℕ} {a b : Fin D → ℤ}
    (A : Finset (integerBox a b)) : Finset (integerBox a b) :=
  A.filter fun x ↦ ∃ y : integerBox a b, y ∉ A ∧ l1Dist x.val y.val = 1

/-- Graph distance between two regions `A` and `C` (0 if either is empty). -/
def regionDist {D : ℕ} {a b : Fin D → ℤ}
    (A C : Finset (integerBox a b)) : ℕ :=
  if h : (A ×ˢ C).Nonempty then
    (A ×ˢ C).inf' h fun p ↦ l1Dist p.1.val p.2.val
  else 0

/-- Graph distance from a site `y` to a region `A` (0 if `A` is empty). -/
def siteRegionDist {D : ℕ} {a b : Fin D → ℤ}
    (A : Finset (integerBox a b)) (y : integerBox a b) : ℕ :=
  if h : A.Nonempty then
    A.inf' h fun x ↦ l1Dist x.val y.val
  else 0

/-! ### Metric and distance lemmas -/

/-- Membership in `integerBox a b` is equivalent to coordinatewise bounds `a k ≤ x k ≤ b k`. -/
theorem mem_integerBox {D : ℕ} {a b x : Fin D → ℤ} :
    x ∈ integerBox a b ↔ ∀ k : Fin D, a k ≤ x k ∧ x k ≤ b k := by
  simp [integerBox]

/-- The `ℓ¹` distance from a lattice point to itself is zero. -/
@[simp] theorem l1Dist_self {D : ℕ} (x : Fin D → ℤ) : l1Dist x x = 0 := by
  simp [l1Dist]

/-- The `ℓ¹` distance is symmetric. -/
theorem l1Dist_comm {D : ℕ} (x y : Fin D → ℤ) : l1Dist x y = l1Dist y x := by
  simp only [l1Dist]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  omega

/-- The `ℓ¹` distance vanishes if and only if the two points coincide. -/
@[simp] theorem l1Dist_eq_zero {D : ℕ} {x y : Fin D → ℤ} :
    l1Dist x y = 0 ↔ x = y := by
  simp only [l1Dist, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_const,
    Int.natAbs_eq_zero, sub_eq_zero]
  exact ⟨funext, fun h k ↦ congrFun h k⟩

/-- The `ℓ¹` distance satisfies the triangle inequality. -/
theorem l1Dist_triangle {D : ℕ} (x y z : Fin D → ℤ) :
    l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  simp only [l1Dist, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h : x k - z k = (x k - y k) + (y k - z k) := by omega
  rw [h]
  exact Int.natAbs_add_le (x k - y k) (y k - z k)

/-- Distinct lattice points have positive `ℓ¹` distance. -/
theorem l1Dist_pos_of_ne {D : ℕ} {x y : Fin D → ℤ} (h : x ≠ y) : 0 < l1Dist x y :=
  Nat.pos_of_ne_zero (mt l1Dist_eq_zero.mp h)

/-- Membership characterization for the inner boundary `∂A`. -/
theorem mem_boxBoundary {D : ℕ} {a b : Fin D → ℤ}
    {A : Finset (integerBox a b)} {x : integerBox a b} :
    x ∈ boxBoundary A ↔ x ∈ A ∧ ∃ y : integerBox a b, y ∉ A ∧ l1Dist x.val y.val = 1 :=
  Finset.mem_filter

/-- The inner boundary `∂A` is a subset of `A`. -/
theorem boxBoundary_subset {D : ℕ} {a b : Fin D → ℤ} (A : Finset (integerBox a b)) :
    boxBoundary A ⊆ A :=
  Finset.filter_subset _ _

/-- The distance between `A` and `C` is at most the distance between any `x ∈ A` and `y ∈ C`. -/
theorem regionDist_le {D : ℕ} {a b : Fin D → ℤ}
    {A C : Finset (integerBox a b)} {x y : integerBox a b}
    (hx : x ∈ A) (hy : y ∈ C) :
    regionDist A C ≤ l1Dist x.val y.val := by
  have hxy : (x, y) ∈ A ×ˢ C := Finset.mem_product.mpr ⟨hx, hy⟩
  have h : (A ×ˢ C).Nonempty := ⟨(x, y), hxy⟩
  simp only [regionDist, h, ↓reduceDIte]
  exact Finset.inf'_le (f := fun p : integerBox a b × integerBox a b ↦ l1Dist p.1.val p.2.val) hxy

/-- The distance from `y` to `A` is at most the distance from `y` to any `x ∈ A`. -/
theorem siteRegionDist_le {D : ℕ} {a b : Fin D → ℤ}
    {A : Finset (integerBox a b)} {x : integerBox a b}
    (hx : x ∈ A) (y : integerBox a b) :
    siteRegionDist A y ≤ l1Dist x.val y.val := by
  have h : A.Nonempty := ⟨x, hx⟩
  simp only [siteRegionDist, h, ↓reduceDIte]
  exact Finset.inf'_le (f := fun u : integerBox a b ↦ l1Dist u.val y.val) hx

/-- For any `y ∈ C`, `regionDist A C ≤ siteRegionDist A y`. -/
theorem regionDist_le_siteRegionDist {D : ℕ} {a b : Fin D → ℤ}
    {A C : Finset (integerBox a b)} {y : integerBox a b}
    (hy : y ∈ C) :
    regionDist A C ≤ siteRegionDist A y := by
  by_cases hA : A.Nonempty
  · simp only [siteRegionDist, hA, ↓reduceDIte]
    exact Finset.le_inf' hA _ fun x hx ↦ regionDist_le hx hy
  · have hAC : ¬ (A ×ˢ C).Nonempty := by
      rintro ⟨⟨x, _⟩, hxy⟩
      exact hA ⟨x, (Finset.mem_product.mp hxy).1⟩
    simp [regionDist, siteRegionDist, hA, hAC]

/-- The site-to-region distance satisfies the triangle inequality when `A` is nonempty. -/
theorem siteRegionDist_triangle {D : ℕ} {a b : Fin D → ℤ}
    {A : Finset (integerBox a b)} (hA : A.Nonempty) (x y : integerBox a b) :
    siteRegionDist A y ≤ siteRegionDist A x + l1Dist x.val y.val := by
  obtain ⟨u, huA, huEq⟩ :=
    Finset.exists_mem_eq_inf' hA fun u : integerBox a b ↦ l1Dist u.val x.val
  calc siteRegionDist A y
      ≤ l1Dist u.val y.val := siteRegionDist_le huA y
    _ ≤ l1Dist u.val x.val + l1Dist x.val y.val := l1Dist_triangle u.val x.val y.val
    _ = siteRegionDist A x + l1Dist x.val y.val := by
        simp only [siteRegionDist, hA, ↓reduceDIte, ← huEq]

/-- Positive region distance forces both regions to be nonempty. -/
theorem nonempty_of_regionDist_pos {D : ℕ} {a b : Fin D → ℤ}
    {A C : Finset (integerBox a b)} (h : 0 < regionDist A C) :
    A.Nonempty ∧ C.Nonempty := by
  by_cases hAC : (A ×ˢ C).Nonempty
  · obtain ⟨⟨x, y⟩, hxy⟩ := hAC
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · simp [regionDist, hAC] at h

/-- Exchange the two ends of a separation estimate. -/
theorem regionDist_comm {D : ℕ} {a b : Fin D → ℤ}
    (A C : Finset (integerBox a b)) : regionDist A C = regionDist C A := by
  suffices ∀ U V : Finset (integerBox a b), regionDist U V ≤ regionDist V U from
    le_antisymm (this A C) (this C A)
  intro U V
  rcases Nat.eq_zero_or_pos (regionDist U V) with he | hp
  · exact he.le.trans (Nat.zero_le _)
  obtain ⟨hU, hV⟩ := nonempty_of_regionDist_pos hp
  conv_rhs => rw [regionDist, dite_eq_left (hV.product hU)]
  refine Finset.le_inf' (hV.product hU) _ fun p hp ↦ ?_
  rw [l1Dist_comm]
  exact regionDist_le (Finset.mem_product.mp hp).2 (Finset.mem_product.mp hp).1


/-- A set of diameter strictly smaller than `regionDist A C` is disjoint from `A` or from `C`. -/
theorem disjoint_of_diam_lt_regionDist {D : ℕ} {a b : Fin D → ℤ}
    {A C Z : Finset (integerBox a b)} {r_H : ℕ}
    (hdiam : ∀ x ∈ Z, ∀ y ∈ Z, l1Dist x.val y.val ≤ r_H)
    (hdist : r_H < regionDist A C) :
    Disjoint Z A ∨ Disjoint Z C := by
  by_cases hZA : Disjoint Z A
  · exact Or.inl hZA
  · refine Or.inr ?_
    rw [Finset.disjoint_left]
    intro y hyZ hyC
    rw [Finset.not_disjoint_iff] at hZA
    obtain ⟨x, hxZ, hxA⟩ := hZA
    have h1 : regionDist A C ≤ l1Dist x.val y.val := regionDist_le hxA hyC
    have h2 : l1Dist x.val y.val ≤ r_H := hdiam x hxZ y hyZ
    omega

/-- In a tripartition `A ∪ B ∪ C` of the box, a set of diameter strictly smaller than
`regionDist A C` is contained in `A ∪ B` or in `B ∪ C`. -/
theorem subset_union_of_diam_lt_regionDist {D : ℕ} {a b : Fin D → ℤ}
    {A B C Z : Finset (integerBox a b)} {r_H : ℕ}
    (hcover : A ∪ B ∪ C = Finset.univ)
    (hdiam : ∀ x ∈ Z, ∀ y ∈ Z, l1Dist x.val y.val ≤ r_H)
    (hdist : r_H < regionDist A C) :
    Z ⊆ A ∪ B ∨ Z ⊆ B ∪ C := by
  have hmem : ∀ z : integerBox a b, z ∈ A ∨ z ∈ B ∨ z ∈ C := fun z ↦ by
    have hz : z ∈ A ∪ B ∪ C := by rw [hcover]; exact Finset.mem_univ z
    simp only [Finset.mem_union] at hz; tauto
  rcases disjoint_of_diam_lt_regionDist hdiam hdist with hZA | hZC
  · exact Or.inr fun z hz ↦ by
      have := Finset.disjoint_left.mp hZA hz; have := hmem z
      simp only [Finset.mem_union]; tauto
  · exact Or.inl fun z hz ↦ by
      have := Finset.disjoint_left.mp hZC hz; have := hmem z
      simp only [Finset.mem_union]; tauto

/-! ### Box geodesic boundary theorem -/

/-- Any two sites `x ∈ A` and `y ∉ A` in a finite box admit a boundary site `w ∈ ∂A` lying on an
`ℓ¹` geodesic between `x` and `y`. -/
theorem exists_mem_boxBoundary_geodesic {D : ℕ} {a b : Fin D → ℤ}
    {A : Finset (integerBox a b)} {x y : integerBox a b}
    (hx : x ∈ A) (hy : y ∉ A) :
    ∃ w ∈ boxBoundary A, l1Dist x.val w.val + l1Dist w.val y.val = l1Dist x.val y.val := by
  suffices ∀ d : ℕ, ∀ x : integerBox a b, x ∈ A → l1Dist x.val y.val = d →
      ∃ w ∈ boxBoundary A, l1Dist x.val w.val + l1Dist w.val y.val = l1Dist x.val y.val from
    this (l1Dist x.val y.val) x hx rfl
  intro d
  induction d with
  | zero =>
    intro x hxA h0
    have hxy : x = y := Subtype.ext (l1Dist_eq_zero.mp h0)
    exact absurd (hxy ▸ hxA) hy
  | succ d ih =>
    intro x hxA hd
    have hne : x.val ≠ y.val := fun h ↦ by simp [h] at hd
    have hex : ∃ k : Fin D, x.val k ≠ y.val k := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨k, hk⟩ := hex
    let s : ℤ := if x.val k < y.val k then 1 else -1
    let z : Fin D → ℤ := Function.update x.val k (x.val k + s)
    have hz_mem : z ∈ integerBox a b := by
      rw [mem_integerBox]
      intro j
      by_cases hjk : j = k
      · subst hjk
        have := mem_integerBox.mp x.property j
        have := mem_integerBox.mp y.property j
        simp only [z, Function.update_self, s]
        split_ifs <;> omega
      · simp only [z, Function.update_of_ne hjk]
        exact mem_integerBox.mp x.property j
    let x' : integerBox a b := ⟨z, hz_mem⟩
    have hstep : l1Dist x.val x'.val = 1 := by
      simp only [l1Dist]
      rw [Finset.sum_eq_single k]
      · simp only [x', z, Function.update_self, s]; split_ifs <;> omega
      · intro j _ hjk; simp [x', z, Function.update_of_ne hjk]
      · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
    have hrem : l1Dist x'.val y.val = d := by
      have hdiff : l1Dist x.val y.val = l1Dist x'.val y.val + 1 := by
        simp only [l1Dist]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hsum_eq :
            ∑ j ∈ Finset.univ.erase k, (x.val j - y.val j).natAbs =
              ∑ j ∈ Finset.univ.erase k, (x'.val j - y.val j).natAbs :=
          Finset.sum_congr rfl fun j hj ↦ by
            simp [x', z, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hk_eq : (x.val k - y.val k).natAbs = (x'.val k - y.val k).natAbs + 1 := by
          simp only [x', z, Function.update_self, s]; split_ifs <;> omega
        omega
      omega
    by_cases hx'A : x' ∈ A
    · obtain ⟨w, hwB, hwGeo⟩ := ih x' hx'A hrem
      have := l1Dist_triangle x.val w.val y.val
      have := l1Dist_triangle x.val x'.val w.val
      exact ⟨w, hwB, by omega⟩
    · exact ⟨x, mem_boxBoundary.mpr ⟨hxA, x', hx'A, hstep⟩, by simp⟩

/-- The distance from any site `y ∉ A` to a nonempty region `A` is attained on `∂A`. -/
theorem exists_mem_boxBoundary_l1Dist_eq_siteRegionDist {D : ℕ} {a b : Fin D → ℤ}
    {A : Finset (integerBox a b)} {y : integerBox a b}
    (hA : A.Nonempty) (hy : y ∉ A) :
    ∃ w ∈ boxBoundary A, l1Dist w.val y.val = siteRegionDist A y := by
  obtain ⟨x, hxA, hxEq⟩ :=
    Finset.exists_mem_eq_inf' hA fun u : integerBox a b ↦ l1Dist u.val y.val
  obtain ⟨w, hwB, hwGeo⟩ := exists_mem_boxBoundary_geodesic hxA hy
  refine ⟨w, hwB, ?_⟩
  have h1 : siteRegionDist A y ≤ l1Dist w.val y.val :=
    siteRegionDist_le (boxBoundary_subset A hwB) y
  have h2 : l1Dist x.val y.val = siteRegionDist A y := by
    simp only [siteRegionDist, hA, ↓reduceDIte, ← hxEq]
  omega

/-- If `x ∈ A` and `y ∉ A` have `l1Dist x.val y.val ≤ r_H`, then some `w ∈ ∂A` lies within `r_H`
of `x`. -/
theorem exists_mem_boxBoundary_l1Dist_le {D : ℕ} {a b : Fin D → ℤ}
    {A : Finset (integerBox a b)} {x y : integerBox a b} {r_H : ℕ}
    (hxA : x ∈ A) (hyA : y ∉ A) (hdist : l1Dist x.val y.val ≤ r_H) :
    ∃ w ∈ boxBoundary A, l1Dist x.val w.val ≤ r_H := by
  obtain ⟨w, hwB, hwGeo⟩ := exists_mem_boxBoundary_geodesic hxA hyA
  exact ⟨w, hwB, by omega⟩

/-- If a region `Z` of diameter at most `r_H` contains `x ∈ A` and `y ∉ A`, then `x` lies within
`ℓ¹` distance `r_H` of some site `w ∈ ∂A`. -/
theorem exists_mem_boxBoundary_l1Dist_le_of_crossing {D : ℕ} {a b : Fin D → ℤ}
    {A Z : Finset (integerBox a b)} {x y : integerBox a b} {r_H : ℕ}
    (hdiam : ∀ u ∈ Z, ∀ v ∈ Z, l1Dist u.val v.val ≤ r_H)
    (hxZ : x ∈ Z) (hxA : x ∈ A) (hyZ : y ∈ Z) (hyA : y ∉ A) :
    ∃ w ∈ boxBoundary A, l1Dist x.val w.val ≤ r_H :=
  exists_mem_boxBoundary_l1Dist_le hxA hyA (hdiam x hxZ y hyZ)

/-! ### Ball counting in `ℤ^D` -/

/-- The ball in a box embeds into the full integer ball. -/
theorem card_l1Ball_le_delannoy {D : ℕ} {a b : Fin D → ℤ} (x : integerBox a b) (r : ℕ) :
    (Finset.univ.filter fun y : integerBox a b ↦ l1Dist x.val y.val ≤ r).card ≤
      Nat.delannoy D r := by
  rw [← IntegerLattice.card_ball]
  exact Finset.card_le_card_of_injOn (fun y ↦ x.val - y.val)
    (fun _ hy ↦ IntegerLattice.mem_ball.mpr (Finset.mem_filter.mp hy).2)
    (fun _ _ _ _ h ↦ Subtype.ext (sub_right_injective h))

/-- Every `ℓ¹` ball of radius `r` in a finite box has at most `(2 r + 1)^D` sites. -/
theorem card_l1Ball_le {D : ℕ} {a b : Fin D → ℤ}
    (x : integerBox a b) (r : ℕ) :
    (Finset.univ.filter fun y : integerBox a b ↦ l1Dist x.val y.val ≤ r).card ≤
      (2 * r + 1) ^ D :=
  (card_l1Ball_le_delannoy x r).trans (IntegerLattice.delannoy_le_pow D r)

/-- A dimension-sensitive diameter bound for an arbitrary interaction
support in an open lattice box. -/
theorem card_subset_le_diameterBound_of_diam_le {D : ℕ} {a b : Fin D → ℤ}
    {Z : Finset (integerBox a b)} {r_H : ℕ}
    (hdiam : ∀ x ∈ Z, ∀ y ∈ Z, l1Dist x.val y.val ≤ r_H) :
    Z.card ≤ IntegerLattice.diameterBound D r_H := by
  rw [← Finset.card_image_of_injective Z Subtype.val_injective]
  refine IntegerLattice.card_le_diameterBound _ fun x hx y hy ↦ ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  exact hdiam u hu v hv


/-- A set of diameter at most `r_H` is no larger than a lattice ball. -/
theorem card_subset_le_delannoy_of_diam_le {D : ℕ} {a b : Fin D → ℤ}
    {Z : Finset (integerBox a b)} {r_H : ℕ}
    (hdiam : ∀ x ∈ Z, ∀ y ∈ Z, l1Dist x.val y.val ≤ r_H) :
    Z.card ≤ Nat.delannoy D r_H :=
  (card_subset_le_diameterBound_of_diam_le hdiam).trans
    (IntegerLattice.diameterBound_le_delannoy D r_H)


/-- Any subset `Z` of `ℓ¹` diameter at most `r_H` has cardinality at most `(2 r_H + 1)^D`. -/
theorem card_subset_le_of_diam_le {D : ℕ} {a b : Fin D → ℤ}
    {Z : Finset (integerBox a b)} {r_H : ℕ}
    (hdiam : ∀ x ∈ Z, ∀ y ∈ Z, l1Dist x.val y.val ≤ r_H) :
    Z.card ≤ (2 * r_H + 1) ^ D :=
  (card_subset_le_delannoy_of_diam_le hdiam).trans (IntegerLattice.delannoy_le_pow D r_H)

/-! ### Crossing-term weight sum bound -/

/-- The inner endpoint of a crossing lies within range `r_H - 1` of the
boundary. This gives constant one for nearest-neighbour interactions. -/
theorem sum_weight_crossing_le_delannoy {D : ℕ} {a b : Fin D → ℤ} {ι : Type*} [Fintype ι]
    (A : Finset (integerBox a b)) (S : ι → Finset (integerBox a b))
    (w : ι → ℝ) (J : ℝ) (r_H : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hJ : 0 ≤ J)
    (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H)
    (hlocal : ∀ x : integerBox a b, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), w i ≤ J) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)), w i ≤
      (Nat.delannoy D (r_H - 1) : ℝ) * J * (boxBoundary A).card := by
  let ball (u : integerBox a b) :=
    Finset.univ.filter fun x : integerBox a b ↦ l1Dist u.val x.val ≤ r_H - 1
  have hc := Finset.card_biUnion_le_card_mul (boxBoundary A) ball _
    (fun u _ ↦ card_l1Ball_le_delannoy u (r_H - 1))
  refine le_trans ?_ ((Finset.sum_filter_not_disjoint_le S hw hlocal _).trans
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hJ).trans_eq (by push_cast; ring)))
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ hw i
  obtain ⟨⟨x, hx, hxA⟩, ⟨y, hy, hyA⟩⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨u, hu, he⟩ := exists_mem_boxBoundary_geodesic hxA hyA
  have hn : u.val ≠ y.val := fun h ↦ hyA (Subtype.ext h ▸ boxBoundary_subset A hu)
  have := l1Dist_pos_of_ne hn
  have := hdiam i x hx y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr
    ⟨x, hx, Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [l1Dist_comm]; omega⟩⟩⟩⟩

/-- The total weight of bounded-diameter terms crossing `∂A` is bounded by
`(2 r_H + 1)^D · J · |∂A|`. -/
theorem sum_weight_crossing_le {D : ℕ} {a b : Fin D → ℤ} {ι : Type*} [Fintype ι]
    (A : Finset (integerBox a b)) (S : ι → Finset (integerBox a b))
    (w : ι → ℝ) (J : ℝ) (r_H : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hJ : 0 ≤ J)
    (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H)
    (hlocal : ∀ x : integerBox a b, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), w i ≤ J) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)), w i ≤
      ((2 * r_H + 1) ^ D : ℝ) * J * (boxBoundary A).card := by
  refine (sum_weight_crossing_le_delannoy A S w J r_H hw hJ hdiam hlocal).trans ?_
  have h := (Nat.delannoy_mono D (Nat.sub_le r_H 1)).trans
    (IntegerLattice.delannoy_le_pow D r_H)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast h) hJ) (by positivity)

/-! ### Exponential decay sum bounds -/

private lemma one_sub_mul_sum_Icc_pow_natAbs (q : ℝ) (M : ℕ) :
    (1 - q) * (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), q ^ m.natAbs) =
      1 + q - 2 * q ^ (M + 1) := by
  induction M with
  | zero => simp; ring
  | succ M ih =>
    have hset :
        Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
          insert (-((M + 1 : ℕ) : ℤ))
            (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : (-((M + 1 : ℕ) : ℤ)) ∉
        insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : ((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
      show (-((M + 1 : ℕ) : ℤ)).natAbs = M + 1 by omega,
      show ((M + 1 : ℕ) : ℤ).natAbs = M + 1 by omega]
    linear_combination ih

private lemma sum_Icc_exp_neg_natAbs_le {α : ℝ} (hα : 0 < α) (M : ℕ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-(α * (m.natAbs : ℝ))) ≤
      (1 + Real.exp (-α)) / (1 - Real.exp (-α)) := by
  set q : ℝ := Real.exp (-α)
  have hq_pos : 0 < q := Real.exp_pos (-α)
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrew :
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-(α * (m.natAbs : ℝ))) =
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), q ^ m.natAbs :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [show -(α * (m.natAbs : ℝ)) = (m.natAbs : ℝ) * (-α) by ring, Real.exp_natCast_mul]
  rw [hrew, le_div_iff₀ (by linarith : 0 < 1 - q), mul_comm, one_sub_mul_sum_Icc_pow_natAbs q M]
  linarith [pow_nonneg hq_pos.le (M + 1)]

/-- Geometric-series bound for the exponential decay sum over a finite box in `ℤ^D`. -/
theorem sum_exp_neg_l1Dist_le {D : ℕ} {a b : Fin D → ℤ}
    {α : ℝ} (hα : 0 < α) (x : integerBox a b) :
    ∑ y : integerBox a b, Real.exp (-(α * (l1Dist x.val y.val : ℝ))) ≤
      ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) ^ D := by
  let M : ℕ :=
    Finset.univ.sup fun k : Fin D ↦ max (a k - x.val k).natAbs (b k - x.val k).natAbs
  let box : Finset (Fin D → ℤ) :=
    Fintype.piFinset fun _ : Fin D ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let shift : integerBox a b → (Fin D → ℤ) := fun y k ↦ y.val k - x.val k
  have hshift_inj : Function.Injective shift := fun y₁ y₂ h ↦ Subtype.ext <| funext fun k ↦ by
    have hk := congrFun h k; simp only [shift] at hk; omega
  have hsub : Finset.univ.image shift ⊆ box := by
    intro z hz
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Fintype.mem_piFinset]
    intro k
    have hy_ab := mem_integerBox.mp y.property k
    have hleM : max (a k - x.val k).natAbs (b k - x.val k).natAbs ≤ M :=
      Finset.le_sup (f := fun k : Fin D ↦ max (a k - x.val k).natAbs (b k - x.val k).natAbs)
        (Finset.mem_univ k)
    have := le_trans (le_max_left _ _) hleM
    have := le_trans (le_max_right _ _) hleM
    rw [Finset.mem_Icc]; simp only [shift]; omega
  have hterm_eq : ∀ y : integerBox a b,
      Real.exp (-(α * (l1Dist x.val y.val : ℝ))) =
        ∏ k : Fin D, Real.exp (-(α * ((shift y k).natAbs : ℝ))) := fun y ↦ by
    rw [← Real.exp_sum]
    congr 1
    simp only [l1Dist, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (x.val k - y.val k).natAbs = (shift y k).natAbs by simp only [shift]; omega]
  have hfactor :
      ∑ z ∈ box, ∏ k : Fin D, Real.exp (-(α * ((z k).natAbs : ℝ))) =
        ∏ _k : Fin D,
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-(α * (m.natAbs : ℝ))) :=
    (Finset.prod_univ_sum (t := fun _ : Fin D ↦ Finset.Icc (-(M : ℤ)) (M : ℤ))
      (f := fun _ m ↦ Real.exp (-(α * (m.natAbs : ℝ))))).symm
  calc ∑ y : integerBox a b, Real.exp (-(α * (l1Dist x.val y.val : ℝ)))
      = ∑ z ∈ Finset.univ.image shift, ∏ k : Fin D, Real.exp (-(α * ((z k).natAbs : ℝ))) := by
        rw [Finset.sum_image (fun y₁ _ y₂ _ h ↦ hshift_inj h)]
        exact Finset.sum_congr rfl fun y _ ↦ hterm_eq y
    _ ≤ ∑ z ∈ box, ∏ k : Fin D, Real.exp (-(α * ((z k).natAbs : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦
          Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
    _ = (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-(α * (m.natAbs : ℝ)))) ^ D := by
        rw [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) ^ D :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
          (sum_Icc_exp_neg_natAbs_le hα M) D

/-- General exponential decay sum bound over a region `C` disjoint from a nonempty region `A`
for any decay split `η + α` with `0 ≤ η` and `0 < α`. -/
theorem sum_exp_neg_siteRegionDist_add_le {D : ℕ} {a b : Fin D → ℤ}
    {α η : ℝ} (hα : 0 < α) (hη : 0 ≤ η)
    {A C : Finset (integerBox a b)} (hA : A.Nonempty) (hAC : Disjoint A C) :
    ∑ y ∈ C, Real.exp (-((η + α) * (siteRegionDist A y : ℝ))) ≤
      ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) ^ D *
        (boxBoundary A).card * Real.exp (-(η * (regionDist A C : ℝ))) := by
  have hpoint : ∀ y ∈ C,
      Real.exp (-((η + α) * (siteRegionDist A y : ℝ))) ≤
        Real.exp (-(η * (regionDist A C : ℝ))) *
          ∑ u ∈ boxBoundary A, Real.exp (-(α * (l1Dist u.val y.val : ℝ))) := by
    intro y hyC
    obtain ⟨w, hwB, hwEq⟩ :=
      exists_mem_boxBoundary_l1Dist_eq_siteRegionDist hA (Finset.disjoint_right.mp hAC hyC)
    have hsplit :
        Real.exp (-((η + α) * (siteRegionDist A y : ℝ))) =
          Real.exp (-(η * (siteRegionDist A y : ℝ))) *
            Real.exp (-(α * (siteRegionDist A y : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdist_le : (regionDist A C : ℝ) ≤ (siteRegionDist A y : ℝ) := by
      exact_mod_cast regionDist_le_siteRegionDist hyC
    have hη_le :
        Real.exp (-(η * (siteRegionDist A y : ℝ))) ≤ Real.exp (-(η * (regionDist A C : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hdist_le hη])
    have hα_le :
        Real.exp (-(α * (siteRegionDist A y : ℝ))) ≤
          ∑ u ∈ boxBoundary A, Real.exp (-(α * (l1Dist u.val y.val : ℝ))) := by
      rw [← hwEq]
      exact Finset.single_le_sum
        (f := fun u : integerBox a b ↦ Real.exp (-(α * (l1Dist u.val y.val : ℝ))))
        (fun _ _ ↦ (Real.exp_pos _).le) hwB
    rw [hsplit]
    exact mul_le_mul hη_le hα_le (Real.exp_pos _).le (Real.exp_pos _).le
  calc ∑ y ∈ C, Real.exp (-((η + α) * (siteRegionDist A y : ℝ)))
      ≤ ∑ y ∈ C, (Real.exp (-(η * (regionDist A C : ℝ))) *
          ∑ u ∈ boxBoundary A, Real.exp (-(α * (l1Dist u.val y.val : ℝ)))) :=
        Finset.sum_le_sum hpoint
    _ = Real.exp (-(η * (regionDist A C : ℝ))) *
          ∑ u ∈ boxBoundary A, ∑ y ∈ C, Real.exp (-(α * (l1Dist u.val y.val : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ Real.exp (-(η * (regionDist A C : ℝ))) *
          ∑ u ∈ boxBoundary A,
            ∑ y : integerBox a b, Real.exp (-(α * (l1Dist u.val y.val : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun _ _ ↦
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ ≤ Real.exp (-(η * (regionDist A C : ℝ))) *
          ∑ _u ∈ boxBoundary A, ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) ^ D :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u _ ↦ sum_exp_neg_l1Dist_le hα u) (Real.exp_pos _).le
    _ = ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) ^ D *
          (boxBoundary A).card * Real.exp (-(η * (regionDist A C : ℝ))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- Exponential decay sum bound over `C` (Kim, Section 4, Eqs. 359–361): for `1 ≤ r_H`, `0 ≤ η`,
and `μ = η + 1 / r_H`, the sum `∑ y ∈ C, exp(-μ · dist(A, y))` is bounded by
`((1 + e^{-1/r_H}) / (1 - e^{-1/r_H}))^D · |∂A| · exp(-η · dist(A, C))`. -/
theorem sum_exp_neg_siteRegionDist_le {D : ℕ} {a b : Fin D → ℤ}
    {r_H : ℕ} (hr : 1 ≤ r_H) {η μ : ℝ} (hη : 0 ≤ η) (hμ : μ = η + 1 / (r_H : ℝ))
    {A C : Finset (integerBox a b)} (hA : A.Nonempty) (hAC : Disjoint A C) :
    ∑ y ∈ C, Real.exp (-(μ * (siteRegionDist A y : ℝ))) ≤
      ((1 + Real.exp (-(1 / (r_H : ℝ)))) / (1 - Real.exp (-(1 / (r_H : ℝ))))) ^ D *
        (boxBoundary A).card * Real.exp (-(η * (regionDist A C : ℝ))) := by
  have hα : (0 : ℝ) < 1 / (r_H : ℝ) := by
    positivity
  rw [hμ]
  exact sum_exp_neg_siteRegionDist_add_le hα hη hA hAC

end ManyBody
