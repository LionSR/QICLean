/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Finset.Range

/-!
# Alternating matchings on permutation orbits

A finite invariant set splits into orbits. On each orbit, removing
any one directed edge suffices to split the other edges into two
matchings. For an even orbit no removal is needed.
-/

@[expose] public section

open Function Finset

namespace Equiv.Perm

variable {V : Type*} [DecidableEq V] {σ : Perm V} {s t J : Finset V} {x : V} {p : ℕ}

/-- A nonempty invariant set in which each point traverses the whole set. -/
structure IsOrbitBlock (σ : Perm V) (s : Finset V) : Prop where
  nonempty : s.Nonempty
  closed : ∀ x ∈ s, σ x ∈ s
  period : ∀ x ∈ s, minimalPeriod σ x = s.card

omit [DecidableEq V] in
theorem iterate_mem_of_closed (hs : ∀ x ∈ s, σ x ∈ s) (hx : x ∈ s) (n : ℕ) :
    σ^[n] x ∈ s := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate_succ_apply']; exact hs _ ih

/-- Split off a whole orbit starting at the given point. -/
theorem exists_orbitBlock [Finite V] (hs : ∀ x ∈ s, σ x ∈ s) (hx : x ∈ s) :
    ∃ t ⊆ s, x ∈ t ∧ IsOrbitBlock σ t ∧ ∀ y ∈ s \ t, σ y ∈ s \ t := by
  let n := minimalPeriod σ x
  have hp := σ.injective.mem_periodicPts x
  have hn : 0 < n := minimalPeriod_pos_of_mem_periodicPts hp
  let t := (range n).image (fun j ↦ σ^[j] x)
  have hx' : x ∈ t := mem_image.mpr ⟨0, mem_range.mpr hn, rfl⟩
  have ht : t ⊆ s := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact iterate_mem_of_closed hs hx j
  have hc : t.card = n := by
    unfold t
    rw [card_image_of_injOn, card_range]
    exact fun _ hj _ hk he ↦ (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (mem_range.mp hj) (mem_range.mp hk)).mp he
  have hσ : ∀ y ∈ t, σ y ∈ t := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    rw [← iterate_succ_apply' σ]
    rcases (Nat.succ_le_of_lt (mem_range.mp hj)).eq_or_lt with h | h
    · rw [h, show n = minimalPeriod σ x from rfl, iterate_minimalPeriod]
      exact hx'
    exact mem_image.mpr ⟨j + 1, mem_range.mpr h, rfl⟩
  refine ⟨t, ht, hx', ⟨⟨x, hx'⟩, hσ, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    rw [minimalPeriod_apply_iterate hp, hc]
  have hi : t.image σ = t :=
    eq_of_subset_of_card_le (image_subset_iff.mpr hσ)
      (card_image_of_injective _ σ.injective).ge
  intro y hy
  obtain ⟨hy, hy'⟩ := mem_sdiff.mp hy
  exact mem_sdiff.mpr ⟨hs _ hy, fun h ↦ hy' (by
    rw [← hi] at h
    obtain ⟨z, hz, he⟩ := mem_image.mp h
    exact σ.injective he ▸ hz)⟩

namespace IsOrbitBlock

/-- Starts of alternate edges going forward from `x`. -/
def starts (σ : Perm V) (x : V) (p : ℕ) : Finset V :=
  (range p).image fun j ↦ σ^[2 * j] x

theorem starts_subset (h : IsOrbitBlock σ s) (hx : x ∈ s) (p : ℕ) :
    starts σ x p ⊆ s := by
  intro y hy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  exact iterate_mem_of_closed h.closed hx _

theorem starts_card (h : IsOrbitBlock σ s) (hx : x ∈ s) (hp : 2 * p ≤ s.card) :
    (starts σ x p).card = p := by
  rw [starts, card_image_of_injOn, card_range]
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hm := h.period x hx
  have := (iterate_eq_iterate_iff_of_lt_minimalPeriod
    (f := σ) (x := x) (m := 2 * i) (n := 2 * j) (by omega) (by omega)).mp he
  omega

theorem starts_disjoint (h : IsOrbitBlock σ s) (hx : x ∈ s) (hp : 2 * p ≤ s.card) :
    Disjoint (starts σ x p) (starts σ (σ x) p) := by
  refine disjoint_left.mpr fun y hy hy' ↦ ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
  obtain ⟨j, hj, he⟩ := mem_image.mp hy'
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hm := h.period x hx
  rw [← iterate_succ_apply] at he
  have := (iterate_eq_iterate_iff_of_lt_minimalPeriod
    (f := σ) (x := x) (m := 2 * j + 1) (n := 2 * i) (by omega) (by omega)).mp he
  omega

theorem starts_free (h : IsOrbitBlock σ s) (hx : x ∈ s) (hp : 2 * p ≤ s.card) :
    ∀ y ∈ starts σ x p, σ y ∉ starts σ x p := by
  intro y hy hσ
  refine disjoint_left.mp (h.starts_disjoint hx hp) hσ ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨i, hi, by rw [← iterate_succ_apply, iterate_succ_apply']⟩

private theorem alternating (h : IsOrbitBlock σ s) (hx : x ∈ s) (hp : 2 * p ≤ s.card)
    {D : Finset V} (h₁ : starts σ x p ⊆ D) (h₂ : starts σ (σ x) p ⊆ D) (hc : D.card = 2 * p) :
    ∃ J K : Finset V, J ⊆ s ∧ K ⊆ s ∧ (∀ y ∈ J, σ y ∉ J) ∧ (∀ y ∈ K, σ y ∉ K) ∧
      Disjoint J K ∧ J ∪ K = D := by
  have hy := h.closed _ hx
  have hd := h.starts_disjoint hx hp
  refine ⟨_, _, h.starts_subset hx p, h.starts_subset hy p, h.starts_free hx hp,
    h.starts_free hy hp, hd, eq_of_subset_of_card_le (union_subset h₁ h₂) ?_⟩
  rw [card_union_of_disjoint hd, h.starts_card hx hp, h.starts_card hy hp, hc, two_mul]

/-- Two matchings partition all edge starts of an even orbit. -/
theorem split_even (h : IsOrbitBlock σ s) (hp : s.card = 2 * p) :
    ∃ J K : Finset V, J ⊆ s ∧ K ⊆ s ∧ (∀ y ∈ J, σ y ∉ J) ∧ (∀ y ∈ K, σ y ∉ K) ∧
      Disjoint J K ∧ J ∪ K = s := by
  obtain ⟨x, hx⟩ := h.nonempty
  exact h.alternating hx hp.ge (h.starts_subset hx p) (h.starts_subset (h.closed _ hx) p) hp

/-- After any one edge is dropped, the remaining starts in an odd orbit
split into two matchings. This includes the fixed point case. -/
theorem split_odd (h : IsOrbitBlock σ s) (hp : s.card = 2 * p + 1) (hx : x ∈ s) :
    ∃ J K : Finset V, J ⊆ s ∧ K ⊆ s ∧ (∀ y ∈ J, σ y ∉ J) ∧ (∀ y ∈ K, σ y ∉ K) ∧
      Disjoint J K ∧ J ∪ K = s.erase x := by
  have hy := h.closed _ hx
  have hm := h.period x hx
  have hn (j : ℕ) (hj : 0 < j) (hj' : j < 2 * p + 1) : σ^[j] x ≠ x := by
    intro he
    have := (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := σ) (x := x) (m := j) (n := 0) (by omega) (by omega)).mp he
    omega
  refine h.alternating hy (p := p) (by omega) ?_ ?_ (by rw [card_erase_of_mem hx]; omega)
  · intro y hmem
    refine mem_erase.mpr ⟨?_, h.starts_subset hy p hmem⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hmem
    rw [← iterate_succ_apply]
    exact hn _ (Nat.succ_pos _) (by have := mem_range.mp hj; omega)
  intro y hmem
  refine mem_erase.mpr ⟨?_, h.starts_subset (h.closed _ hy) p hmem⟩
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hmem
  rw [← iterate_succ_apply, ← iterate_succ_apply]
  exact hn _ (Nat.succ_pos _) (by have := mem_range.mp hj; omega)

end IsOrbitBlock

end Equiv.Perm
