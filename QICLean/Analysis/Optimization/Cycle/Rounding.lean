/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.AlternatingOrbit
public import QICLean.Analysis.Real.OddVariation
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity.Finset

/-!
# Rounding the variation of a permutation

On each orbit, optimize over sets of directed edges with no
consecutive starts. Odd cycles obey the sharper signed variation
estimate. Independent choices on disjoint orbits can be united.
-/

@[expose] public section

open Finset Real

namespace Equiv.Perm

variable {V : Type*} {σ : Perm V} {s t J : Finset V} {x : V} {p : ℕ}
variable {k : ℕ} {c : ℝ}

namespace IsOrbitBlock

/-- The signed changes around an orbit sum to zero. -/
theorem sum_changes (h : IsOrbitBlock σ s) (f : V → ℝ) :
    ∑ x ∈ s, (f x - f (σ x)) = 0 := by
  classical
  have he : s.image σ = s := eq_of_subset_of_card_le
    (image_subset_iff.mpr h.closed) (card_image_of_injective _ σ.injective).ge
  rw [sum_sub_distrib, ← sum_image σ.injective.injOn, he, sub_self]

/-- Optimize over matchings of directed edges. -/
theorem exists_best (σ : Perm V) (s : Finset V) (w : V → ℝ) :
    ∃ J ⊆ s, (∀ x ∈ J, σ x ∉ J) ∧
      ∀ I ⊆ s, (∀ x ∈ I, σ x ∉ I) → ∑ x ∈ I, w x ≤ ∑ x ∈ J, w x := by
  classical
  let C := s.powerset.filter fun J : Finset V ↦ ∀ x : V, x ∈ J → σ x ∉ J
  obtain ⟨J, hj, opt⟩ := exists_max_image C (fun I ↦ ∑ x ∈ I, w x) ⟨∅, by simp [C]⟩
  obtain ⟨hi, he⟩ := mem_filter.mp hj
  exact ⟨J, mem_powerset.mp hi, he, fun I hs h ↦ opt I (mem_filter.mpr ⟨mem_powerset.mpr hs, h⟩)⟩

/-- Deleting any one edge of an odd orbit leaves at most twice
the maximum matching weight. -/
theorem erase_bound (h : IsOrbitBlock σ s) (hp : s.card = 2 * p + 1)
    {w : V → ℝ} {M : ℝ} (hn : ∀ I ⊆ s, (∀ x ∈ I, σ x ∉ I) → ∑ x ∈ I, w x ≤ M)
    (x : V) (hx : x ∈ s) : ∑ y ∈ s, w y ≤ 2 * M + w x := by
  classical
  obtain ⟨I, K, hi, hk, h₁, h₂, hd, hu⟩ := h.split_odd hp hx
  rw [← sum_erase_add _ _ hx, ← hu, sum_union hd, two_mul]
  exact add_le_add (add_le_add (hn _ hi h₁) (hn _ hk h₂)) le_rfl

/-- On an orbit of length `2p+1` the coefficient only needs to
bound the corresponding cycle excess. No loss is required on even
cycles, fixed points, or triangles. -/
theorem exists_rounding (h : IsOrbitBlock σ s) (f : V → ℝ) (hk : 0 < k)
    (hc : 0 ≤ c) (hb : ∀ p : ℕ, 2 ≤ p → s.card = 2 * p + 1 → cycleExcess p k ≤ c) :
    ∃ J ⊆ s, (∀ x ∈ J, σ x ∉ J) ∧
      ∑ x ∈ s, |f x - f (σ x)| ^ k ≤ 2 * (1 + c) * ∑ x ∈ J, |f x - f (σ x)| ^ k := by
  classical
  let w (x) := |f x - f (σ x)| ^ k
  obtain ⟨J, hi, he, hn⟩ := exists_best σ s w
  let M := ∑ x ∈ J, w x
  have hM : 0 ≤ M := sum_nonneg fun x _ ↦ by unfold w; positivity
  refine ⟨J, hi, he, ?_⟩
  change ∑ x ∈ s, w x ≤ 2 * (1 + c) * M
  let p := s.card / 2
  by_cases hp : s.card = 2 * p
  · obtain ⟨I, K, hi, hk, h₁, h₂', hd, hu⟩ := h.split_even hp
    rw [← hu, sum_union hd]
    have hle : ∑ x ∈ I, w x + ∑ x ∈ K, w x ≤ M + M := add_le_add (hn I hi h₁) (hn K hk h₂')
    linarith only [hle, mul_nonneg hc hM]
  have hp' : s.card = 2 * p + 1 := by unfold p at *; omega
  refine odd_variation_le hp' (h.sum_changes f) hk hM ?_ (h.erase_bound hp' hn) hc
    (fun h ↦ hb p h hp')
  · intro x hx
    by_cases hfix : σ x = x
    · simpa [hfix, zero_pow hk.ne'] using hM
    simpa [w] using hn _ (singleton_subset_iff.mpr hx) (by simpa using hfix)

end IsOrbitBlock

/-- A reusable rounding condition on each individual orbit of a
permutation. The condition can be proved by different estimates for
different orbit lengths. -/
def OrbitBound {V : Type*} (R : V → V → Prop) (k : ℕ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ {σ : Perm V} {s : Finset V}, IsOrbitBlock σ s →
    (∀ x ∈ s, σ x ≠ x → R x (σ x)) → ∀ f : V → ℝ,
    ∃ J ⊆ s, (∀ x ∈ J, σ x ∉ J) ∧
      ∑ x ∈ s, |f x - f (σ x)| ^ k ≤ 2 * (1 + c) * ∑ x ∈ J, |f x - f (σ x)| ^ k

variable {R : V → V → Prop}

theorem OrbitBound.of_cycleBound (hk : 0 < k) (hc : IsCycleBound k c) : OrbitBound R k c :=
  ⟨hc.1, fun {_ _} h _ f ↦ h.exists_rounding f hk hc.1 (fun p hp _ ↦ hc.2 p hp)⟩

/-- Combine the independently chosen matchings on all orbits. -/
theorem exists_variation_matching_of_orbits [Finite V] (σ : Perm V)
    (hs : ∀ x ∈ s, σ x ∈ s) (he : ∀ x ∈ s, σ x ≠ x → R x (σ x))
    (f : V → ℝ) (hc : OrbitBound R k c) :
    ∃ J ⊆ s, (∀ x ∈ J, σ x ∉ J) ∧
      ∑ x ∈ s, |f x - f (σ x)| ^ k ≤ 2 * (1 + c) * ∑ x ∈ J, |f x - f (σ x)| ^ k := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, by simp⟩
    obtain ⟨t, ht, hx, h, h'⟩ := exists_orbitBlock hs hx
    obtain ⟨J, hJ, hj, h₁⟩ := hc.2 h (fun x hx ↦ he x (ht hx)) f
    obtain ⟨K, hK, hh, h₂⟩ := ih (s \ t) (sdiff_ssubset ht ⟨x, hx⟩) h'
      (fun x hx ↦ he x (mem_sdiff.mp hx).1)
    have hd : Disjoint J K :=
      disjoint_left.mpr fun _ hy hy' ↦ (mem_sdiff.mp (hK hy')).2 (hJ hy)
    refine ⟨J ∪ K, union_subset (hJ.trans ht) (hK.trans sdiff_subset), ?_, ?_⟩
    · intro y hy hz
      rcases mem_union.mp hy with hy | hy <;> rcases mem_union.mp hz with hz | hz
      · exact hj y hy hz
      · exact (mem_sdiff.mp (hK hz)).2 (h.closed _ (hJ hy))
      · exact (mem_sdiff.mp (h' _ (hK hy))).2 (hJ hz)
      exact hh y hy hz
    rw [sum_union hd, mul_add, ← sum_sdiff ht, add_comm]
    exact add_le_add h₁ h₂

/-- **Rounding on a permutation.** A disjoint subset of its directed
edges captures the whole power variation up to twice the odd-cycle
factor. Fixed points make no contribution. -/
theorem exists_variation_matching [Finite V] (σ : Perm V)
    (hs : ∀ x ∈ s, σ x ∈ s) (f : V → ℝ) (hk : 0 < k) (hc : IsCycleBound k c) :
    ∃ J ⊆ s, (∀ x ∈ J, σ x ∉ J) ∧
      ∑ x ∈ s, |f x - f (σ x)| ^ k ≤ 2 * (1 + c) * ∑ x ∈ J, |f x - f (σ x)| ^ k :=
  σ.exists_variation_matching_of_orbits (R := fun _ _ ↦ True) hs (by simp) f
    (OrbitBound.of_cycleBound hk hc)

end Equiv.Perm
