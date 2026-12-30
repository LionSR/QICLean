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

private theorem sum_changes (h : IsOrbitBlock σ s) (f : V → ℝ) :
    ∑ x ∈ s, (f x - f (σ x)) = 0 := by
  classical
  have he : s.image σ = s := eq_of_subset_of_card_le
    (image_subset_iff.mpr h.closed) (card_image_of_injective _ σ.injective).ge
  rw [sum_sub_distrib, ← sum_image σ.injective.injOn, he, sub_self]

/-- On an orbit of length `2p+1` the coefficient only needs to
bound the corresponding cycle excess. No loss is required on even
cycles, fixed points, or triangles. -/
theorem exists_rounding (h : IsOrbitBlock σ s) (f : V → ℝ) (hk : 0 < k)
    (hc : 0 ≤ c) (hb : ∀ p : ℕ, 2 ≤ p → s.card = 2 * p + 1 → cycleExcess p k ≤ c) :
    ∃ J ⊆ s, (∀ x ∈ J, σ x ∉ J) ∧
      ∑ x ∈ s, |f x - f (σ x)| ^ k ≤ 2 * (1 + c) * ∑ x ∈ J, |f x - f (σ x)| ^ k := by
  classical
  let w (x) := |f x - f (σ x)| ^ k
  let C := s.powerset.filter fun J : Finset V ↦ ∀ x : V, x ∈ J → σ x ∉ J
  obtain ⟨J, hj, opt⟩ := exists_max_image C (fun I ↦ ∑ x ∈ I, w x) ⟨∅, by simp [C]⟩
  let M := ∑ x ∈ J, w x
  have hM : 0 ≤ M := sum_nonneg fun x _ ↦ by unfold w; positivity
  have hn {I : Finset V} (hs : I ⊆ s) (he : ∀ x ∈ I, σ x ∉ I) : ∑ x ∈ I, w x ≤ M :=
    opt _ (mem_filter.mpr ⟨mem_powerset.mpr hs, he⟩)
  have h₂ {I K : Finset V} (hi : I ⊆ s) (hk : K ⊆ s)
      (h₁ : ∀ x ∈ I, σ x ∉ I) (h₂ : ∀ x ∈ K, σ x ∉ K) (hd : Disjoint I K) :
      ∑ x ∈ I ∪ K, w x ≤ 2 * M := by
    rw [sum_union hd, two_mul]
    exact add_le_add (hn hi h₁) (hn hk h₂)
  obtain ⟨hi, he⟩ := mem_filter.mp hj
  refine ⟨J, mem_powerset.mp hi, he, ?_⟩
  change ∑ x ∈ s, w x ≤ 2 * (1 + c) * M
  let p := s.card / 2
  by_cases hp : s.card = 2 * p
  · obtain ⟨I, K, hi, hk, h₁, h₂', hd, hu⟩ := h.split_even hp
    rw [← hu]
    refine (h₂ hi hk h₁ h₂' hd).trans ?_
    linarith [mul_nonneg hc hM]
  have hp' : s.card = 2 * p + 1 := by unfold p at *; omega
  refine odd_variation_le hp' (h.sum_changes f) hk hM ?_ ?_ hc (fun h ↦ hb p h hp')
  · intro x hx
    by_cases hfix : σ x = x
    · simpa [hfix, zero_pow hk.ne'] using hM
    simpa [w] using hn (singleton_subset_iff.mpr hx) (by simpa using hfix)
  intro x hx
  obtain ⟨I, K, hi, hk, h₁, h₂', hd, hu⟩ := h.split_odd hp' hx
  change ∑ y ∈ s, w y ≤ 2 * M + w x
  rw [← sum_erase_add _ _ hx, ← hu]
  exact add_le_add (h₂ hi hk h₁ h₂' hd) le_rfl

end IsOrbitBlock

/-- **Rounding on a permutation.** A disjoint subset of its directed
edges captures the whole power variation up to twice the odd-cycle
factor. Fixed points make no contribution. -/
theorem exists_variation_matching [Finite V] (σ : Perm V)
    (hs : ∀ x ∈ s, σ x ∈ s) (f : V → ℝ) (hk : 0 < k) (hc : IsCycleBound k c) :
    ∃ J ⊆ s, (∀ x ∈ J, σ x ∉ J) ∧
      ∑ x ∈ s, |f x - f (σ x)| ^ k ≤ 2 * (1 + c) * ∑ x ∈ J, |f x - f (σ x)| ^ k := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, by simp⟩
    obtain ⟨t, ht, hx, h, h'⟩ := exists_orbitBlock hs hx
    obtain ⟨J, hJ, hj, h₁⟩ := h.exists_rounding f hk hc.1 (fun p hp _ ↦ hc.2 p hp)
    obtain ⟨K, hK, hh, h₂⟩ := ih (s \ t) (sdiff_ssubset ht ⟨x, hx⟩) h'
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

end Equiv.Perm
