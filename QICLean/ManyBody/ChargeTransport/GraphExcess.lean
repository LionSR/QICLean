/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ResponseSpectrum

/-!
# Arbitrary restrictions on allowed odd cycles

If there is any admissible long odd cycle, select the one maximizing
the exact loss. Even for an infinite set of permitted lengths the
maximum is attained. Every possible gap is then attainable on that
one ring.
-/

@[expose] public section

open Finset Incidence Real

namespace ManyBody.Wire

variable {R : ℕ → Prop} {k p : ℕ} {s : ℝ}

theorem zero_mem_restrictedExcesses (R : ℕ → Prop) (hk : 0 < k) :
    0 ∈ restrictedExcesses R k := by
  obtain ⟨V, ι, hV, hd, hι, T, f, hn, ht, he⟩ := zero_mem_finiteExcesses le_rfl hk
  exact ⟨V, ι, hV, hd, hι, T, f, ht, fun p hp hc ↦ by have := hc.card_le; omega, he⟩

/-- Necessary and sufficient for each positive target, with any
predicate on the lengths of simple odd cycles of length at least five. -/
theorem mem_restrictedExcesses_iff (hk : 0 < k) (hs : 0 < s) :
    s ∈ restrictedExcesses R k ↔ ∃ p, 2 ≤ p ∧ R p ∧ s ≤ cycleLoss p k := by
  constructor
  · rintro ⟨V, ι, _, _, _, T, f, ht, hr, he⟩
    obtain ⟨p, hp, hc, hu⟩ := he.exists_dominating_cycle ht hk hs
    exact ⟨p, hp, hr p hp hc, hu⟩
  rintro ⟨p, hp, hr, hu⟩
  apply ringExcesses_subset_restricted hp hr
  rw [ringExcesses_eq_Icc hp hk]
  exact ⟨hs.le, hu⟩

theorem restrictedExcesses_eq_zero (hR : ∀ p, 2 ≤ p → ¬ R p) (hk : 0 < k) :
    restrictedExcesses R k = {0} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨zero_mem_restrictedExcesses R hk, ?_⟩
  rintro s ⟨V, ι, _, _, _, T, f, ht, hr, he⟩
  exact he.eq_zero_of_no_long_odd_cycles ht hk (fun p hp hc ↦ hR p hp (hr _ hp hc))

/-- Only a finite initial segment needs to be searched once a
positive reference value is known. -/
theorem exists_max_cycleLoss (hR : ∃ p, 2 ≤ p ∧ R p) (hk : 0 < k) :
    ∃ p, 2 ≤ p ∧ R p ∧ ∀ q, 2 ≤ q → R q → cycleLoss q k ≤ cycleLoss p k := by
  classical
  obtain ⟨j, hj, hr⟩ := hR
  have hc := cycleLoss_pos hj hk
  obtain ⟨N, hn⟩ := exists_nat_gt (1 / cycleLoss j k)
  let S := (range (N + j + 1)).filter fun i ↦ 2 ≤ i ∧ R i
  have hm : j ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), hj, hr⟩
  obtain ⟨p, hp, hu⟩ := exists_max_image S (fun i ↦ cycleLoss i k) ⟨j, hm⟩
  obtain ⟨_, h₂, h₃⟩ := mem_filter.mp hp
  refine ⟨p, h₂, h₃, fun q hq hq' ↦ ?_⟩
  by_cases h : q < N + j + 1
  · exact hu q (mem_filter.mpr ⟨mem_range.mpr h, hq, hq'⟩)
  refine (cycleLoss_le _ _).trans ((cycleExcess_le (by omega : 0 < q) k).trans
    (le_trans ?_ (hu j hm)))
  have ht : (N : ℝ) ≤ q := by exact_mod_cast (show N ≤ q by omega)
  have hb : 1 / cycleLoss j k ≤ 2 * (q : ℝ) + k := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith [Nat.cast_nonneg (α := ℝ) N]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * q + k)).mpr
    ((div_le_iff₀ hc).mp hb |>.trans_eq (mul_comm _ _))

theorem restrictedExcesses_eq_ring (hR : ∃ p, 2 ≤ p ∧ R p) (hk : 0 < k) :
    ∃ p, 2 ≤ p ∧ R p ∧ restrictedExcesses R k = ringExcesses (2 * p) k := by
  obtain ⟨p, hp, hr, hu⟩ := exists_max_cycleLoss hR hk
  refine ⟨p, hp, hr, Set.Subset.antisymm ?_ (ringExcesses_subset_restricted hp hr)⟩
  rw [ringExcesses_eq_Icc hp hk]
  intro s hs
  refine ⟨?_, (restrictedExcesses_le_iff hk (cycleLoss_nonneg _ _)).mpr hu s hs⟩
  obtain ⟨V, ι, _, _, _, T, f, _, _, he⟩ := hs
  exact he.nonneg hk

end ManyBody.Wire
