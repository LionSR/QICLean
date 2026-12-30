/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.WeightedMatching
public import QICLean.Analysis.Real.MedianPairs
public import QICLean.Analysis.Optimization.Cycle.Rounding

/-!
# Integer and fractional matching for differences of real fields

Parallel edges, loops and empty supports are allowed. Their weighted
packing value is at most `1 + 1/(k+4)` times the ordinary matching
value when pair rewards are `|f x - f y|^k`.
-/

@[expose] public section

open Finset Equiv Real

namespace Incidence

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {I : Finset ι} {w : ι → ℝ} {B c : ℝ} {k : ℕ}

/-- Two sites form a labelled pair. -/
def PairRelation (T : ι → Finset V) (x y : V) : Prop :=
  ∃ i, T i = {x, y}

omit [Fintype ι] [DecidableEq V] in
private theorem sum_pairs (s : Finset V) (h : s.card = 2) (f : V → ℝ) (hk : 0 < k) :
    ∑ x ∈ s, ∑ y ∈ s, |f x - f y| ^ k = 2 * s.medianCost f ^ k := by
  classical
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp h
  simp [hxy, medianCost_pair, zero_pow hk.ne', abs_sub_comm (f y) (f x), two_mul]

omit [Fintype ι] in
private theorem lift_starts [Finite V] (σ : Perm V)
    (he : ∀ x, σ x ≠ x → ∃ i ∈ I, T i = {x, σ x})
    {J : Finset V} (hj : ∀ x ∈ J, σ x ∉ J) (f : V → ℝ) (k : ℕ) :
    ∃ K ⊆ I, IsMatching T K ∧
      ∑ x ∈ J, |f x - f (σ x)| ^ k = ∑ i ∈ K, (T i).medianCost f ^ k := by
  let := Fintype.ofFinite V
  obtain ⟨K, hK, hm, h⟩ := exists_crossing_matching σ J he (fun s ↦ s.medianCost f ^ k)
  have hf : univ.filter (fun x ↦ x ∈ J ∧ σ x ∉ J) = J := by
    ext x
    simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
    exact hj x
  exact ⟨K, hK, hm, by simpa only [hf, medianCost_pair] using h.symm⟩

variable [Finite V]

/-- Apply an arbitrary orbit certificate to a packing of pairs. -/
theorem Packing.exists_power_matching_of_orbits (hw : Packing T (fun _ ↦ B) w) (hb : 0 ≤ B)
    (ht : ∀ i ∈ I, (T i).card = 2) (f : V → ℝ) (hk : 0 < k)
    (hc : Perm.OrbitBound (PairRelation T) k c) :
    ∃ K ⊆ I, IsMatching T K ∧
      ∑ i ∈ I, w i * (T i).medianCost f ^ k ≤ B * (1 + c) * ∑ i ∈ K, (T i).medianCost f ^ k := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨σ, he, hu⟩ := hw.exists_perm hb ht (p := fun x y ↦ |f x - f y| ^ k)
    (fun x ↦ by simp [zero_pow hk.ne'])
  obtain ⟨J, _, hj, hd⟩ := σ.exists_variation_matching_of_orbits (s := univ)
    (fun _ _ ↦ mem_univ _) (fun x _ hx ↦ by
      obtain ⟨i, _, hi⟩ := he x hx
      exact ⟨i, hi⟩) f hc
  obtain ⟨K, hK, hm, hs⟩ := lift_starts σ he hj f k
  refine ⟨K, hK, hm, le_of_mul_le_mul_left ?_ zero_lt_two⟩
  refine le_trans ?_ ((hu.trans (mul_le_mul_of_nonneg_left hd hb)).trans_eq ?_)
  · rw [Finset.mul_sum]
    refine sum_le_sum fun i hi ↦ le_of_eq ?_
    rw [sum_pairs _ (ht i hi) f hk]
    ring
  rw [hs]
  ring

/-- Any fractional packing of the given pairs admits an integral
rounding with loss controlled only by the odd cycle constants. -/
theorem Packing.exists_power_matching (hw : Packing T (fun _ ↦ B) w) (hb : 0 ≤ B)
    (ht : ∀ i ∈ I, (T i).card = 2) (f : V → ℝ) (hk : 0 < k) (hc : IsCycleBound k c) :
    ∃ K ⊆ I, IsMatching T K ∧
      ∑ i ∈ I, w i * (T i).medianCost f ^ k ≤ B * (1 + c) * ∑ i ∈ K, (T i).medianCost f ^ k :=
  hw.exists_power_matching_of_orbits hb ht f hk (Perm.OrbitBound.of_cycleBound hk hc)

/-- Compare on a graph of arity at most two using any orbit bound. -/
theorem Packing.sum_power_le_matching_of_orbits (hw : Packing T (fun _ ↦ B) w) (hb : 0 ≤ B)
    (ht : ∀ i, (T i).card ≤ 2) (f : V → ℝ) (hk : 0 < k)
    (hc : Perm.OrbitBound (PairRelation T) k c) :
    ∑ i, w i * (T i).medianCost f ^ k ≤
      B * (1 + c) * matchingValue T (fun i ↦ (T i).medianCost f ^ k) := by
  let I := univ.filter fun i ↦ (T i).card = 2
  obtain ⟨K, _, hm, hs⟩ := hw.exists_power_matching_of_orbits hb (I := I)
    (fun _ hi ↦ (mem_filter.mp hi).2) f hk hc
  have h₀ := hc.1
  refine le_trans ?_ (hs.trans (mul_le_mul_of_nonneg_left (hm.sum_le _) (by positivity)))
  refine le_of_eq (sum_subset (subset_univ I) fun i _ hi ↦ ?_).symm
  have hn : (T i).card ≠ 2 := fun h ↦ hi (mem_filter.mpr ⟨mem_univ _, h⟩)
  have h₁ : (T i).card ≤ 1 := by have := ht i; omega
  have hz : (T i).medianCost f = 0 := by
    rw [medianCost_eq_zero_iff]
    rcases (T i).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact ⟨0, by simp [h]⟩
    exact ⟨f x, fun y hy ↦ congrArg f (card_le_one_iff.mp h₁ hy hx)⟩
  rw [hz, zero_pow hk.ne', mul_zero]

/-- Power profits on pair graphs have a smaller integrality gap
than unconstrained edge profits. -/
theorem Packing.sum_power_le_matching (hw : Packing T (fun _ ↦ B) w) (hb : 0 ≤ B)
    (ht : ∀ i, (T i).card ≤ 2) (f : V → ℝ) (hk : 0 < k) (hc : IsCycleBound k c) :
    ∑ i, w i * (T i).medianCost f ^ k ≤
      B * (1 + c) * matchingValue T (fun i ↦ (T i).medianCost f ^ k) :=
  hw.sum_power_le_matching_of_orbits hb ht f hk (Perm.OrbitBound.of_cycleBound hk hc)

/-- Universal additive excess of at most `1/(k+4)` relative to
the matching reward. For `k=1` this gives the factor `6/5`. -/
theorem Packing.sum_power_le_reciprocal (hw : Packing T (fun _ ↦ B) w) (hb : 0 ≤ B)
    (ht : ∀ i, (T i).card ≤ 2) (f : V → ℝ) (hk : 0 < k) :
    ∑ i, w i * (T i).medianCost f ^ k ≤
      B * (1 + 1 / (k + 4 : ℝ)) * matchingValue T (fun i ↦ (T i).medianCost f ^ k) :=
  hw.sum_power_le_matching hb ht f hk (isCycleBound_reciprocal k)

end Incidence
