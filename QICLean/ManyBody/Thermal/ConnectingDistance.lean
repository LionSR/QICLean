/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.OverlapGraph
public import QICLean.ManyBody.Sites.Cut
import QICLean.Algebra.Combinatorics.ConnectedSetCount
import QICLean.Analysis.ClusterExpansion.Percolation

/-!
# Distance and growth for the terms of an interaction

Let `T : κ → Finset V` be the supports of a finite family of terms, and call a set of terms
connected when it is connected in the overlap graph of `T`; these are the lattice animals of
arXiv:1309.0816. This file defines the distance of two
regions as the size of a smallest connected set of terms joining them, and the exponential bound
on the number of connected sets of a given size through a given term. With them the sum of
`w ^ |C|` over the connected sets `C` joining two regions decays exponentially in the distance.

## Main definitions and results

* `ManyBody.Connects`, `ManyBody.connectingDist`: connected sets joining two regions, and the
  distance of two regions.
* `ManyBody.termsDist`: the distance of a region and a set of terms.
* `ManyBody.HasGrowthConstant`: the bound `α ^ m` on the number of connected sets.
* `ManyBody.hasGrowthConstant_of_degree_le`, `ManyBody.hasGrowthConstant_of_degree_le_exp`: a
  degree bound `Δ` for the overlap graph gives the constants `max 1 Δ²` and `e Δ`.
* `ManyBody.sum_connects_pow_le`: the sum over the connecting sets.

## References

* M. Kliesch, C. Gogolin, M. J. Kastoryano, A. Riera, J. Eisert, *Locality of temperature*,
  arXiv:1309.0816, eqs. `animal_bound`, `animal_const`.
-/

@[expose] public section

open Finset SimpleGraph _root_.ClusterExpansion

namespace ManyBody

variable {κ V : Type*} [DecidableEq V] (T : κ → Finset V)

/-- The set `C` of terms *connects* the regions `A` and `B`: it is connected in the overlap graph,
some term of `C` meets `A`, and some term of `C` meets `B`. -/
def Connects (A B : Finset V) (C : Finset κ) : Prop :=
  ((overlapGraph T).induce (C : Set κ)).Connected ∧
    (∃ k ∈ C, (T k ∩ A).Nonempty) ∧ ∃ k ∈ C, (T k ∩ B).Nonempty

/-- The distance of two regions for the family of supports `T`: `0` if they overlap, and otherwise
the size of a smallest connected set of terms joining them, which is `⊤` if there is none
(arXiv:1309.0816, Section II). -/
noncomputable def connectingDist (A B : Finset V) : ℕ∞ :=
  open Classical in if Disjoint A B then ⨅ C, ⨅ _ : Connects T A B C, (#C : ℕ∞) else 0

variable {T}

theorem Connects.symm {A B : Finset V} {C : Finset κ} (h : Connects T A B C) : Connects T B A C :=
  ⟨h.1, h.2.2, h.2.1⟩

theorem connectingDist_comm (A B : Finset V) : connectingDist T A B = connectingDist T B A := by
  have h : ∀ C, Connects T A B C ↔ Connects T B A C := fun C ↦ ⟨.symm, .symm⟩
  simp only [connectingDist, h, disjoint_comm]

/-- A connected set joining two regions has at least as many terms as their distance. -/
theorem Connects.connectingDist_le {A B : Finset V} {C : Finset κ} (h : Connects T A B C) :
    connectingDist T A B ≤ #C := by
  unfold connectingDist
  split_ifs
  · exact iInf₂_le C h
  · exact zero_le

/-- A connected set of terms joining a region `A` to a region disjoint from it contains a term
crossing the boundary of `A`. -/
theorem Connects.exists_mem_crossingTerms [Fintype κ] {A B : Finset V} (hAB : Disjoint A B)
    {C : Finset κ} (h : Connects T A B C) : ∃ k ∈ C, k ∈ crossingTerms T A := by
  by_contra! hno
  obtain ⟨hC, ⟨k, hk, hkA⟩, l, hl, hlB⟩ := h
  have hin : ∀ j ∈ C, (T j ∩ A).Nonempty → T j ⊆ A := fun j hj hjA ↦
    not_not.1 fun hn ↦ by
    obtain ⟨x, hx⟩ := hjA
    rw [mem_inter] at hx
    exact hno j hj (mem_crossingTerms.2 ⟨⟨x, hx⟩, not_subset.1 hn⟩)
  obtain ⟨p⟩ := hC.preconnected ⟨k, hk⟩ ⟨l, hl⟩
  have key : ∀ u v : (C : Set κ), ((overlapGraph T).induce (C : Set κ)).Walk u v →
      T u ⊆ A → T v ⊆ A := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u v w huv _ ih =>
      intro hu
      obtain ⟨x, hx⟩ := huv.2
      rw [mem_inter] at hx
      exact ih (hin v.val v.property ⟨x, mem_inter.2 ⟨hx.2, hu hx.1⟩⟩)
  obtain ⟨x, hx⟩ := hlB
  rw [mem_inter] at hx
  exact Finset.disjoint_left.1 hAB (key _ _ p (hin k hk hkA) hx.1) hx.2

variable (T) in
/-- The distance `dist(A, F)` of a region `A` and a set `F` of terms: the smallest distance of `A`
and the support of a term of `F` (arXiv:1309.0816, Section II). -/
noncomputable def termsDist (A : Finset V) (F : Finset κ) : ℕ∞ :=
  ⨅ k ∈ F, connectingDist T A (T k)

theorem termsDist_le {A : Finset V} {F : Finset κ} {k : κ} (hk : k ∈ F) :
    termsDist T A F ≤ connectingDist T A (T k) :=
  iInf₂_le k hk

/-- Overlapping regions have distance `0`. -/
theorem connectingDist_eq_zero {A B : Finset V} (h : ¬ Disjoint A B) :
    connectingDist T A B = 0 := by
  rw [connectingDist, ite_eq_right h]

/-- Regions at positive distance are disjoint. -/
theorem disjoint_of_connectingDist_pos {A B : Finset V} (h : 0 < connectingDist T A B) :
    Disjoint A B := by
  by_contra hn
  exact h.ne' (connectingDist_eq_zero hn)

variable (T) in
/-- The family of supports `T` has growth constant at most `α`: for every term `k` and every `m`,
at most `α ^ m` connected sets of `m` terms contain `k` (arXiv:1309.0816, eqs. `animal_bound` and
`animal_const`). -/
def HasGrowthConstant (α : ℝ) : Prop :=
  ∀ (k : κ) (m : ℕ) (F : Finset (Finset κ)),
    (∀ C ∈ F, k ∈ C ∧ #C = m ∧ ((overlapGraph T).induce (C : Set κ)).Connected) →
      (#F : ℝ) ≤ α ^ m

/-- If every support meets at most `Δ` others, then `max 1 Δ²` is a growth constant. -/
theorem hasGrowthConstant_of_degree_le [Fintype κ] [DecidableEq κ] {Δ : ℕ}
    (hΔ : ∀ k, (overlapGraph T).degree k ≤ Δ) :
    HasGrowthConstant T (max 1 ((Δ : ℝ) ^ 2)) := by
  intro k m F hF
  have h1 : #F ≤ Δ ^ (2 * (m - 1)) := by
    refine le_trans (card_le_card fun C hC ↦ ?_) (card_connected_induce_mem_le _ hΔ k m)
    simpa using hF C hC
  have h2 : (1 : ℝ) ≤ max 1 ((Δ : ℝ) ^ 2) := le_max_left _ _
  calc (#F : ℝ) ≤ ((Δ : ℝ) ^ 2) ^ (m - 1) := by rw [← pow_mul]; exact_mod_cast h1
    _ ≤ max 1 ((Δ : ℝ) ^ 2) ^ (m - 1) := pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
    _ ≤ _ := pow_le_pow_right₀ h2 (Nat.sub_le m 1)

/-- If every support meets at most `Δ` others, with `Δ ≥ 1`, then `e Δ` is a growth constant
(arXiv:1309.0816, after eq. `animal_const` and Section `sec:embedding`). For hypercubes of edge
length `R` in `ℤ^D` one has `Δ = (2 R + 1)^D - 1`, which gives the printed constant. -/
theorem hasGrowthConstant_of_degree_le_exp [Fintype κ] [DecidableEq κ] {Δ : ℕ} (hΔ0 : 0 < Δ)
    (hΔ : ∀ k, (overlapGraph T).degree k ≤ Δ) : HasGrowthConstant T (Real.exp 1 * Δ) := by
  intro k m F hF
  refine le_trans ?_ (card_connected_induce_mem_le_exp _ hΔ0 hΔ k m)
  exact_mod_cast card_le_card fun C hC ↦ by simpa using hF C hC

/-- A growth constant of a nonempty family is at least `1`, since a single term is connected. -/
theorem HasGrowthConstant.one_le {α : ℝ} (h : HasGrowthConstant T α) (k : κ) : 1 ≤ α := by
  have := h k 1 {{k}} fun C hC ↦ by
    rw [mem_singleton.1 hC, coe_singleton]
    exact ⟨mem_singleton_self k, card_singleton k,
      (SimpleGraph.connected_iff _).2 ⟨.of_subsingleton, ⟨⟨k, rfl⟩⟩⟩⟩
  simpa using this

/-- **The sum over the sets joining two regions.** Let `T` have growth constant at most `α`, let
`0 ≤ w` with `α w < 1`, and let the disjoint regions `A` and `B` have distance at least `L`. Then
`∑_C w^{|C|} ≤ a (α w)^L / (1 - α w)`, where `C` runs over the connected sets of terms joining `A`
and `B`, and `a` is the smaller of the numbers of terms crossing the boundaries of `A` and `B`. -/
theorem sum_connects_pow_le [Fintype κ] {α w : ℝ} (hα0 : 0 ≤ α)
    (hα : HasGrowthConstant T α) (hw : 0 ≤ w) (hαw : α * w < 1) {A B : Finset V}
    (hAB : Disjoint A B) {L : ℕ} (hL : (L : ℕ∞) ≤ connectingDist T A B) {F : Finset (Finset κ)}
    (hF : ∀ C ∈ F, Connects T A B C) :
    ∑ C ∈ F, w ^ #C ≤
      (min #(crossingTerms T A) #(crossingTerms T B) : ℕ) * ((α * w) ^ L / (1 - α * w)) := by
  classical
  have hr0 : 0 ≤ α * w := mul_nonneg hα0 hw
  -- It suffices to count through the terms crossing the boundary of either region.
  have key : ∀ K : Finset κ, (∀ C ∈ F, ∃ k ∈ C, k ∈ K) →
      ∑ C ∈ F, w ^ #C ≤ #K * ((α * w) ^ L / (1 - α * w)) := by
    intro K hK
    have hcount : ∀ m, (#{C ∈ F | #C = m} : ℝ) ≤ #K * α ^ m := by
      intro m
      have hsub : {C ∈ F | #C = m} ⊆ K.biUnion fun k ↦ {C ∈ F | #C = m ∧ k ∈ C} := fun C hC ↦ by
        rw [mem_filter] at hC
        obtain ⟨k, hkC, hkK⟩ := hK C hC.1
        exact mem_biUnion.2 ⟨k, hkK, mem_filter.2 ⟨hC.1, hC.2, hkC⟩⟩
      calc (#{C ∈ F | #C = m} : ℝ) ≤ ∑ k ∈ K, (#{C ∈ F | #C = m ∧ k ∈ C} : ℝ) := by
            exact_mod_cast (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ _k ∈ K, α ^ m := sum_le_sum fun k _ ↦ hα k m _ fun C hC ↦ by
            rw [mem_filter] at hC
            exact ⟨hC.2.2, hC.2.1, (hF C hC.1).1⟩
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have hcard : ∀ C ∈ F, L - 1 + 1 ≤ #C := fun C hC ↦ by
      have h1 : L ≤ #C := by exact_mod_cast hL.trans (hF C hC).connectingDist_le
      have h2 : 0 < #C := card_pos.2 ((hF C hC).2.1.imp fun _ h ↦ h.1)
      omega
    refine (sum_pow_le_of_card_le hcard hcount (Nat.cast_nonneg _) hα0 hw hαw).trans ?_
    gcongr _ * (?_ / _)
    exact pow_le_pow_of_le_one hr0 hαw.le (by omega)
  rcases min_choice #(crossingTerms T A) #(crossingTerms T B) with h | h <;> rw [h]
  · exact key _ fun C hC ↦ (hF C hC).exists_mem_crossingTerms hAB
  · exact key _ fun C hC ↦ (hF C hC).symm.exists_mem_crossingTerms hAB.symm

end ManyBody
