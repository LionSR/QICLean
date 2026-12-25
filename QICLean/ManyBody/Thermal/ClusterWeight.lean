/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import QICLean.Analysis.ClusterExpansion.Truncation

/-!
# The weight of a cluster at high temperature

In the cluster expansion of a Gibbs state whose terms satisfy `‖β h_k‖ ≤ b`, a multiple `s` of the
identity, `0 ≤ s ≤ b`, may be added to each term. A connected set `C` of terms then contributes at
most `(e^{b+s} - 1)^{|C|} e^{(b-s) |C ∪ ∂C|}`, where `∂C` is the set of the terms outside `C` that
overlap a term of `C`: the first factor bounds the terms of `C`, the second one the cost of
switching off the terms in `C ∪ ∂C`. The high-temperature theorems use only that this is at most
`K w^{|C|}` for some shift `s`.

There are two such bounds. The shift `s = b` makes the terms positive, the boundary costs nothing,
and `w = e^{2b} - 1`. Without a shift the boundary has to be counted. If every term acts on at most
`k` sites and every site lies in at most `g` terms, then `|C ∪ ∂C| ≤ (k-1)(g-1) |C| + g`, and
`w = (e^b - 1) e^{b (k-1)(g-1)}`. The second weight is the smaller one when the growth constant of
the family is not small compared with `(k-1)(g-1)`, as on the lattices `ℤ^d`.

## Main definitions and results

* `ManyBody.HasClusterWeight`: the bound `K w^{|C|}` of the contribution of a connected set.
* `ManyBody.hasClusterWeight_shifted`: the weight `e^{2b} - 1`.
* `ManyBody.card_union_boundary_le`: the bound `(k-1)(g-1) |C| + g` of the terms in or next to `C`.
* `ManyBody.hasClusterWeight_of_degree_le`: the weight `(e^b - 1) e^{b (k-1)(g-1)}`.

## References

* M. Kliesch, C. Gogolin, M. J. Kastoryano, A. Riera, J. Eisert, *Locality of temperature*,
  arXiv:1309.0816, Lemmas `rho_of_G_tailored` and `rho_m_bound`.
-/

@[expose] public section

open Finset SimpleGraph _root_.ClusterExpansion

namespace ManyBody

variable {κ V : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq V] (T : κ → Finset V)

/-- Terms of norm at most `b` with supports `T` have *cluster weight* `w ≥ 0` with constant `K ≥ 0`
if for some shift `s ∈ [0, b]` every connected set `C` of terms satisfies
`(e^{b+s} - 1)^{|C|} e^{(b-s) |C ∪ ∂C|} ≤ K w^{|C|}`, where `∂C` is the set of the terms outside
`C` that overlap a term of `C`. -/
def HasClusterWeight (b K w : ℝ) : Prop :=
  0 ≤ K ∧ 0 ≤ w ∧ ∃ s, 0 ≤ s ∧ s ≤ b ∧
    ∀ C : Finset κ, ((overlapGraph T).induce (C : Set κ)).Connected →
      (Real.exp (b + s) - 1) ^ #C * Real.exp ((b - s) * #(C ∪ boundary (overlapGraph T) C)) ≤
        K * w ^ #C

/-- **The weight of positive terms.** With the shift `s = b` the boundary of a cluster costs
nothing, and the weight is `e^{2b} - 1`. -/
theorem hasClusterWeight_shifted {b : ℝ} (hb : 0 ≤ b) :
    HasClusterWeight T b 1 (Real.exp (2 * b) - 1) :=
  ⟨zero_le_one, sub_nonneg.2 (Real.one_le_exp (by positivity)), b, hb, le_rfl, fun C _ ↦ by
    rw [sub_self, zero_mul, Real.exp_zero, two_mul, mul_one, one_mul]⟩

variable {T}

/-- **The terms in or next to a connected set.** If every term acts on at most `k` sites and every
site lies in at most `g ≥ 1` terms, then `|C ∪ ∂C| ≤ (k - 1)(g - 1) |C| + g` for every connected set
`C` of terms: a term added to `C` brings at most `k - 1` new sites, each with at most `g - 1`
further terms. -/
theorem card_union_boundary_le {k g : ℕ} (hg : 0 < g) (hk : ∀ i, #(T i) ≤ k)
    (hT : ∀ v, #{i | v ∈ T i} ≤ g) {C : Finset κ}
    (hC : ((overlapGraph T).induce (C : Set κ)).Connected) :
    #(C ∪ boundary (overlapGraph T) C) ≤ (k - 1) * (g - 1) * #C + g := by
  -- One more term adds at most `(g - 1)` terms for each of its new sites.
  have hnew : ∀ (i : κ) (R : Finset V),
      #((T i \ R).biUnion fun v ↦ ({j | v ∈ T j} : Finset κ).erase i) ≤ #(T i \ R) * (g - 1) :=
    fun i R ↦ card_biUnion_le_card_mul _ _ _ fun v hv ↦ by
      rw [card_erase_of_mem (by simpa using (mem_sdiff.1 hv).1)]
      exact Nat.sub_le_sub_right (hT v) 1
  -- A largest subset of `C` that satisfies the bound.
  let P : Finset κ → Prop := fun D ↦ D.Nonempty ∧
    #(D ∪ boundary (overlapGraph T) D) ≤ (k - 1) * (g - 1) * #D + g
  obtain ⟨i₀, hi₀⟩ : C.Nonempty := by
    obtain ⟨x⟩ := hC.nonempty
    exact ⟨x, x.property⟩
  have h0 : P {i₀} := by
    refine ⟨singleton_nonempty _, ?_⟩
    have hsub : ({i₀} : Finset κ) ∪ boundary (overlapGraph T) {i₀} ⊆
        insert i₀ ((T i₀ \ ∅).biUnion fun v ↦ ({j | v ∈ T j} : Finset κ).erase i₀) := by
      intro j hj
      rcases mem_union.1 hj with hj | hj
      · exact mem_insert.2 (.inl (mem_singleton.1 hj))
      · obtain ⟨hj1, i, hi, -, v, hv⟩ := (mem_boundary _).1 hj
        rw [mem_singleton.1 hi, mem_inter] at hv
        exact mem_insert_of_mem (mem_biUnion.2 ⟨v, by simpa using hv.2,
          mem_erase.2 ⟨fun h ↦ hj1 (mem_singleton.2 h), by simpa using hv.1⟩⟩)
    have h1 := (card_le_card hsub).trans (card_insert_le _ _)
    have h2 := hnew i₀ ∅
    have h3 : #(T i₀ \ ∅) * (g - 1) ≤ (k - 1) * (g - 1) + (g - 1) := by
      rw [sdiff_empty, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ ((hk i₀).trans (by omega))
    rw [card_singleton, mul_one]
    omega
  obtain ⟨D, hD, hmax⟩ := exists_max_image (C.powerset.filter P) card
    ⟨{i₀}, mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 hi₀), h0⟩⟩
  obtain ⟨hDC, hDne, hDb⟩ := mem_filter.1 hD
  have hDC := mem_powerset.1 hDC
  -- It is all of `C`, since otherwise a term of `C` next to it could be added.
  have hCD : C ⊆ D := by
    refine subset_of_connected_of_disjoint_boundary (overlapGraph T) hC
      (by rwa [inter_eq_right.2 hDC]) (Finset.disjoint_left.2 fun i hiC hiD ↦ ?_)
    obtain ⟨hinD, l, hl, -, v, hv⟩ := (mem_boundary _).1 hiD
    rw [mem_inter] at hv
    have hsub : insert i D ∪ boundary (overlapGraph T) (insert i D) ⊆
        (D ∪ boundary (overlapGraph T) D) ∪
          (T i \ D.biUnion T).biUnion fun v ↦ ({j | v ∈ T j} : Finset κ).erase i := by
      have hold : ∀ j, (∃ l ∈ D, (T j ∩ T l).Nonempty) →
          j ∈ D ∪ boundary (overlapGraph T) D := fun j ⟨l, hl, hjl⟩ ↦ by
        by_cases hjD : j ∈ D
        · exact mem_union_left _ hjD
        · exact mem_union_right _ ((mem_boundary _).2 ⟨hjD, l, hl, fun h ↦ hjD (h ▸ hl), hjl⟩)
      intro j hj
      rcases mem_union.1 hj with hj | hj
      · rcases mem_insert.1 hj with rfl | hj
        · exact mem_union_left _ (mem_union_right _ hiD)
        · exact mem_union_left _ (mem_union_left _ hj)
      · obtain ⟨hj1, l', hl', -, u, hu⟩ := (mem_boundary _).1 hj
        rcases mem_insert.1 hl' with rfl | hl'
        · rw [mem_inter] at hu
          by_cases huD : u ∈ D.biUnion T
          · obtain ⟨m, hm, hum⟩ := mem_biUnion.1 huD
            exact mem_union_left _ (hold j ⟨m, hm, u, mem_inter.2 ⟨hu.1, hum⟩⟩)
          · exact mem_union_right _ (mem_biUnion.2 ⟨u, mem_sdiff.2 ⟨hu.2, huD⟩,
              mem_erase.2 ⟨fun h ↦ hj1 (h ▸ mem_insert_self _ _), by simpa using hu.1⟩⟩)
        · exact mem_union_left _ (hold j ⟨l', hl', u, hu⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := hnew i (D.biUnion T)
    have h3 : #(T i \ D.biUnion T) ≤ k - 1 := by
      have : #(T i \ D.biUnion T) < #(T i) :=
        card_lt_card ⟨sdiff_subset, fun h ↦
          (mem_sdiff.1 (h hv.1)).2 (mem_biUnion.2 ⟨l, hl, hv.2⟩)⟩
      have := hk i
      omega
    have h4 := Nat.mul_le_mul_right (g - 1) h3
    have hPi : P (insert i D) := by
      refine ⟨insert_nonempty _ _, ?_⟩
      rw [card_insert_of_notMem hinD, Nat.mul_succ]
      omega
    have := hmax _ (mem_filter.2 ⟨mem_powerset.2 (insert_subset hiC hDC), hPi⟩)
    rw [card_insert_of_notMem hinD] at this
    omega
  rwa [Subset.antisymm hCD hDC]

/-- **The weight without a shift.** If every term acts on at most `k` sites and every site lies in
at most `g ≥ 1` terms, then the weight is `(e^b - 1) e^{b (k-1)(g-1)}`, with constant `e^{b g}`.

For two-site terms on a chain, `(k-1)(g-1) = 1` and the weight is `e^b (e^b - 1)`, the one printed
in arXiv:1309.0816. For nearest-neighbour terms on `ℤ^d`, `(k-1)(g-1) = 2d - 1`. -/
theorem hasClusterWeight_of_degree_le {b : ℝ} (hb : 0 ≤ b) {k g : ℕ} (hg : 0 < g)
    (hk : ∀ i, #(T i) ≤ k) (hT : ∀ v, #{i | v ∈ T i} ≤ g) :
    HasClusterWeight T b (Real.exp (b * g))
      ((Real.exp b - 1) * Real.exp (b * ((k - 1) * (g - 1) : ℕ))) := by
  have h0 : 0 ≤ Real.exp b - 1 := sub_nonneg.2 (Real.one_le_exp hb)
  refine ⟨(Real.exp_pos _).le, by positivity, 0, le_rfl, hb, fun C hC ↦ ?_⟩
  have h : (#(C ∪ boundary (overlapGraph T) C) : ℝ) ≤ ((k - 1) * (g - 1) : ℕ) * #C + g := by
    exact_mod_cast card_union_boundary_le hg hk hT hC
  rw [add_zero, sub_zero, mul_pow, ← Real.exp_natCast_mul]
  calc _ ≤ (Real.exp b - 1) ^ #C *
        Real.exp (b * (((k - 1) * (g - 1) : ℕ) * #C + g)) := by gcongr
    _ = _ := by
      rw [mul_add, Real.exp_add]
      ring_nf

end ManyBody
