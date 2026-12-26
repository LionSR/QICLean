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
* `ManyBody.card_biUnion_add_card_le`: the number of sites of a connected set of terms.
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

omit [Fintype κ] [DecidableEq κ] in
/-- **The sites of a connected set of terms.** If the terms of `C` are connected through common
sites, then `|⋃_{i ∈ C} T_i| + |C| ≤ ∑_{i ∈ C} |T_i| + 1`: each term after the first shares a site
with the earlier ones. -/
theorem card_biUnion_add_card_le [Finite κ] {C : Finset κ}
    (hC : ((overlapGraph T).induce (C : Set κ)).Connected) :
    #(C.biUnion T) + #C ≤ ∑ i ∈ C, #(T i) + 1 := by
  classical
  cases nonempty_fintype κ
  obtain ⟨⟨i₀, hi₀⟩⟩ := hC.nonempty
  -- A largest nonempty subset of `C` that satisfies the bound.
  obtain ⟨D, hD, hmax⟩ := exists_max_image
    (C.powerset.filter fun D ↦ D.Nonempty ∧ #(D.biUnion T) + #D ≤ ∑ i ∈ D, #(T i) + 1) card
    ⟨{i₀}, mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 hi₀), singleton_nonempty _,
      by simp⟩⟩
  obtain ⟨hDC, hDne, hDb⟩ := mem_filter.1 hD
  have hDC := mem_powerset.1 hDC
  -- It is all of `C`, since otherwise a term of `C` that overlaps it could be added.
  suffices hCD : C ⊆ D by rwa [Subset.antisymm hCD hDC]
  refine subset_of_connected_of_disjoint_boundary (overlapGraph T) hC
    (by rwa [inter_eq_right.2 hDC]) (Finset.disjoint_left.2 fun i hi hi' ↦ ?_)
  obtain ⟨hiD, l, hl, -, v, hv⟩ := (mem_boundary _).1 hi'
  have hv := mem_inter.1 hv
  have h1 := card_union_add_card_inter (T i) (D.biUnion T)
  have h2 : 0 < #(T i ∩ D.biUnion T) :=
    card_pos.2 ⟨v, mem_inter.2 ⟨hv.1, mem_biUnion.2 ⟨l, hl, hv.2⟩⟩⟩
  have h3 := hmax (insert i D) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hi hDC),
    insert_nonempty _ _, by
      rw [biUnion_insert, card_insert_of_notMem hiD, sum_insert hiD]
      omega⟩)
  rw [card_insert_of_notMem hiD] at h3
  omega

/-- **The terms in or next to a connected set.** If every term acts on at most `k` sites and every
site lies in at most `g ≥ 1` terms, then `|C ∪ ∂C| ≤ (k - 1)(g - 1) |C| + g` for every connected set
`C` of terms. The terms that contain a site of `S = ⋃_{i ∈ C} T_i`, counted with the number of these
sites, are at most `g |S|`; the terms of `C` contribute `∑_{i ∈ C} |T_i| ≥ |S| + |C| - 1`, and those
of `∂C` at least `|∂C|`. -/
theorem card_union_boundary_le {k g : ℕ} (hg : 0 < g) (hk : ∀ i, #(T i) ≤ k)
    (hT : ∀ v, #{i | v ∈ T i} ≤ g) {C : Finset κ}
    (hC : ((overlapGraph T).induce (C : Set κ)).Connected) :
    #(C ∪ boundary (overlapGraph T) C) ≤ (k - 1) * (g - 1) * #C + g := by
  have hdisj : Disjoint C (boundary (overlapGraph T) C) :=
    Finset.disjoint_left.2 fun i hi hi' ↦ ((mem_boundary _).1 hi').1 hi
  set S := C.biUnion T
  have hS : #S + #C ≤ _ := card_biUnion_add_card_le hC
  have hcount : ∑ i ∈ C, #(T i) + #(boundary (overlapGraph T) C) ≤ #S * g := by
    calc _ ≤ ∑ i ∈ C, #{v ∈ S | v ∈ T i} +
          ∑ i ∈ boundary (overlapGraph T) C, #{v ∈ S | v ∈ T i} := by
          refine add_le_add (sum_le_sum fun i hi ↦ card_le_card fun v hv ↦
            mem_filter.2 ⟨mem_biUnion.2 ⟨i, hi, hv⟩, hv⟩) ?_
          rw [card_eq_sum_ones]
          refine sum_le_sum fun i hi ↦ card_pos.2 ?_
          obtain ⟨-, l, hl, -, v, hv⟩ := (mem_boundary _).1 hi
          have hv := mem_inter.1 hv
          exact ⟨v, mem_filter.2 ⟨mem_biUnion.2 ⟨l, hl, hv.2⟩, hv.1⟩⟩
      _ ≤ ∑ i, #{v ∈ S | v ∈ T i} := by
          rw [← sum_union hdisj]
          exact sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = ∑ v ∈ S, #{i | v ∈ T i} := by
          simp only [card_filter]
          exact sum_comm
      _ ≤ #S * g := sum_le_card_nsmul _ _ _ fun v _ ↦ hT v
  have hsum : ∑ i ∈ C, #(T i) ≤ #C * k := sum_le_card_nsmul _ _ _ fun i _ ↦ hk i
  rw [card_union_of_disjoint hdisj]
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_lt hg
  have hSk : #S ≤ (k - 1) * #C + 1 := by
    rcases k with _ | k
    · rw [Nat.zero_sub, Nat.zero_mul]
      omega
    · rw [Nat.add_sub_cancel]
      linarith
  simp only [zero_add, Nat.add_sub_cancel] at hcount ⊢
  nlinarith [Nat.mul_le_mul_right g hSk]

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
