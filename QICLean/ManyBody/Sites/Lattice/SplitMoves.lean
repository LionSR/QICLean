/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.CutMoment
public import QICLean.Analysis.Real.MedianPairs
import QICLean.Analysis.Real.FinitePower
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

/-!
# Splitting a number-preserving move into disjoint transfers

Equal cardinalities allow us to pair the lost sites with the gained
sites. If changes are confined to a set, these pairs form a matching
across the starting configuration, of size at most its minority count.
-/

@[expose] public section

open Finset

namespace ManyBody

variable {V : Type*} [DecidableEq V] {D E S : Finset V}

/-- Pair a lost site with a gained site. The choice of bijection has
no effect on the signed total change. -/
noncomputable def movePair (h : D.card = E.card) (x : ↥(D \ E)) : Finset V :=
  {x.val, (equivOfCardEq (card_sdiff_comm h) x).val}

theorem movePair_crosses (h : D.card = E.card) (x : ↥(D \ E)) :
    ∃ a ∈ D, ∃ b ∉ D, movePair h x = {a, b} :=
  ⟨_, (mem_sdiff.mp x.property).1, _,
    (mem_sdiff.mp (equivOfCardEq (card_sdiff_comm h) x).property).2, rfl⟩

theorem movePair_disjoint (h : D.card = E.card) :
    Pairwise fun x y ↦ Disjoint (movePair h x) (movePair h y) := by
  let e := equivOfCardEq (card_sdiff_comm h)
  intro x y hxy
  refine disjoint_left.mpr fun a hx hy ↦ ?_
  simp only [movePair, mem_insert, mem_singleton] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hxy (Subtype.ext (hx.symm.trans hy))
  · exact (mem_sdiff.mp (e y).property).2 ((hx.symm.trans hy) ▸ (mem_sdiff.mp x.property).1)
  · exact (mem_sdiff.mp (e x).property).2 ((hy.symm.trans hx) ▸ (mem_sdiff.mp y.property).1)
  exact hxy (e.injective (Subtype.ext (hx.symm.trans hy)))

theorem movePair_subset (h : D.card = E.card) (ha : D \ E ⊆ S) (hb : E \ D ⊆ S)
    (x : ↥(D \ E)) : movePair h x ⊆ S :=
  insert_subset (ha x.property)
    (singleton_subset_iff.mpr (hb (equivOfCardEq (card_sdiff_comm h) x).property))

theorem moved_le_cutMultiplicity (h : D.card = E.card) (ha : D \ E ⊆ S) (hb : E \ D ⊆ S) :
    (D \ E).card ≤ cutMultiplicity D S := by
  refine le_min (card_le_card fun x hx ↦ mem_inter.mpr ⟨ha hx, (mem_sdiff.mp hx).1⟩) ?_
  rw [card_sdiff_comm h]
  exact card_le_card fun x hx ↦ mem_sdiff.mpr ⟨hb hx, (mem_sdiff.mp hx).2⟩

/-- Exact signed displacement, before any loss from taking absolute values. -/
theorem sum_sub_eq_moves (h : D.card = E.card) (f : V → ℝ) :
    (∑ x ∈ D, f x) - ∑ x ∈ E, f x =
      ∑ x : ↥(D \ E), (f x - f (equivOfCardEq (card_sdiff_comm h) x)) := by
  let e := equivOfCardEq (card_sdiff_comm h)
  rw [sum_sub_distrib, sum_coe_sort, Fintype.sum_equiv e
    (fun x ↦ f (e x)) (fun y ↦ f y) (fun _ ↦ rfl), sum_coe_sort]
  rw [← sum_inter_add_sum_sdiff D E f, ← sum_inter_add_sum_sdiff E D f, inter_comm E D]
  ring

/-- The cost of passing from a collective move to pairs is the number
of moved particles to the power `k-1`. -/
theorem abs_sum_sub_pow_le_moves (h : D.card = E.card) (f : V → ℝ) {k : ℕ} (hk : 0 < k) :
    |(∑ x ∈ D, f x) - ∑ x ∈ E, f x| ^ k ≤
      ((D \ E).card : ℝ) ^ (k - 1) * ∑ x : ↥(D \ E), (movePair h x).medianCost f ^ k := by
  rw [sum_sub_eq_moves h]
  refine (Real.abs_sum_pow_le_card _ _ hk).trans_eq ?_
  simp only [card_univ, Fintype.card_coe, movePair, medianCost_pair]

end ManyBody
