/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.CouplingWeight

/-!
# Counting the usable coupling budget

A site is charged only for terms meeting it and at least one
other site. Weighted sums over arbitrary subsets can therefore
be written by exchanging two finite sums.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Finset Matrix ManyBody.GlobalMarkov

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V}
    {Φ : Interaction X S} {w : ι → ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

section Count

variable (S w)

omit [Fintype V] in
/-- Total weight of the interactions coupling one site to other sites. -/
noncomputable def siteCoupling (x : V) := ∑ i ∈ crossingTerms S {x}, w i

omit [Fintype V] in
theorem siteCoupling_eq (x : V) :
    siteCoupling S w x =
      ∑ i ∈ univ.filter (fun i ↦ x ∈ S i ∧ 2 ≤ (S i).card), w i := by
  classical
  suffices crossingTerms S {x} = univ.filter (fun i ↦ x ∈ S i ∧ 2 ≤ (S i).card) by
    rw [siteCoupling, this]
  ext i
  rw [mem_crossingTerms, mem_filter, and_iff_right (mem_univ _)]
  simp only [mem_singleton, exists_eq_right]
  refine and_congr_right fun hx ↦ ?_
  change _ ↔ 1 < (S i).card
  rw [one_lt_card]
  constructor
  · rintro ⟨y, hy, hne⟩
    exact ⟨y, hy, x, hx, hne⟩
  rintro ⟨y, hy, z, hz, hne⟩
  by_cases h : y = x
  · exact ⟨z, hz, h ▸ hne.symm⟩
  exact ⟨y, hy, h⟩

omit [Fintype V] [DecidableEq V] in
theorem siteCoupling_nonneg (hw : ∀ i, 0 ≤ w i) (x : V) : 0 ≤ siteCoupling S w x :=
  sum_nonneg fun i _ ↦ hw i

omit [Fintype V] in
/-- Double counting with an arbitrary site function. Terms with
fewer than two sites are absent on both sides. -/
theorem sum_siteCoupling (U : Finset V) (f : V → ℝ) :
    ∑ x ∈ U, siteCoupling S w x * f x =
      ∑ i ∈ univ.filter (fun i ↦ 2 ≤ (S i).card), w i * ∑ x ∈ S i ∩ U, f x := by
  classical
  have h (x : V) : siteCoupling S w x =
      ∑ i ∈ univ.filter (fun i ↦ 2 ≤ (S i).card), if x ∈ S i then w i else 0 := by
    rw [siteCoupling_eq, ← sum_filter, filter_filter]
    simp only [and_comm]
  simp_rw [h, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [inter_comm, ← filter_mem_eq_inter, sum_filter, mul_sum]
  exact sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S i <;> simp [hx]

omit [Fintype V] [DecidableEq V] in
/-- Each crossing term spends at least one site incidence. -/
theorem sum_crossingTerms_le_sum_siteCoupling (hw : ∀ i, 0 ≤ w i) (A : Finset V) :
    ∑ i ∈ crossingTerms S A, w i ≤ ∑ x ∈ A, siteCoupling S w x := by
  classical
  have he := sum_siteCoupling S w A (fun _ ↦ 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at he
  rw [he]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := crossingTerms S A) ?_
    fun i _ _ ↦ mul_nonneg (hw i) (Nat.cast_nonneg _))
  · refine sum_le_sum fun i hi ↦ le_mul_of_one_le_right (hw i) ?_
    obtain ⟨⟨x, hx, ha⟩, _⟩ := mem_crossingTerms.mp hi
    exact_mod_cast card_pos.mpr (show (S i ∩ A).Nonempty from ⟨x, mem_inter.mpr ⟨hx, ha⟩⟩)
  intro i hi
  obtain ⟨⟨x, hx, ha⟩, y, hy, hb⟩ := mem_crossingTerms.mp hi
  exact mem_filter.mpr ⟨mem_univ _, one_lt_card.mpr ⟨x, hx, y, hy, fun he ↦ hb (he ▸ ha)⟩⟩

end Count

end ManyBody
