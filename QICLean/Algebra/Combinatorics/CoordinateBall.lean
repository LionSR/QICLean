/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.IntegerLattice
public import QICLean.Algebra.Combinatorics.AxesCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Coordinate subspaces of lattice balls

An integral displacement encodes a point relative to a fixed centre.
Discarding all known zero entries leaves an injective encoding.
-/

@[expose] public section

open Finset

namespace IntegerLattice

variable {d r : ℕ} {V : Type*} {X : Fin d → Type*} [∀ i, DecidableEq (X i)]
  {f : V → ∀ i, X i} {x : V} {z : V → Fin d → ℤ}

theorem card_differingAxes_le {x y : V} {a : Fin d → ℤ}
    (hz : ∀ i, a i = 0 ↔ f x i = f y i) :
    (differingAxes f x y).card ≤ length a := by
  rw [card_eq_sum_ones, differingAxes, sum_filter, length]
  refine sum_le_sum fun i _ ↦ ?_
  split
  · rename_i h
    have : a i ≠ 0 := mt (hz i).mp h
    omega
  exact Nat.zero_le _

private noncomputable def restrictAxes (A : Finset (Fin d)) (a : Fin d → ℤ) (j : Fin A.card) : ℤ :=
  a (A.equivFin.symm j)

private theorem length_restrictAxes_le (A : Finset (Fin d)) (a : Fin d → ℤ) :
    length (restrictAxes A a) ≤ length a := by
  unfold length restrictAxes
  rw [Equiv.sum_comp A.equivFin.symm (fun i ↦ (a i.val).natAbs)]
  change (∑ i ∈ A.attach, (a i.val).natAbs) ≤ _
  rw [sum_attach A (fun i ↦ (a i).natAbs)]
  exact sum_le_sum_of_subset (subset_univ A)

theorem card_axesPatch_le {W : Finset V} (hz : ∀ y i, z y i = 0 ↔ f x i = f y i)
    (hi : Function.Injective z) (hl : ∀ y ∈ W, length (z y) ≤ r)
    (A : Finset (Fin d)) :
    (axesPatch f W x A).card ≤ Nat.delannoy A.card r := by
  have h0 (y : V) (hy : y ∈ axesPatch f W x A) {i : Fin d} (hi : i ∉ A) : z y i = 0 := by
    rw [hz]
    exact by_contra fun hn ↦ hi (((mem_axesPatch f).mp hy).2 ((mem_differingAxes f).mpr hn))
  rw [← card_ball]
  refine card_le_card_of_injOn (fun y ↦ restrictAxes A (z y)) (fun y hy ↦ mem_ball.mpr
    ((length_restrictAxes_le _ _).trans (hl y ((mem_axesPatch f).mp hy).1))) ?_
  intro y hy u hu he
  apply hi
  ext i
  by_cases ha : i ∈ A
  · simpa [restrictAxes] using congrFun he (A.equivFin ⟨i, ha⟩)
  exact (h0 y hy ha).trans (h0 u hu ha).symm

end IntegerLattice
