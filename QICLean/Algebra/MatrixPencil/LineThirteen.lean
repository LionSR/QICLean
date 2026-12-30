/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.ModularCycles
import Mathlib.Tactic.Ring

/-!
# A long cycle and a transposition modulo thirteen

Two powers of the same element yield the required permutations.
A return at twenty-six gives the order bound and a quadratic
annihilator restricts the displacement at thirteen.
-/

@[expose] public section

open Polynomial Polynomial.NatHorner Equiv

namespace MatrixPencil.Line

/-- The power relation of the scaled degree-sixteen equation modulo thirteen. -/
def residue13 : List ℕ := [10, 5, 6, 5, 2, 1, 12, 2, 4, 0, 9, 4, 2, 7, 12, 12]

private local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private def second : List ℕ := [2, 10, 3, 8, 0, 10, 9, 7, 4, 10, 6, 1, 7, 8, 8, 6]

private def middle : List ℕ := [9, 4, 8, 5, 12, 1, 4, 11, 7, 1, 5, 2, 8, 1, 11, 1]

private theorem second_eq : variablePower 13 residue13 2 = second := by decide +kernel

private theorem middle_eq : variablePower 13 residue13 13 = middle := by decide +kernel

private theorem return13 : variablePower 13 residue13 26 = variableVector residue13 := by
  change (frobeniusStep 13 residue13)^[13 + 13] (variableVector residue13) = _
  rw [Function.iterate_add_apply, show (frobeniusStep 13 residue13)^[13]
    (variableVector residue13) = middle from middle_eq]
  decide +kernel

private theorem annihilator :
    residueProduct 13 residue13 middle [9, 4, 1] =
      residueProduct 13 residue13 (variableVector residue13) [9, 4, 1] := by
  decide +kernel

variable {k ι : Type*} [Field k] [CharP k 13] [Fintype ι] [DecidableEq ι]
  {r : ι → k} {π : Perm ι}

/-- The monic equation is separable in characteristic thirteen. -/
theorem separable_residue13 : (relation residue13 : k[X]).Separable :=
  separable_relation_of_return 13 (by decide) (by decide) return13

omit [DecidableEq ι] in
/-- The square of Frobenius is a single thirteen-cycle. -/
theorem cycle_residue13 (hc : Fintype.card ι = 16) (hr : Function.Injective r)
    (he : ∀ i, (relation residue13).eval (r i) = 0)
    (hπ : ∀ i, r (π i) = r i ^ 13) : (π ^ 2).IsCycle ∧ orderOf (π ^ 2) = 13 := by
  have hn : π ^ 2 ≠ 1 := by
    refine ne_one_of_constant hr he hπ hc (by decide) second_eq (by decide) ?_
    change (2 : ℕ) + (0 : k) * _ ≠ 0
    rw [zero_mul, add_zero, Ne, CharP.cast_eq_zero_iff k 13]
    decide
  have hret : (π ^ 2) ^ 13 = 1 := by
    rw [← pow_mul]
    exact return_pow hr he hπ (by decide) return13
  have ho := ((show Nat.Prime 13 by decide).eq_one_or_self_of_dvd _
    (orderOf_dvd_of_pow_eq_one hret)).resolve_left (by simpa using hn)
  exact ⟨Perm.isCycle_of_prime_order' (by rw [ho]; decide) (by rw [hc, ho]; decide), ho⟩

/-- Frobenius to the thirteenth power swaps two distinct roots and fixes the rest. -/
theorem swap_residue13 (hc : Fintype.card ι = 16) (hr : Function.Injective r)
    (he : ∀ i, (relation residue13).eval (r i) = 0)
    (hπ : ∀ i, r (π i) = r i ^ 13) : (π ^ 13).IsSwap := by
  have hn : π ^ 13 ≠ 1 := by
    refine ne_one_of_constant hr he hπ hc (by decide) middle_eq (by decide) ?_
    change (9 : ℕ) + (0 : k) * _ ≠ 0
    rw [zero_mul, add_zero, Ne, CharP.cast_eq_zero_iff k 13]
    decide
  apply swap_of_displacement hr hn 4 9
  intro i
  have h := annihilate_displacement 13 (by decide) middle_eq (by decide) annihilator (he i)
  rw [RootAction.perm_pow_apply hπ]
  convert h using 2
  simp [value]
  ring

end MatrixPencil.Line
