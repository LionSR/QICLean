/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.ModularIdentities
public import QICLean.Algebra.Polynomial.RootCycles

/-!
# A cycle of length nineteen at the prime thirteen

The twentieth-degree polynomial satisfies the nineteenth
Frobenius return. The first Frobenius cannot be the identity
on twenty distinct elements of a field of characteristic thirteen.
-/

@[expose] public section

open Polynomial Polynomial.NatHorner Equiv

namespace MatrixPencil

/-- Coefficients of the relation for the scaled eliminant in characteristic thirteen. -/
def residue13 : List ℕ := [5, 5, 7, 4, 1, 2, 10, 9, 6, 2, 7, 10, 10, 3, 9, 7, 2, 6, 12, 4]

private local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem return13 :
    variablePower 13 residue13 19 = 0 :: 1 :: List.replicate (residue13.length - 2) 0 := by
  decide +kernel

variable {k : Type*} [Field k] [CharP k 13]

/-- The reduction is squarefree over every extension of the prime field. -/
theorem separable_residue13 : (relation residue13 : k[X]).Separable :=
  separable_relation_of_return 13 (by decide) (by decide) return13

/-- Each root returns after nineteen iterations of Frobenius. -/
theorem pow_residue13 {z : k} (hz : (relation residue13).eval z = 0) :
    z ^ (13 ^ 19 : ℕ) = z := by
  rw [← value_variablePower 13 ((eval_relation_eq_zero _ _).mp hz) (by decide) 19, return13]
  simp [value, value_replicate_zero]

/-- A reduction of twenty distinct roots in characteristic thirteen
exhibits a nineteen-cycle. -/
theorem cycle_residue13 {ι : Type*} [Fintype ι] [DecidableEq ι] (hc : Fintype.card ι = 20)
    {r : ι → k} (hr : Function.Injective r) (he : ∀ i, (relation residue13).eval (r i) = 0)
    {π : Perm ι} (hπ : ∀ i, r (π i) = r i ^ 13) :
    π.IsCycle ∧ π.supportFinset.card = 19 :=
  RootAction.isCycle_of_return hr (by decide) (by rw [hc]; decide) hπ (by decide)
    (by rw [hc]; decide) fun i => pow_residue13 (he i)

end MatrixPencil
