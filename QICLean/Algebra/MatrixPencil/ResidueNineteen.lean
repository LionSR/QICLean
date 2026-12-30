/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.ModularCycles
import Mathlib.Tactic.Ring

/-!
# A transposition and a fixed-point-free action at nineteen

The fifteenth iterate moves at most two of the roots, since
its displacement vanishes away from the roots of a quadratic.
A nonzero polynomial of degree below twenty witnesses that
some root moves. The first iterate moves every root.
-/

@[expose] public section

open Polynomial Polynomial.NatHorner Equiv

namespace MatrixPencil

/-- Coefficients of the scaled eliminant relation in characteristic nineteen. -/
def residue19 : List ℕ := [8, 12, 0, 17, 12, 16, 15, 17, 6, 17, 1, 2, 18, 2, 8, 18, 2, 18, 4, 10]

private local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private def middle19 : List ℕ :=
  [9, 17, 10, 17, 15, 1, 0, 3, 7, 9, 7, 7, 16, 11, 16, 8, 6, 1, 5, 12]

private theorem half19 : variablePower 19 residue19 15 = middle19 := by decide +kernel

private theorem return19 : variablePower 19 residue19 30 = variableVector residue19 := by
  change (frobeniusStep 19 residue19)^[15 + 15] (variableVector residue19) = _
  rw [Function.iterate_add_apply, show (frobeniusStep 19 residue19)^[15]
    (variableVector residue19) = middle19 from half19]
  decide +kernel

private theorem displacement :
    residueProduct 19 residue19 middle19 [18, 16, 1] =
      residueProduct 19 residue19 (variableVector residue19) [18, 16, 1] := by
  decide +kernel

variable {k : Type*} [Field k] [CharP k 19]

/-- The thirtieth iterate proves separability of this reduction. -/
theorem separable_residue19 : (relation residue19 : k[X]).Separable :=
  separable_relation_of_return 19 (by decide) (by decide) return19

/-- The displacement of the fifteenth iterate is supported on the roots of
`X² + 16 X + 18`. -/
theorem quadratic_residue19 {z : k} (he : (relation residue19).eval z = 0) :
    (z ^ 2 + 16 * z + 18) * (z ^ (19 ^ 15 : ℕ) - z) = 0 := by
  have h := annihilate_displacement 19 (by decide) half19 (by decide) displacement he
  convert h using 2
  simp [value]
  ring

/-- No root is fixed by Frobenius. The check only evaluates nineteen elements
of the prime field. -/
theorem no_fixed_residue19 {ι : Type*} {r : ι → k}
    (he : ∀ i, (relation residue19).eval (r i) = 0)
    {π : Perm ι} (hπ : ∀ i, r (π i) = r i ^ 19) : ∀ i, π i ≠ i := by
  have hn : ∀ x : ZMod 19, x ^ residue19.length ≠ value x residue19 := by decide +kernel
  refine RootAction.fixedPointFree_of_no_prime_root (relation residue19) ?_ hπ ?_
  · exact fun x hx => hn x ((eval_relation_eq_zero _ _).mp hx)
  · intro i
    rw [map_relation]
    exact he i

/-- The fifteenth power of Frobenius acts by a transposition. -/
theorem swap_residue19 {ι : Type*} [Fintype ι] [DecidableEq ι] (hc : Fintype.card ι = 20)
    {r : ι → k} (hr : Function.Injective r) (he : ∀ i, (relation residue19).eval (r i) = 0)
    {π : Perm ι} (hπ : ∀ i, r (π i) = r i ^ 19) : (π ^ 15).IsSwap := by
  have hn : π ^ 15 ≠ 1 := by
    refine ne_one_of_constant hr he hπ hc (by decide) half19 (by decide) ?_
    change (9 : ℕ) + (0 : k) * _ ≠ 0
    rw [zero_mul, add_zero, Ne, CharP.cast_eq_zero_iff k 19]
    decide
  apply swap_of_displacement hr hn 16 18
  intro i
  rw [RootAction.perm_pow_apply hπ]
  simpa using quadratic_residue19 (he i)

end MatrixPencil
