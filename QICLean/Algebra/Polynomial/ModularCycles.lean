/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.ModularIdentities
public import QICLean.Algebra.Polynomial.RootCycles
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cycle certificates in the power basis

A nonzero constant of a reduced Frobenius power certifies a nontrivial
permutation. A quadratic annihilator of the displacement upgrades this
to a transposition. An inverse of the displacement rules out short
orbits. All tests use multiplication in fixed width.
-/

@[expose] public section

open Polynomial Equiv

namespace Polynomial.NatHorner

/-- Multiply `v` by the coefficient list in the last argument,
reducing by the power relation at every step. -/
def residueProduct (p : ℕ) (h v : List ℕ) : List ℕ → List ℕ
  | [] => List.replicate h.length 0
  | b :: t => addMultiple p b v (shift p h (residueProduct p h v t))

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {h v : List ℕ} {z : k} {n : ℕ}

/-- Correctness and width of the power-basis product. -/
theorem residueProduct_correct (p : ℕ) [CharP k p] (hz : z ^ h.length = value z h)
    (h₀ : 0 < h.length) (hv : v.length = h.length) (w : List ℕ) :
    (residueProduct p h v w).length = h.length ∧
    value z (residueProduct p h v w) = value z w * value z v := by
  induction w with
  | nil => simp [residueProduct, value_replicate_zero, value]
  | cons b t ih =>
    rw [residueProduct]
    refine ⟨by rw [length_addMultiple, hv, length_shift p h₀ ih.1, max_self], ?_⟩
    rw [value_addMultiple, value_shift p hz h₀ ih.1, ih.2, value]
    ring

/-- The standard coordinate vector of the indeterminate. -/
def variableVector (h : List ℕ) : List ℕ := 0 :: 1 :: List.replicate (h.length - 2) 0

/-- A modular return implies the corresponding power is the identity. -/
theorem return_pow {ι : Type*} {π : Perm ι} {r : ι → k}
    (hr : Function.Injective r) (he : ∀ i, (relation h).eval (r i) = 0)
    (hπ : ∀ i, r (π i) = r i ^ p) (hd : 2 ≤ h.length)
    (hret : variablePower p h n = variableVector h) : π ^ n = 1 := by
  apply Perm.ext
  intro i
  apply hr
  rw [RootAction.perm_pow_apply hπ, ← value_variablePower p
    ((eval_relation_eq_zero _ _).mp (he i)) hd, hret]
  simp [variableVector, value, value_replicate_zero]

/-- Nontrivial motion from the reduced constant term, avoiding evaluation
on any of the roots in the splitting field. -/
theorem ne_one_of_constant {ι : Type*} [Fintype ι] {π : Perm ι} {r : ι → k}
    (hr : Function.Injective r) (he : ∀ i, (relation h).eval (r i) = 0)
    (hπ : ∀ i, r (π i) = r i ^ p) (hc : Fintype.card ι = h.length)
    (hd : 2 ≤ h.length) (hw : variablePower p h n = v)
    (hv : v.length = h.length) (hn : value (0 : k) v ≠ 0) : π ^ n ≠ 1 := by
  have hn' : value (X : k[X]) v - X ≠ 0 := by
    intro e
    have he' := congrArg (eval (0 : k)) e
    rw [eval_sub, eval_value_X, eval_X, eval_zero, sub_zero] at he'
    exact hn he'
  apply RootAction.ne_one_of_displacement hr _ hn'
  · rw [hc]
    apply (natDegree_lt_iff_degree_lt hn').mpr
    apply (degree_sub_le _ _).trans_lt
    rw [← hv]
    exact max_lt (degree_value_lt v)
      (by rw [degree_X, hv]; exact_mod_cast (show 1 < h.length from hd))
  · intro i
    rw [eval_sub, eval_value_X, eval_X, ← hw, RootAction.perm_pow_apply hπ,
      value_variablePower p ((eval_relation_eq_zero _ _).mp (he i)) hd]

/-- Turn a modular annihilator into a pointwise displacement equation. -/
theorem annihilate_displacement (p : ℕ) [Fact p.Prime] [CharP k p]
    (hd : 2 ≤ h.length) (hw : variablePower p h n = v)
    (hv : v.length = h.length) {w : List ℕ}
    (ha : residueProduct p h v w = residueProduct p h (variableVector h) w)
    (he : (relation h).eval z = 0) :
    value z w * (z ^ (p ^ n) - z) = 0 := by
  have hz := (eval_relation_eq_zero _ _).mp he
  have h₀ : 0 < h.length := by omega
  have hs : (variableVector h).length = h.length := by
    simp only [variableVector, List.length_cons, List.length_replicate]
    omega
  rw [mul_sub, sub_eq_zero, ← value_variablePower p hz hd, hw,
    ← (residueProduct_correct p hz h₀ hv w).2, ha,
    (residueProduct_correct p hz h₀ hs w).2]
  simp [variableVector, value, value_replicate_zero]

/-- An inverse certificate rules out roots fixed by a given iterate.
The identity only needs to be checked once in the quotient algebra. -/
theorem pow_ne_of_inverse (p : ℕ) [Fact p.Prime] [CharP k p]
    (hd : 2 ≤ h.length) {w : List ℕ}
    (ha : residueProduct p h (variablePower p h n) w =
      addMultiple p 1 (1 :: List.replicate (h.length - 1) 0)
        (residueProduct p h (variableVector h) w))
    (he : (relation h).eval z = 0) : z ^ (p ^ n) ≠ z := by
  have hz := (eval_relation_eq_zero _ _).mp he
  have h₀ : 0 < h.length := by omega
  have hs : (variableVector h).length = h.length := by
    simp only [variableVector, List.length_cons, List.length_replicate]
    omega
  have hv : (variablePower p h n).length = h.length := (frobeniusStep_iterate p hz h₀ hs n).1
  have hm := congrArg (value z) ha
  rw [(residueProduct_correct p hz h₀ hv w).2, value_variablePower p hz hd,
    value_addMultiple, (residueProduct_correct p hz h₀ hs w).2] at hm
  intro e
  simp [variableVector, value, value_replicate_zero, e] at hm

/-- A quadratic with leading coefficient one detecting all moved
points suffices once nontriviality has been proved. -/
theorem swap_of_displacement {ι : Type*} [Finite ι] [DecidableEq ι]
    {π : Perm ι} {r : ι → k} (hr : Function.Injective r)
    (hn : π ≠ 1) (a b : k)
    (he : ∀ i, (r i ^ 2 + a * r i + b) * (r (π i) - r i) = 0) : π.IsSwap := by
  let q := X ^ 2 + C a * X + C b
  have hd : q.natDegree = 2 := by
    simpa only [q, map_one, one_mul] using natDegree_quadratic (b := a) (c := b) one_ne_zero
  apply RootAction.isSwap_of_quadratic hr hn q
    (by intro hz; rw [hz, natDegree_zero] at hd; contradiction) hd.le
  intro i
  simpa [q] using he i

end Polynomial.NatHorner
