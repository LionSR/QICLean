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

private def start19 : List ℕ := 0 :: 1 :: List.replicate (residue19.length - 2) 0

private def middle19 : List ℕ :=
  [9, 17, 10, 17, 15, 1, 0, 3, 7, 9, 7, 7, 16, 11, 16, 8, 6, 1, 5, 12]

private theorem half19 : variablePower 19 residue19 15 = middle19 := by decide +kernel

private theorem return19 : variablePower 19 residue19 30 = start19 := by
  change (frobeniusStep 19 residue19)^[15 + 15] start19 = start19
  rw [Function.iterate_add_apply, show (frobeniusStep 19 residue19)^[15] start19 =
    middle19 from half19]
  decide +kernel

private def timesQuadratic (v : List ℕ) : List ℕ :=
  let w := shift 19 residue19 v
  addMultiple 19 18 v (addMultiple 19 16 w (shift 19 residue19 w))

private theorem displacement : timesQuadratic middle19 = timesQuadratic start19 := by
  decide +kernel

variable {k : Type*} [Field k] [CharP k 19]

/-- The thirtieth iterate proves separability of this reduction. -/
theorem separable_residue19 : (relation residue19 : k[X]).Separable :=
  separable_relation_of_return 19 (by decide) (by decide) return19

private theorem value_timesQuadratic {z : k} (hz : z ^ residue19.length = value z residue19)
    {v : List ℕ} (hv : v.length = residue19.length) :
    value z (timesQuadratic v) = (z ^ 2 + 16 * z + 18) * value z v := by
  have h₀ : 0 < residue19.length := by decide
  unfold timesQuadratic
  dsimp only
  rw [value_addMultiple, value_addMultiple, value_shift 19 hz h₀ (length_shift 19 h₀ hv),
    value_shift 19 hz h₀ hv]
  push_cast
  ring

/-- The displacement of the fifteenth iterate is supported on the roots of
`X² + 16 X + 18`. -/
theorem quadratic_residue19 {z : k} (he : (relation residue19).eval z = 0) :
    (z ^ 2 + 16 * z + 18) * (z ^ (19 ^ 15 : ℕ) - z) = 0 := by
  have hz := (eval_relation_eq_zero _ _).mp he
  rw [mul_sub, sub_eq_zero, ← value_variablePower 19 hz (by decide) 15, half19,
    ← value_timesQuadratic hz (by decide : middle19.length = residue19.length),
    displacement, value_timesQuadratic hz (by decide : start19.length = residue19.length)]
  simp [start19, value, value_replicate_zero]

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

private theorem displacement_ne_zero :
    value (X : k[X]) middle19 - X ≠ 0 := by
  intro h
  have he := congrArg (eval (0 : k)) h
  rw [eval_sub, eval_value_X, eval_X, eval_zero] at he
  have hn : (9 : k) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, CharP.cast_eq_zero_iff k 19]
    decide
  apply hn
  change (9 : ℕ) + (0 : k) * _ - 0 = 0 at he
  simpa using he

private theorem displacement_degree :
    (value (X : k[X]) middle19 - X).natDegree < 20 := by
  apply (natDegree_lt_iff_degree_lt displacement_ne_zero).mpr
  apply (degree_sub_le _ _).trans_lt
  exact max_lt (degree_value_lt middle19) (by rw [degree_X]; norm_num)

/-- The fifteenth power of Frobenius acts by a transposition. -/
theorem swap_residue19 {ι : Type*} [Fintype ι] [DecidableEq ι] (hc : Fintype.card ι = 20)
    {r : ι → k} (hr : Function.Injective r) (he : ∀ i, (relation residue19).eval (r i) = 0)
    {π : Perm ι} (hπ : ∀ i, r (π i) = r i ^ 19) : (π ^ 15).IsSwap := by
  have hn : π ^ 15 ≠ 1 := by
    refine RootAction.ne_one_of_displacement hr _ displacement_ne_zero
      (by rw [hc]; exact displacement_degree) ?_
    intro i
    rw [eval_sub, eval_value_X, eval_X, ← half19, RootAction.perm_pow_apply hπ]
    rw [value_variablePower 19 ((eval_relation_eq_zero _ _).mp (he i)) (by decide)]
  have hd : (X ^ 2 + 16 * X + 18 : k[X]).natDegree = 2 := by
    simpa only [map_one, one_mul, map_ofNat] using
      natDegree_quadratic (b := (16 : k)) (c := (18 : k)) one_ne_zero
  apply RootAction.isSwap_of_quadratic hr hn (X ^ 2 + 16 * X + 18)
    (by intro hz; rw [hz, natDegree_zero] at hd; contradiction) hd.le
  intro i
  rw [RootAction.perm_pow_apply hπ]
  simpa using quadratic_residue19 (he i)

end MatrixPencil
