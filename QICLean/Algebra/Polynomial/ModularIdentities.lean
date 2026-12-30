/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.ModularFrobenius
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.AdjoinRoot

/-!
# Polynomial consequences of a modular Horner calculation

A verified Frobenius return in the quotient algebra proves
separability without computing a derivative Bézout certificate.
-/

@[expose] public section

namespace Polynomial.NatHorner

open Polynomial

variable {R : Type*} [CommRing R]

/-- The monic polynomial whose roots satisfy the prescribed power relation. -/
noncomputable def relation (h : List ℕ) : R[X] := X ^ h.length - value X h

/-- The polynomial represented by a coefficient list has degree below its length. -/
theorem degree_value_lt (h : List ℕ) :
    (value (X : R[X]) h).degree < (h.length : WithBot ℕ) := by
  induction h with
  | nil => simp [value]
  | cons a t ih =>
    rw [value, List.length_cons, Nat.cast_succ]
    apply (degree_add_le _ _).trans_lt
    refine max_lt ?_ ((degree_mul_le _ _).trans_lt ?_)
    · exact (degree_natCast_le a).trans_lt (by exact_mod_cast Nat.succ_pos t.length)
    · apply lt_of_le_of_lt (add_le_add_left degree_X_le _)
      rw [add_comm _ (degree _)]
      exact WithBot.add_lt_add_right (by simp) ih

/-- Evaluating the power-basis polynomial commutes with the list interpretation. -/
theorem eval_value_X (h : List ℕ) (x : R) : (value (X : R[X]) h).eval x = value x h :=
  (map_value (evalRingHom x) X h).trans (congrArg (fun y => value y h) eval_X)

/-- A root of the monic relation gives the shift identity used in the algorithm. -/
theorem eval_relation_eq_zero (h : List ℕ) (x : R) :
    (relation h).eval x = 0 ↔ x ^ h.length = value x h := by
  rw [relation, eval_sub, eval_pow, eval_X, eval_value_X, sub_eq_zero]

/-- Ring homomorphisms preserve the defining polynomial. -/
theorem map_relation {S : Type*} [CommRing S] (φ : R →+* S) (h : List ℕ) :
    (relation h).map φ = (relation h : S[X]) := by
  rw [relation, Polynomial.map_sub, Polynomial.map_pow, map_X, relation]
  congr 1
  exact (map_value (mapRingHom φ) X h).trans (congrArg (fun y => value y h) (map_X φ))

variable {k : Type*} [Field k]

/-- A Frobenius return at the class of the variable proves divisibility
by the polynomial that vanishes on the finite field of order `p^n`. -/
theorem relation_dvd_of_return (p : ℕ) [Fact p.Prime] [CharP k p]
    {h : List ℕ} (hd : 2 ≤ h.length) {n : ℕ}
    (hr : variablePower p h n = 0 :: 1 :: List.replicate (h.length - 2) 0) :
    (relation h : k[X]) ∣ X ^ (p ^ n) - X := by
  let f := (relation h : k[X])
  have hf : f.degree ≠ 0 := by
    change (X ^ h.length - value (X : k[X]) h).degree ≠ 0
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_value_lt h),
      degree_X_pow]
    exact_mod_cast (show h.length ≠ 0 by omega)
  let := AdjoinRoot.nontrivial f hf
  let : CharP (AdjoinRoot f) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  let z := AdjoinRoot.root f
  have hz : z ^ h.length = value z h := by
    have he : AdjoinRoot.mk f (X ^ h.length - value X h) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_pow, map_value, AdjoinRoot.mk_X, sub_eq_zero] at he
    exact he
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]
  change z ^ (p ^ n) = z
  rw [← value_variablePower p hz hd n, hr]
  simp [value, value_replicate_zero]

/-- The derivative of `X^(p^n)-X` is minus one for positive `n`. -/
theorem separable_relation_of_return (p : ℕ) [Fact p.Prime] [CharP k p]
    {h : List ℕ} (hd : 2 ≤ h.length) {n : ℕ} (hn : n ≠ 0)
    (hr : variablePower p h n = 0 :: 1 :: List.replicate (h.length - 2) 0) :
    (relation h : k[X]).Separable := by
  apply Separable.of_dvd _ (relation_dvd_of_return p hd hr)
  simpa only [map_one, map_neg, map_zero, add_zero, neg_mul, one_mul, sub_eq_add_neg] using
    separable_C_mul_X_pow_add_C_mul_X_add_C' p (p ^ n) (1 : k) (-1) 0
      (dvd_pow_self p hn) isUnit_one.neg

end Polynomial.NatHorner
