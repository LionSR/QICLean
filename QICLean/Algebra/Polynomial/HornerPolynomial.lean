/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.ModularIdentities
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Integer polynomial lists and good reductions

One integer coefficient list describes the object over the integers,
its image in any field and its power-basis relation in prime characteristic.
-/

@[expose] public section

namespace Polynomial.IntHorner

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Evaluate integer coefficients in increasing degree order. -/
def value (z : R) : List ℤ → R
  | [] => 0
  | a :: t => a + z * value z t

/-- Homomorphisms commute with integer Horner evaluation. -/
theorem map_value (φ : R →+* S) (z : R) (v : List ℤ) :
    φ (value z v) = value (φ z) v := by
  induction v with
  | nil => simp [value]
  | cons a t ih => rw [value, value, map_add, map_mul, map_intCast, ih]

/-- Evaluation on the indeterminate recovers the standard polynomial. -/
theorem eval_value_X (v : List ℤ) (z : R) : (value (X : R[X]) v).eval z = value z v :=
  (map_value (evalRingHom z) X v).trans (congrArg (fun y => value y v) eval_X)

/-- Change the ground ring of a polynomial presented by an integer list. -/
theorem map_value_X (φ : R →+* S) (v : List ℤ) :
    (value X v).map φ = value (X : S[X]) v :=
  (map_value (mapRingHom φ) X v).trans (congrArg (fun y => value y v) (map_X φ))

/-- The degree is strictly less than the length, even with leading zeros. -/
theorem degree_value_lt (v : List ℤ) :
    (value (X : R[X]) v).degree < (v.length : WithBot ℕ) := by
  induction v with
  | nil => simp [value]
  | cons a t ih =>
    rw [value, List.length_cons, Nat.cast_succ]
    apply (degree_add_le _ _).trans_lt
    refine max_lt ?_ ((degree_mul_le _ _).trans_lt ?_)
    · exact (degree_intCast_le a).trans_lt (by exact_mod_cast Nat.succ_pos t.length)
    · apply lt_of_le_of_lt (add_le_add_left degree_X_le _)
      rw [add_comm _ (degree _)]
      exact WithBot.add_lt_add_right (by simp) ih

/-- Reduction of each coefficient to its standard nonnegative representative. -/
def residues (p : ℕ) [NeZero p] (v : List ℤ) : List ℕ :=
  v.map fun a => (a : ZMod p).val

/-- The reduction preserves the length including zeros. -/
theorem length_residues (p : ℕ) [NeZero p] (v : List ℤ) : (residues p v).length = v.length := by
  simp [residues]

/-- The natural and integer coefficient representations agree at every point
in every algebra of characteristic `p`. -/
theorem value_residues (p : ℕ) [NeZero p] [CharP R p] (z : R) (v : List ℤ) :
    NatHorner.value z (residues p v) = value z v := by
  induction v with
  | nil => rfl
  | cons a t ih =>
    have he : ((a : ZMod p).val : R) = a := by
      have h := congrArg (ZMod.castHom dvd_rfl R) (ZMod.natCast_zmod_val (a : ZMod p))
      rwa [map_natCast, map_intCast] at h
    change NatHorner.value z ((a : ZMod p).val :: residues p t) = _
    rw [NatHorner.value, he, ih, value]

end Polynomial.IntHorner
