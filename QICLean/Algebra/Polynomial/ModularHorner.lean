/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-!
# Fixed-width Horner reduction in prime characteristic

Coefficients are natural numbers, constant term first. A list `h`
of length `d` represents the relation `z^d = h(z)`. Multiplication by
the variable takes a single vector update. All computations reduce
in the kernel, with correctness stated at an arbitrary root.
-/

@[expose] public section

namespace Polynomial.NatHorner

/-- Evaluation with constant coefficient first, allowing trailing zeros. -/
def value {R : Type*} [CommSemiring R] (z : R) : List ℕ → R
  | [] => 0
  | a :: t => a + z * value z t

/-- Add a multiple of the first coefficient vector to the second.
Entries touched by the update are reduced modulo `p`. -/
def addMultiple (p b : ℕ) : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, [] => b * x % p :: addMultiple p b xs []
  | x :: xs, y :: ys => (b * x + y) % p :: addMultiple p b xs ys

/-- Multiplication by the variable in the given power basis. -/
def shift (p : ℕ) (h v : List ℕ) : List ℕ :=
  addMultiple p (v.getLast?.getD 0) h (0 :: v.dropLast)

variable {R : Type*} [CommSemiring R] {p : ℕ} {z : R} {h v : List ℕ}

/-- Evaluation commutes with homomorphisms. -/
theorem map_value {S : Type*} [CommSemiring S] (φ : R →+* S) (z : R) (v : List ℕ) :
    φ (value z v) = value (φ z) v := by
  induction v with
  | nil => simp [value]
  | cons a t ih => rw [value, value, map_add, map_mul, map_natCast, ih]

/-- Splitting off a high-degree block. -/
theorem value_append (z : R) (v w : List ℕ) :
    value z (v ++ w) = value z v + z ^ v.length * value z w := by
  induction v with
  | nil => simp [value]
  | cons a t ih =>
    rw [List.cons_append, value, ih, value, List.length_cons, pow_succ]
    ring

/-- Values do not change on adding trailing zeros. -/
theorem value_replicate_zero (z : R) (n : ℕ) : value z (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, ih]

/-- The width of an update is the larger of the two input widths. -/
theorem length_addMultiple (p b : ℕ) (u v : List ℕ) :
    (addMultiple p b u v).length = max u.length v.length := by
  induction u generalizing v with
  | nil => simp [addMultiple]
  | cons a u ih =>
    cases v <;> simp only [addMultiple, List.length_cons, List.length_nil, ih] <;> omega

/-- Every shift preserves the width of the power basis. -/
theorem length_shift (p : ℕ) (h₀ : 0 < h.length) (hv : v.length = h.length) :
    (shift p h v).length = h.length := by
  rw [shift, length_addMultiple, List.length_cons, List.length_dropLast]
  omega

/-- Correctness of the vector update in characteristic `p`. -/
theorem value_addMultiple (p : ℕ) [CharP R p] (z : R) (b : ℕ) (u v : List ℕ) :
    value z (addMultiple p b u v) = b * value z u + value z v := by
  induction u generalizing v with
  | nil => simp [addMultiple, value]
  | cons a u ih =>
    cases v with
    | nil =>
      simp only [addMultiple, value, ← CharP.cast_eq_mod R p, Nat.cast_mul, ih]
      ring
    | cons c v =>
      rw [addMultiple, value, ← CharP.cast_eq_mod, Nat.cast_add, Nat.cast_mul, ih, value, value]
      ring

/-- Correctness of a shift, using only the single defining relation at the root. -/
theorem value_shift (p : ℕ) [CharP R p] (hz : z ^ h.length = value z h)
    (h₀ : 0 < h.length) (hv : v.length = h.length) :
    value z (shift p h v) = z * value z v := by
  have hn : v ≠ [] := by intro he; simp [he] at hv; omega
  have hs := value_append z v.dropLast [v.getLast hn]
  rw [List.dropLast_append_getLast hn, List.length_dropLast, hv] at hs
  rw [shift, value_addMultiple, List.getLast?_eq_some_getLast hn, Option.getD_some,
    value, Nat.cast_zero, zero_add, hs, ← hz]
  rw [show value z [v.getLast hn] = v.getLast hn by simp [value], mul_add, ← mul_assoc,
    ← pow_succ', Nat.sub_add_cancel h₀]
  ring

/-- Any number of shifts represents multiplication by the corresponding power. -/
theorem iterate_shift (p : ℕ) [CharP R p] (hz : z ^ h.length = value z h)
    (h₀ : 0 < h.length) (hv : v.length = h.length) (n : ℕ) :
    ((shift p h)^[n] v).length = h.length ∧
      value z ((shift p h)^[n] v) = z ^ n * value z v := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨length_shift p h₀ ih.1, by rw [value_shift p hz h₀ ih.1, ih.2, pow_succ', mul_assoc]⟩

end Polynomial.NatHorner
