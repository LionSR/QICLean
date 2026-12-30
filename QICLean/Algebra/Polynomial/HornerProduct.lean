/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.HornerPolynomial
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Integer Horner arithmetic for polynomial and bilinear identities

The algorithms use coefficient lists without removing trailing
zeros. This preserves the width for a fixed degree bound and
avoids division in the kernel.
-/

@[expose] public section

namespace Polynomial.IntHorner

/-- Coefficientwise addition with zero padding. -/
def plus : List ℤ → List ℤ → List ℤ
  | [], t => t
  | a :: s, [] => a :: s
  | a :: s, b :: t => (a + b) :: plus s t

/-- Scalar multiple of a list of coefficients. -/
def times (a : ℤ) (u : List ℤ) : List ℤ := u.map fun b => a * b

/-- Ordinary convolution in increasing degree order. -/
def product : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: s, t => plus (times a t) (0 :: product s t)

/-- Finite sum of coefficient vectors. -/
def total {n : ℕ} (f : Fin n → List ℤ) : List ℤ := (List.ofFn f).foldr plus []

variable {R : Type*} [CommRing R] (z : R)

/-- Evaluation is additive. -/
theorem value_plus (s t : List ℤ) : value z (plus s t) = value z s + value z t := by
  induction s generalizing t with
  | nil => simp [plus, value]
  | cons a s ih =>
    cases t with
    | nil => simp [plus, value]
    | cons b t =>
      rw [plus, value, Int.cast_add, ih, value, value]
      ring

/-- Integer multiples evaluate to scalar multiples. -/
theorem value_times (a : ℤ) (t : List ℤ) : value z (times a t) = a * value z t := by
  unfold times
  induction t with
  | nil => simp [value]
  | cons b t ih =>
    rw [List.map_cons, value, Int.cast_mul, ih, value]
    ring

/-- Evaluation sends convolution to multiplication. -/
theorem value_product (s t : List ℤ) : value z (product s t) = value z s * value z t := by
  induction s with
  | nil => simp [product, value]
  | cons a s ih =>
    rw [product, value_plus, value_times, value, ih, value, Int.cast_zero]
    ring

/-- Evaluation commutes with summation over an arbitrary finite range. -/
theorem value_total {n : ℕ} (f : Fin n → List ℤ) :
    value z (total f) = ∑ i, value z (f i) := by
  unfold total
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, value_plus, ih, Fin.sum_univ_succ]

/-- Padding a list to width `n` gives the usual power-basis evaluation formula. -/
theorem value_eq_sum {n : ℕ} {v : List ℤ} (hv : v.length ≤ n) :
    value z v = ∑ i : Fin n, (v[i.val]?.getD 0 : ℤ) * z ^ i.val := by
  induction n generalizing v with
  | zero => simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hv), value]
  | succ n ih =>
    cases v with
    | nil => simp [value]
    | cons a v =>
      rw [value, ih (by simpa using hv : v.length ≤ n), Fin.sum_univ_succ, Fin.val_zero,
        pow_zero, mul_one, Finset.mul_sum]
      simp only [List.getElem?_cons_zero, Option.getD_some, Fin.val_succ, List.getElem?_cons_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring

end Polynomial.IntHorner
