/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.ModularHorner
public import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.Ring

/-!
# Frobenius matrix on a power basis

Column `j` is computed by shifting the previous column `p` times.
The same matrix computes all subsequent powers of Frobenius. The
proof works in any commutative semiring of prime characteristic and
requires no irreducibility of the defining polynomial.
-/

@[expose] public section

namespace Polynomial.NatHorner

/-- Matrix times column vector with all entries in modular arithmetic. -/
def combine (p : ℕ) : List ℕ → List (List ℕ) → List ℕ
  | [], _ => []
  | _, [] => []
  | x :: xs, v :: vs => addMultiple p x v (combine p xs vs)

/-- Images of successive powers, starting with coefficient vector `w`. -/
def columns (p : ℕ) (h w : List ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | n + 1 => w :: columns p h ((shift p h)^[p] w) n

/-- The images of the first `h.length` powers of the variable under Frobenius. -/
def frobeniusColumns (p : ℕ) (h : List ℕ) : List (List ℕ) :=
  columns p h (1 :: List.replicate (h.length - 1) 0) h.length

/-- Apply the precomputed Frobenius matrix once. -/
def frobeniusStep (p : ℕ) (h v : List ℕ) : List ℕ :=
  combine p v (frobeniusColumns p h)

/-- Coefficients representing `z^(p^n)` at roots of the relation given by `h`. -/
def variablePower (p : ℕ) (h : List ℕ) (n : ℕ) : List ℕ :=
  (frobeniusStep p h)^[n] (0 :: 1 :: List.replicate (h.length - 2) 0)

variable {R : Type*} [CommSemiring R] {p : ℕ} {z : R} {h v w : List ℕ}

private theorem columns_correct (p : ℕ) [CharP R p] (hz : z ^ h.length = value z h)
    (h₀ : 0 < h.length) (hw : w.length = h.length) (v : List ℕ) :
    (combine p v (columns p h w v.length)).length = (if v = [] then 0 else h.length) ∧
      value z (combine p v (columns p h w v.length)) = value z w * value (z ^ p) v := by
  induction v generalizing w with
  | nil => simp [combine, value]
  | cons a t ih =>
    rw [List.length_cons, columns, combine]
    obtain ⟨hl, he⟩ := iterate_shift p hz h₀ hw p
    obtain ⟨ht, hi⟩ := ih hl
    constructor
    · rw [length_addMultiple, ht, hw, ite_eq_right (List.cons_ne_nil _ _)]
      split <;> simp
    · rw [value_addMultiple, hi, he, value]
      ring

/-- One application represents the `p`th power and stays in the chosen basis. -/
theorem frobeniusStep_correct (p : ℕ) [Fact p.Prime] [CharP R p]
    (hz : z ^ h.length = value z h) (h₀ : 0 < h.length) (hv : v.length = h.length) :
    (frobeniusStep p h v).length = h.length ∧
      value z (frobeniusStep p h v) = value z v ^ p := by
  have hn : v ≠ [] := by intro he; simp [he] at hv; omega
  have hs := columns_correct p hz h₀
    (w := 1 :: List.replicate (h.length - 1) 0)
    (by rw [List.length_cons, List.length_replicate]; omega) v
  rw [hv, ite_eq_right hn, value, value_replicate_zero, mul_zero, add_zero, Nat.cast_one,
    one_mul, ← frobenius_def, ← map_value, frobenius_def] at hs
  exact hs

/-- Each iteration raises the original argument to one further Frobenius power. -/
theorem frobeniusStep_iterate (p : ℕ) [Fact p.Prime] [CharP R p]
    (hz : z ^ h.length = value z h) (h₀ : 0 < h.length) (hv : v.length = h.length) (n : ℕ) :
    ((frobeniusStep p h)^[n] v).length = h.length ∧
      value z ((frobeniusStep p h)^[n] v) = value z v ^ (p ^ n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hl, hs⟩ := frobeniusStep_correct p hz h₀ ih.1
    exact ⟨hl, by rw [hs, ih.2, ← pow_mul, pow_succ]⟩

/-- A kernel computation of `variablePower` proves the corresponding power identity
in every extension of the prime field. -/
theorem value_variablePower (p : ℕ) [Fact p.Prime] [CharP R p]
    (hz : z ^ h.length = value z h) (hd : 2 ≤ h.length) (n : ℕ) :
    value z (variablePower p h n) = z ^ (p ^ n) := by
  have ht := frobeniusStep_iterate p hz (by omega)
    (v := 0 :: 1 :: List.replicate (h.length - 2) 0)
    (by simp only [List.length_cons, List.length_replicate]; omega) n
  simpa only [variablePower, value, Nat.cast_zero, Nat.cast_one, value_replicate_zero,
    mul_zero, add_zero, mul_one, zero_add] using ht.2

end Polynomial.NatHorner
