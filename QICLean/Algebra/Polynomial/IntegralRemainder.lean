/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.HornerProduct
import Mathlib.Tactic.Ring

/-!
# Division-free remainders for an integral equation

One step uses `d z^m = h(z)` to eliminate the highest coefficient.
A fixed number of steps costs the same predictable factor `d^k` for
all input polynomials. No field operations enter the computation.
-/

@[expose] public section

namespace Polynomial.IntHorner

/-- Shift a coefficient block up by `n` degrees. -/
def raiseBy (n : ℕ) (v : List ℤ) : List ℤ := List.replicate n 0 ++ v

/-- Reduce a vector of length `h.length + k` to width `h.length` after multiplying
by the `k`th power of the leading coefficient. -/
def reduce (d : ℤ) (h v : List ℤ) : ℕ → List ℤ
  | 0 => v
  | k + 1 => reduce d h
    (plus (times d v.dropLast) (times (v.getLast?.getD 0) (raiseBy k h))) k

/-- Addition pads the shorter vector to the length of the longer one. -/
theorem length_plus (s t : List ℤ) : (plus s t).length = max s.length t.length := by
  induction s generalizing t with
  | nil => simp [plus]
  | cons a s ih =>
    cases t <;> simp only [plus, List.length_cons, List.length_nil, ih] <;> omega

variable {R : Type*} [CommRing R] {z : R} {d : ℤ} {h v : List ℤ}

/-- Evaluation of a shifted coefficient block. -/
theorem value_raiseBy (z : R) (n : ℕ) (v : List ℤ) :
    value z (raiseBy n v) = z ^ n * value z v := by
  unfold raiseBy
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, value, Int.cast_zero, zero_add,
      ih, pow_succ', mul_assoc]

private theorem value_snoc (z : R) (v : List ℤ) (a : ℤ) :
    value z (v ++ [a]) = value z v + z ^ v.length * a := by
  induction v with
  | nil => simp [value]
  | cons b v ih =>
    rw [List.cons_append, value, ih, value, List.length_cons, pow_succ]
    ring

/-- Correctness and exact width for every number of elimination steps. -/
theorem reduce_spec (hz : (d : R) * z ^ h.length = value z h) {n : ℕ}
    (hv : v.length = h.length + n) :
    (reduce d h v n).length = h.length ∧ value z (reduce d h v n) = (d : R) ^ n * value z v := by
  induction n generalizing v with
  | zero => simpa [reduce] using hv
  | succ n ih =>
    have hn : v ≠ [] := by rintro rfl; simp at hv
    have hl : v.dropLast.length = h.length + n := by rw [List.length_dropLast]; omega
    let w := plus (times d v.dropLast) (times (v.getLast?.getD 0) (raiseBy n h))
    have hw : w.length = h.length + n := by
      simp [w, times, raiseBy, length_plus, hv, add_comm n h.length]
    rw [reduce]
    obtain ⟨hw₁, hw₂⟩ := ih hw
    refine ⟨hw₁, hw₂.trans ?_⟩
    have hs := value_snoc z v.dropLast (v.getLast hn)
    rw [List.dropLast_append_getLast hn, hl, pow_add] at hs
    rw [show value z w = _ from value_plus z _ _, value_times, value_times,
      List.getLast?_eq_some_getLast hn, Option.getD_some, value_raiseBy, ← hz, hs, pow_succ]
    ring

/-- A zero remainder certifies vanishing on all roots over any field
in which the leading coefficient survives. -/
theorem value_eq_zero_of_reduce {K : Type*} [Field K] [CharZero K] {x : K}
    (hd : d ≠ 0) (hx : (d : K) * x ^ h.length = value x h) {n : ℕ}
    (hv : v.length = h.length + n) (hr : reduce d h v n = List.replicate h.length 0) :
    value x v = 0 := by
  have hs := (reduce_spec hx hv).2
  rw [hr, show value x (List.replicate h.length 0) = 0 from by
    rw [value_eq_sum x (n := h.length) (by simp)]
    apply Finset.sum_eq_zero
    intro i _
    simp [i.isLt]] at hs
  exact (mul_eq_zero.mp hs.symm).resolve_left
    (pow_ne_zero _ (by exact_mod_cast hd : (d : K) ≠ 0))

end Polynomial.IntHorner
