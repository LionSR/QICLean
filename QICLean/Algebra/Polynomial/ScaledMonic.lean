/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.HornerPolynomial
import Mathlib.Tactic.LinearCombination

/-!
# Scaling an integral relation to a monic polynomial

Write the original relation as `d t^m = v(t)`, allowing any
nonzero leading coefficient. The new variable `z = d t` is
integral over the integers. This is useful for transporting
prime-field calculations to permutations of complex roots.
-/

@[expose] public section

namespace Polynomial.IntHorner

/-- Multiply the coefficient of degree `i` by `d^(m-1-i)`. -/
def scale (d : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: t => a * d ^ t.length :: scale d t

/-- The degree bound is unchanged by scaling. -/
theorem length_scale (d : ℤ) (v : List ℤ) : (scale d v).length = v.length := by
  induction v <;> simp_all [scale]

/-- The integral monic equation, including the constant case. -/
noncomputable def monicPolynomial (d : ℤ) (v : List ℤ) : ℤ[X] :=
  X ^ v.length - value X (scale d v)

/-- The equation is monic for every list of lower coefficients. -/
theorem monic_monicPolynomial (d : ℤ) (v : List ℤ) : (monicPolynomial d v).Monic :=
  monic_X_pow_sub (by simpa only [length_scale] using (degree_value_lt (R := ℤ) (scale d v)))

/-- Its exact degree is the number of lower coefficients. -/
theorem natDegree_monicPolynomial (d : ℤ) (v : List ℤ) :
    (monicPolynomial d v).natDegree = v.length := by
  apply natDegree_eq_of_degree_eq_some
  rw [monicPolynomial, degree_sub_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  simpa only [length_scale] using (degree_value_lt (R := ℤ) (scale d v))

variable {R : Type*} [CommRing R]

/-- Evaluation commutes with the rescaling after clearing one factor. -/
theorem value_scale (d : ℤ) (v : List ℤ) (t : R) :
    (d : R) * value ((d : R) * t) (scale d v) = (d : R) ^ v.length * value t v := by
  induction v with
  | nil => simp [scale, value]
  | cons a v ih =>
    rw [scale, value, value, Int.cast_mul, Int.cast_pow, List.length_cons, pow_succ]
    linear_combination (d : R) * t * ih

/-- Reduction to the modular relation in any characteristic where
the lower coefficients are known. -/
theorem map_monicPolynomial (p : ℕ) [NeZero p] [CharP R p]
    {d : ℤ} {v : List ℤ} {h : List ℕ} (he : residues p (scale d v) = h) :
    (monicPolynomial d v).map (Int.castRingHom R) = NatHorner.relation h := by
  rw [monicPolynomial, Polynomial.map_sub, Polynomial.map_pow, map_X, map_value_X,
    NatHorner.relation, ← he, length_residues, length_scale, value_residues]

/-- Every root of the scaled equation yields a root of the original relation. -/
theorem relation_of_root {K : Type*} [Field K] [CharZero K] {d : ℤ} {v : List ℤ}
    (hd : d ≠ 0) {z : K} (hz : z ∈ (monicPolynomial d v).rootSet K) :
    (d : K) * (z / d) ^ v.length = value (z / d) v := by
  have hd' : (d : K) ≠ 0 := by exact_mod_cast hd
  have hr := (mem_rootSet.mp hz).2
  rw [monicPolynomial, map_sub, map_pow, aeval_X] at hr
  have he : (aeval z) (value (X : ℤ[X]) (scale d v)) = value z (scale d v) := by
    rw [aeval_def, ← eval_map, map_value_X, eval_value_X]
  rw [he, sub_eq_zero] at hr
  apply mul_left_cancel₀ (pow_ne_zero v.length hd')
  rw [← value_scale, mul_div_cancel₀ _ hd', ← hr, mul_left_comm,
    ← mul_pow, mul_div_cancel₀ _ hd']

end Polynomial.IntHorner
