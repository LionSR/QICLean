/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Cyclic binomial identities

Traces of noncommutative binomial expansions through degree four.
At degree four the words with two letters of each kind have two
different cyclic types. Their difference measures a commutator.
-/

@[expose] public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n]

section Semiring
variable [CommSemiring R]

/-- The scalar binomial formula is exact through degree three inside a trace. -/
theorem trace_add_cube (A B : Matrix n n R) :
    ((A + B) ^ 3).trace = (A ^ 3).trace + 3 * (A ^ 2 * B).trace +
      3 * (A * B ^ 2).trace + (B ^ 3).trace := by
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, ← mul_assoc, trace_add,
    trace_mul_cycle B A A, trace_mul_cycle A B A,
    trace_mul_cycle B A B, trace_mul_cycle B B A]
  ring

omit [DecidableEq n] in
private theorem rotate (A B C D : Matrix n n R) :
    (A * B * C * D).trace = (D * A * B * C).trace := by
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc]

/-- At degree four the coefficient six splits into four adjacent
and two alternating words. -/
theorem trace_add_fourth (A B : Matrix n n R) :
    ((A + B) ^ 4).trace = (A ^ 4).trace + 4 * (A ^ 3 * B).trace +
      4 * (A ^ 2 * B ^ 2).trace + 2 * (A * B * A * B).trace +
      4 * (A * B ^ 3).trace + (B ^ 4).trace := by
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, ← mul_assoc, trace_add,
    rotate B A A A, rotate A B A A, rotate A A B A,
    rotate B A A B, rotate B B A A, rotate A B B A, rotate B A B A,
    rotate B A B B, rotate B B A B, rotate B B B A]
  ring

/-- Squared anticommutator in cyclic normal form. -/
theorem trace_anticommutator_sq (A B : Matrix n n R) :
    ((A * B + B * A) ^ 2).trace =
      2 * (A ^ 2 * B ^ 2).trace + 2 * (A * B * A * B).trace := by
  simp only [sq, add_mul, mul_add, ← mul_assoc, trace_add,
    rotate B A A B, rotate B B A A, rotate A B B A, rotate B A B A]
  ring

end Semiring

/-- Trace of the negative square of a commutator. For Hermitian
inputs this is the Hilbert–Schmidt square. -/
theorem neg_trace_commutator_sq [CommRing R] (A B : Matrix n n R) :
    -((A * B - B * A) ^ 2).trace =
      2 * (A ^ 2 * B ^ 2).trace - 2 * (A * B * A * B).trace := by
  simp only [sq, sub_mul, mul_sub, ← mul_assoc, trace_sub,
    rotate B A A B, rotate B B A A, rotate A B B A, rotate B A B A]
  ring

end Matrix
