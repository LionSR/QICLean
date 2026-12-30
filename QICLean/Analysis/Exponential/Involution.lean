/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.MatrixBernsteinInputs
public import QICLean.Analysis.Exponential.Quadratic

/-!
# Exponential of a Hermitian involution

The two possible spectral values determine the exponential as an affine function.
This includes both scalar involutions and degenerate eigenspaces.
-/

@[expose] public section

open NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix.IsHermitian

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

/-- Exact transfer rule for a self-adjoint spin observable. -/
theorem exp_smul_of_sq_eq_one (_hH : H.IsHermitian) (hs : H ^ 2 = 1) (t : ℝ) :
    exp (t • H) = Real.cosh t • (1 : Matrix n n ℂ) + Real.sinh t • H := by
  simpa only [Real.exp_eq_exp_ℝ, Real.cosh_eq, Real.sinh_eq] using
    NormedSpace.exp_smul_of_sq_eq_one hs t

/-- Partition function for a traceless spin observable. -/
theorem trace_exp_smul_of_sq_eq_one (hH : H.IsHermitian) (hs : H ^ 2 = 1)
    (ht : H.trace = 0) (t : ℝ) :
    (exp (t • H)).trace.re = Fintype.card n * Real.cosh t := by
  rw [hH.exp_smul_of_sq_eq_one hs, trace_add, trace_smul, trace_smul, ht, smul_zero,
    add_zero, trace_one]
  simp [mul_comm]

/-- An exponential weight on the range of an orthogonal projection,
with unit weight on its kernel. -/
theorem exp_smul_of_idempotent (_hH : H.IsHermitian) (hs : H * H = H) (t : ℝ) :
    exp (t • H) = 1 + (Real.exp t - 1) • H := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.exp_smul_of_idempotent hs t

end Matrix.IsHermitian
