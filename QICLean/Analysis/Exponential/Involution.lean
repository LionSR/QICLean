/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.MatrixBernsteinInputs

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
theorem exp_smul_of_sq_eq_one (hH : H.IsHermitian) (hs : H ^ 2 = 1) (t : ℝ) :
    exp (t • H) = Real.cosh t • (1 : Matrix n n ℂ) + Real.sinh t • H := by
  have hspec : Set.EqOn (fun x : ℝ ↦ x ^ 2) (fun _ ↦ 1) (spectrum ℝ H) :=
    (cfc_eq_cfc_iff_eqOn hH.isSelfAdjoint).mp (by rw [cfc_pow_id H 2, hs, cfc_const_one ℝ H])
  rw [hH.exp_smul_eq_cfc]
  trans cfc (fun x : ℝ ↦ Real.cosh t + Real.sinh t * x) H
  · apply cfc_congr
    intro x hx
    have h : x ^ 2 = 1 := hspec hx
    rcases sq_eq_one_iff.mp h with rfl | rfl <;>
      simp only [mul_one, mul_neg, Real.cosh_eq, Real.sinh_eq] <;> ring
  rw [cfc_add .., cfc_const _ H, cfc_const_mul .., cfc_id' ℝ H, Algebra.algebraMap_eq_smul_one]

/-- Partition function for a traceless spin observable. -/
theorem trace_exp_smul_of_sq_eq_one (hH : H.IsHermitian) (hs : H ^ 2 = 1)
    (ht : H.trace = 0) (t : ℝ) :
    (exp (t • H)).trace.re = Fintype.card n * Real.cosh t := by
  rw [hH.exp_smul_of_sq_eq_one hs, trace_add, trace_smul, trace_smul, ht, smul_zero,
    add_zero, trace_one]
  simp [mul_comm]

/-- An exponential weight on the range of an orthogonal projection,
with unit weight on its kernel. -/
theorem exp_smul_of_idempotent (hH : H.IsHermitian) (hs : H * H = H) (t : ℝ) :
    exp (t • H) = 1 + (Real.exp t - 1) • H := by
  have hspec : Set.EqOn (fun x : ℝ ↦ x ^ 2) (fun x ↦ x) (spectrum ℝ H) :=
    (cfc_eq_cfc_iff_eqOn hH.isSelfAdjoint).mp (by rw [cfc_pow_id H 2, sq, hs, cfc_id' ℝ H])
  rw [hH.exp_smul_eq_cfc]
  trans cfc (fun x : ℝ ↦ 1 + (Real.exp t - 1) * x) H
  · apply cfc_congr
    intro x hx
    have h : x ^ 2 = x := hspec hx
    rcases mul_eq_zero.mp (show x * (x - 1) = 0 by nlinarith) with h | h
    · simp [h]
    simp [sub_eq_zero.mp h]
  rw [cfc_add .., cfc_const_one ℝ H, cfc_const_mul .., cfc_id' ℝ H]

end Matrix.IsHermitian
