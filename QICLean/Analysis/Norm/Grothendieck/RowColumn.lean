/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Order.DensityMatrix

/-!
# Row and column bounds for matrix families

The relevant constraint in the noncommutative Grothendieck inequality
controls the operator norms of both the block row and the block column.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate

namespace Matrix.Grothendieck

variable {n m ι Ω : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype ι] [Fintype Ω] {X : ι → Matrix n n ℂ} {Y : ι → Matrix m m ℂ} {c : ℝ}

/-- The row and column sums of squares are both bounded by `c I`.
The parameter is the square of the corresponding norm bound. -/
structure RowColumn (X : ι → Matrix n n ℂ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  col : ∑ i, (X i)ᴴ * X i ≤ c • (1 : Matrix n n ℂ)
  row : ∑ i, X i * (X i)ᴴ ≤ c • (1 : Matrix n n ℂ)

theorem RowColumn.adjoint (h : RowColumn X c) : RowColumn (fun i ↦ (X i)ᴴ) c :=
  ⟨h.nonneg, by simpa using h.row, by simpa using h.col⟩

theorem RowColumn.sum_norm_sq_le (h : RowColumn X c) :
    ∑ i, ‖X i‖ ^ 2 ≤ c * Fintype.card n := by
  have hle (i : ι) : ‖X i‖ ^ 2 ≤ ((X i)ᴴ * X i).trace.re := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self]
    exact (posSemidef_conjTranspose_mul_self _).l2_opNorm_le_trace_re
  refine (sum_le_sum fun i _ ↦ hle i).trans ?_
  have htr := Complex.re_le_re (Matrix.le_iff.mp h.col).trace_nonneg
  simpa only [trace_sub, trace_smul, trace_one, trace_sum, Complex.real_smul,
    Complex.sub_re, Complex.zero_re, Complex.re_sum, Complex.re_ofReal_mul,
    Complex.natCast_re, sub_nonneg] using htr

/-- The two contractions needed to bound the fourth moment. -/
theorem RowColumn.sq_add_sandwich_le (h : RowColumn X c) :
    (∑ i, (X i)ᴴ * X i) ^ 2 + (∑ i, (X i)ᴴ * (∑ j, X j * (X j)ᴴ) * X i) ≤
      (2 * c ^ 2) • (1 : Matrix n n ℂ) := by
  let S := ∑ i, (X i)ᴴ * X i
  have h0 : 0 ≤ S := sum_nonneg fun _ _ ↦ (posSemidef_conjTranspose_mul_self _).nonneg
  have hc : S ≤ c • (1 : Matrix n n ℂ) := h.col
  have hc' : S ^ 2 ≤ c • S := by
    have hcomm : Commute S (c • (1 : Matrix n n ℂ) - S) :=
      ((Commute.one_right S).smul_right c).sub_right (Commute.refl _)
    have ht := hcomm.mul_nonneg h0 (sub_nonneg.mpr hc)
    rwa [mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_nonneg, ← sq] at ht
  have hs : ∑ i, (X i)ᴴ * (∑ j, X j * (X j)ᴴ) * X i ≤ c • S := by
    unfold S
    rw [Finset.smul_sum]
    exact sum_le_sum fun i _ ↦ by
      simpa only [star_eq_conjTranspose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
        using star_left_conjugate_le_conjugate h.row (X i)
  refine (add_le_add hc' hs).trans ?_
  have he := smul_le_smul_of_nonneg_left hc h.nonneg
  simpa only [smul_smul, ← two_smul ℝ, sq] using add_le_add he he

end Matrix.Grothendieck
