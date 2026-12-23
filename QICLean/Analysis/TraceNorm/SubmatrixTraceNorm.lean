/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Order
public import QICLean.Analysis.Norm.SchattenNorm
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.RectangularTraceNormTruncation

/-!
# Trace norms of matrix corners

Independent coordinate restrictions contract the nuclear norm. For positive
matrices, a corner also admits a bound by the geometric mean of the traces of
the corresponding principal corners, by restricting to a positive two-block
matrix.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

noncomputable section

namespace Matrix

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

omit [Fintype p] in
/-- The adjoint of the coordinate restriction along an injective map is an isometry. -/
theorem submatrix_one_adjoint_mul_of_injective [DecidableEq m] [DecidableEq p]
    (f : p → m) (hf : Function.Injective f) :
    ((1 : Matrix m m ℂ).submatrix id f)ᴴ * (1 : Matrix m m ℂ).submatrix id f = 1 := by
  rw [conjTranspose_submatrix, conjTranspose_one, ← submatrix_mul _ _ f id f Function.bijective_id,
    Matrix.one_mul]
  ext i j
  simp only [submatrix_apply, Matrix.one_apply, hf.eq_iff]

open scoped Matrix.Norms.L2Operator in
/-- Restricting to independent sets of row and column coordinates cannot increase
the nuclear norm, without a positivity or Hermiticity assumption. -/
theorem traceNorm_submatrix_le_of_injective
    [DecidableEq n] [DecidableEq q]
    (X : Matrix m n ℂ) (f : p → m) (g : q → n)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    traceNorm (X.submatrix f g) ≤ traceNorm X := by
  classical
  let K := (1 : Matrix m m ℂ).submatrix id f
  let L := (1 : Matrix n n ℂ).submatrix id g
  have hK : ‖Kᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one
      (submatrix_one_adjoint_mul_of_injective f hf)
  have hL : ‖Lᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one
      (submatrix_one_adjoint_mul_of_injective g hg)
  have heq : Kᴴ * X * (Lᴴ)ᴴ = X.submatrix f g := by
    simp only [K, L, conjTranspose_submatrix, conjTranspose_one]
    calc
      _ = X.submatrix f id * (1 : Matrix n n ℂ).submatrix id g := congrArg (· * _)
        (one_submatrix_mul f (Equiv.refl m) X)
      _ = _ := mul_submatrix_one (Equiv.refl n) g _
  rw [← heq]
  exact traceNorm_mul_conjTranspose_le X Kᴴ Lᴴ hK hL

omit [Fintype m] in
/-- The nuclear norm of a positive matrix's cross corner is at most the
geometric mean of its two principal corner traces. The coordinate selections
may repeat coordinates or overlap. -/
theorem traceNorm_submatrix_le_sqrt_trace
    [DecidableEq q] {P : Matrix m m ℂ} (hP : P.PosSemidef)
    (f : p → m) (g : q → m) :
    traceNorm (P.submatrix f g) ≤
      Real.sqrt (P.submatrix f f).trace.re * Real.sqrt (P.submatrix g g).trace.re := by
  apply traceNorm_le_sqrt_trace_of_fromBlocks_posSemidef
  have heq : P.submatrix (Sum.elim f g) (Sum.elim f g) =
      fromBlocks (P.submatrix f f) (P.submatrix f g) (P.submatrix f g)ᴴ
        (P.submatrix g g) := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · exact (congrFun (congrFun hP.isHermitian.eq (g i)) (f j)).symm
    · rfl
  rw [← heq]
  exact hP.submatrix _

omit [Fintype m] in
/-- Replacing the geometric-mean bound on a positive cross corner by the
arithmetic mean yields a bound linear in its two principal corner traces. -/
theorem traceNorm_submatrix_le_half_trace_sum
    [DecidableEq q] {P : Matrix m m ℂ} (hP : P.PosSemidef)
    (f : p → m) (g : q → m) :
    traceNorm (P.submatrix f g) ≤
      ((P.submatrix f f).trace.re + (P.submatrix g g).trace.re) / 2 := by
  refine (traceNorm_submatrix_le_sqrt_trace hP f g).trans ?_
  have hff := Complex.nonneg_iff.mp (hP.submatrix f).trace_nonneg
  have hgg := Complex.nonneg_iff.mp (hP.submatrix g).trace_nonneg
  nlinarith [Real.sq_sqrt hff.1, Real.sq_sqrt hgg.1,
    sq_nonneg (Real.sqrt (P.submatrix f f).trace.re - Real.sqrt (P.submatrix g g).trace.re)]

/-- A rectangular matrix unit has nuclear norm one, also when the row and
column dimensions differ. -/
theorem traceNorm_single_one_eq_one
    [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) :
    traceNorm (single i j (1 : ℂ)) = 1 := by
  let f : Unit → m := fun _ ↦ i
  let g : Unit → n := fun _ ↦ j
  let K := (1 : Matrix m m ℂ).submatrix id f
  let L := (1 : Matrix n n ℂ).submatrix id g
  have heq : K * (1 : Matrix Unit Unit ℂ) * Lᴴ = single i j 1 := by
    ext x y
    simp [K, L, f, g, Matrix.mul_apply, Matrix.one_apply, Matrix.single_apply, eq_comm]
    split_ifs <;> simp_all
  rw [← heq, traceNorm_isometry_sandwich _ K L
      (submatrix_one_adjoint_mul_of_injective f (Function.injective_of_subsingleton f))
      (submatrix_one_adjoint_mul_of_injective g (Function.injective_of_subsingleton g)),
    traceNorm_eq_re_trace_of_posSemidef PosSemidef.one]
  simp

end Matrix
