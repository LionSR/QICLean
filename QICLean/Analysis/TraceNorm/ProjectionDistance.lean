/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.SchattenNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Centered projections in trace norm

The sign of the centered projection is its reflection. The norm only
depends on the dimension and the rank fraction.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}

/-- Reflection in the range of an orthogonal projection. -/
theorem IsHermitian.unitary_reflection (hP : P.IsHermitian) (hs : P * P = P) :
    (2 : ℝ) • P - 1 ∈ unitaryGroup n ℂ := by
  have hu := (hP.smul (IsSelfAdjoint.all (2 : ℝ))).sub isHermitian_one
  rw [mem_unitaryGroup_iff, hu.star_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hs]
  module

/-- Exact trace norm of a projection centered at its normalized trace. -/
theorem traceNorm_centered_projection (hP : P.IsHermitian) (hs : P * P = P)
    {p : ℝ} (ht : P.trace.re = Fintype.card n * p) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    traceNorm (P - p • (1 : Matrix n n ℂ)) = 2 * Fintype.card n * p * (1 - p) := by
  have ha : P.PosSemidef := by
    simpa only [hP.eq, hs] using posSemidef_conjTranspose_mul_self P
  have hb : (1 - P).PosSemidef := by
    have hh : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
        hs, sub_self, sub_zero]
    have h := posSemidef_conjTranspose_mul_self (1 - P)
    rw [(isHermitian_one.sub hP).eq, hh] at h
    exact h
  have he : ((2 : ℝ) • P - 1) * (P - p • (1 : Matrix n n ℂ)) =
      (1 - p) • P + p • (1 - P) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.smul_mul, hs,
      Matrix.mul_smul, Matrix.mul_one]
    module
  rw [← traceNorm_unitary_mul (hP.unitary_reflection hs), he,
    traceNorm_eq_re_trace_of_posSemidef ((ha.smul (sub_nonneg.mpr hp.2)).add (hb.smul hp.1)),
    trace_add, trace_smul, trace_smul, trace_sub, trace_one, Complex.add_re,
    Complex.smul_re, Complex.smul_re, Complex.sub_re, Complex.natCast_re, smul_eq_mul,
    smul_eq_mul, ht]
  ring

end Matrix
