/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Trace norm of a diagonal matrix

The diagonal embedding is isometric for the ℓ¹ norm, over every finite
alphabet and for arbitrary complex entries.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

/-- The trace norm of a complex diagonal matrix is the sum of moduli. -/
theorem traceNorm_diagonal {n : Type*} [Fintype n] [DecidableEq n] (x : n → ℂ) :
    traceNorm (diagonal x) = ∑ i, ‖x i‖ := by
  let B : Matrix n n ℂ := diagonal fun i ↦ (‖x i‖ : ℂ)
  have hp : B.PosSemidef :=
    PosSemidef.diagonal fun i ↦ Complex.nonneg_iff.mpr ⟨norm_nonneg _, rfl⟩
  have hs : B * B = star (diagonal x) * diagonal x := by
    rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose]
    simp only [B, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← sq, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    rfl
  have ha : CFC.abs (diagonal x) = B := CFC.sqrt_unique hs hp.nonneg
  rw [traceNorm_eq_re_trace_abs, ha]
  simp [B, trace_diagonal, Complex.re_sum]

end Matrix
