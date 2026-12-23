/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Order
public import QICLean.Analysis.Support.ProjectiveUpperScale
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar
import QICLean.Algebra.Matrix.MatrixAux

/-!
# The half-parameter quantum chi-squared divergence

The support inverse square root realizes the half-parameter divergence in
Wolf, *Quantum Channels & Operations*, Eq. (8.32). Its upper bound in
Eq. (8.78) follows by testing the operator-norm bound for the normalized
matrix against the first state.
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator ENNReal

namespace Matrix.PosSemidef

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A B : Matrix n n ℂ}

/-- The half-parameter quantum chi-squared divergence of Wolf,
*Quantum Channels & Operations*, Eq. (8.32), defined via the support inverse
square root `hB.supportInvSqrt`.

This represents the half-parameter divergence for density matrices `A`
(positive semidefinite with trace one). For general `A` whose centered trace
`(A * (hB.supportInvSqrt * A * hB.supportInvSqrt)).trace.re - 1` is negative,
`ENNReal.ofReal` clamps the value to `0` rather than reflecting an actual
divergence. -/
noncomputable def chiSquaredHalf (A : Matrix n n ℂ) (hB : B.PosSemidef) : ℝ≥0∞ :=
  ENNReal.ofReal ((A * (hB.supportInvSqrt * A * hB.supportInvSqrt)).trace.re - 1)

/-- For trace-one matrices with the required support inclusion, the
centered trace in Wolf (8.32) equals the support sandwich trace minus one. -/
theorem trace_centered_supportInvSqrt (hB : B.PosSemidef)
    (hker : ∀ v : n → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0)
    (htA : A.trace = 1) (htB : B.trace = 1) :
    ((A - B) * (hB.supportInvSqrt * (A - B) * hB.supportInvSqrt)).trace =
      (A * (hB.supportInvSqrt * A * hB.supportInvSqrt)).trace - 1 := by
  let K := hB.supportInvSqrt
  let P := hB.supportProj
  have hKBK : K * B * K = P := hB.supportInvSqrt_mul_self_mul_supportInvSqrt
  have hAP : A * P = A := hB.isHermitian.mul_supportProj_eq_self_of_mulVec_kernel_le hker
  have hBP : B * P = B := hB.mul_supportProj_self
  have hcross : (B * (K * A * K)).trace = A.trace := by
    calc
      (B * (K * A * K)).trace = ((K * B * K) * A).trace := by
        rw [← mul_assoc B, Matrix.trace_mul_comm _ K]
        simp only [mul_assoc]
      _ = A.trace := by rw [hKBK, Matrix.trace_mul_comm P A, hAP]
  change ((A - B) * (K * (A - B) * K)).trace = (A * (K * A * K)).trace - 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, hKBK, hAP, hBP, hcross, htA, htB]
  ring

/-- A Hermitian perturbation tested against its support inverse-square-root
sandwich has nonnegative real trace. -/
theorem trace_centered_nonneg (hB : B.PosSemidef) {X : Matrix n n ℂ}
    (hX : X.IsHermitian) :
    0 ≤ (X * (hB.supportInvSqrt * X * hB.supportInvSqrt)).trace.re := by
  let K := hB.supportInvSqrt
  have hK := hB.supportInvSqrt_posSemidef
  let S := hK.isHermitian.cfc Real.sqrt
  let Y := S * X * S
  have hS : S.IsHermitian := hK.cfc_sqrt_isHermitian
  have hSS : S * S = K := hK.cfc_sqrt_mul_self
  have hY : Y.IsHermitian := by
    simp only [Matrix.IsHermitian, Y, Matrix.conjTranspose_mul, hS.eq, hX.eq, mul_assoc]
  have ht : (Yᴴ * Y).trace = (X * (K * X * K)).trace := by
    rw [hY.eq]
    calc
      (Y * Y).trace = (S * (X * ((S * S) * X * S))).trace := by simp only [Y, mul_assoc]
      _ = ((X * ((S * S) * X * S)) * S).trace := Matrix.trace_mul_comm _ _
      _ = (X * (K * X * K)).trace := by simp only [← hSS, mul_assoc]
  rw [← ht]
  exact (Matrix.posSemidef_conjTranspose_mul_self Y).trace_nonneg.1

/-- Under support inclusion for density matrices, `chiSquaredHalf` recovers
the centered real trace without clamping. -/
theorem chiSquaredHalf_toReal_eq_trace (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : ∀ v : n → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0) (htA : A.trace = 1)
    (htB : B.trace = 1) :
    (chiSquaredHalf A hB).toReal =
      ((A - B) * (hB.supportInvSqrt * (A - B) * hB.supportInvSqrt)).trace.re := by
  rw [chiSquaredHalf, ENNReal.toReal_ofReal]
  · rw [trace_centered_supportInvSqrt hB hker htA htB, Complex.sub_re, Complex.one_re]
  · simpa only [trace_centered_supportInvSqrt hB hker htA htB, Complex.sub_re,
      Complex.one_re] using trace_centered_nonneg hB (hA.isHermitian.sub hB.isHermitian)

/-- Wolf (8.78): the half-parameter chi-squared divergence is bounded by
the optimal upper order scale minus one, also for singular states. -/
theorem chiSquaredHalf_le_upperOrderScale_sub_one (hA : A.PosSemidef)
    (hB : B.PosSemidef) (htA : A.trace = 1) :
    chiSquaredHalf A hB ≤ upperOrderScale A B - 1 := by
  rw [chiSquaredHalf, hA.upperOrderScale_eq_norm_or_top hB]
  split_ifs
  · let W := hB.supportInvSqrt * A * hB.supportInvSqrt
    have hW : 0 ≤ W := Matrix.nonneg_iff_posSemidef.mpr <| by
      simpa only [W, hB.supportInvSqrt_isHermitian.eq] using
        hA.mul_mul_conjTranspose_same hB.supportInvSqrt
    have hw : W ≤ ‖W‖ • (1 : Matrix n n ℂ) := by
      simpa only [Algebra.algebraMap_eq_smul_one] using
        (CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg W) hW).1 le_rfl
    have htrace := (Complex.nonneg_iff.mp (hA.trace_mul_nonneg (Matrix.le_iff.mp hw))).1
    simp only [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
      Complex.sub_re, htA, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one] at htrace
    have hrs : (A * W).trace.re - 1 ≤ ‖W‖ - 1 := by linarith
    exact (ENNReal.ofReal_le_ofReal hrs).trans (by
      rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one])
  · simp

end Matrix.PosSemidef
