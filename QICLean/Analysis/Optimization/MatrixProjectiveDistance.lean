/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Order
public import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
public import QICLean.Analysis.Optimization.HermitianMatrixCone
public import QICLean.Analysis.Real.BirkhoffProjectiveDistance
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Optimization.ProjectiveTraceGeometry
import QICLean.Analysis.Real.BirkhoffSegmentScales
import QICLean.Analysis.Support.ProjectiveUpperScale

/-!
# The matrix formula for Hilbert's projective distance

For two nonzero positive semidefinite matrices, Wolf's Proposition 8.4
computes their projective distance from two operator norms when their
supports coincide. Unequal supports give infinite distance; the proof
uses the attained lower scales of the real Hermitian cone.
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator ENNReal

namespace SemidefiniteProgram.HermitianMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

open Classical in
/-- The cone lower ratio is the reciprocal of the reverse support-normalized
operator norm if the reverse support condition holds, and zero otherwise. -/
theorem lowerRatio_eq_inv_norm_supportInvSqrt_or_zero
    {A B : HermitianMatrix n}
    (hA : (toMatrix n A).PosSemidef) (hB : (toMatrix n B).PosSemidef)
    (hB₀ : toMatrix n B ≠ 0) :
    (psdCone n).lowerRatio A B =
      if ∀ v : n → ℂ, (toMatrix n A) *ᵥ v = 0 → (toMatrix n B) *ᵥ v = 0
      then ‖hA.supportInvSqrt * toMatrix n B * hA.supportInvSqrt‖⁻¹ else 0 := by
  unfold ProperCone.lowerRatio
  simp only [sub_smul_mem_psdCone_iff]
  exact (hA.isGreatest_lowerScale_inv_norm_or_zero hB hB₀).csSup_eq

private theorem norm_supportInvSqrt_pos_of_kernel_le
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hB₀ : B ≠ 0)
    (hker : ∀ v : n → ℂ, A *ᵥ v = 0 → B *ᵥ v = 0) :
    0 < ‖hA.supportInvSqrt * B * hA.supportInvSqrt‖ := by
  have hc := (hB.isLeast_upperScale_norm_supportInvSqrt hA hker).1.2
  refine lt_of_le_of_ne (norm_nonneg _) (fun hz ↦ hB₀ ?_)
  exact le_antisymm (by simpa only [← hz, zero_smul] using hc)
    (Matrix.nonneg_iff_posSemidef.mpr hB)

omit [DecidableEq n] in
/-- A nonzero denominator has positive lower ratio exactly when its
support is contained in the numerator's support. -/
theorem lowerRatio_pos_iff_kernel_le {A B : HermitianMatrix n}
    (hA : (toMatrix n A).PosSemidef) (hB : (toMatrix n B).PosSemidef)
    (hB₀ : toMatrix n B ≠ 0) :
    0 < (psdCone n).lowerRatio A B ↔
      (∀ v : n → ℂ, (toMatrix n A) *ᵥ v = 0 → (toMatrix n B) *ᵥ v = 0) := by
  classical
  rw [lowerRatio_eq_inv_norm_supportInvSqrt_or_zero hA hB hB₀]
  split_ifs with hk
  · exact iff_of_true (inv_pos.mpr (norm_supportInvSqrt_pos_of_kernel_le hA hB hB₀ hk)) hk
  · exact iff_of_false (lt_irrefl _) hk

/-- When the supports coincide, the product of the two optimal upper
scales is at least one. In particular its real logarithm is nonnegative. -/
theorem one_le_mul_norm_supportInvSqrt_of_kernel_eq {A B : HermitianMatrix n}
    (hA : (toMatrix n A).PosSemidef) (hB : (toMatrix n B).PosSemidef)
    (hA₀ : toMatrix n A ≠ 0) (hB₀ : toMatrix n B ≠ 0)
    (hker : ∀ v : n → ℂ, (toMatrix n A) *ᵥ v = 0 ↔ (toMatrix n B) *ᵥ v = 0) :
    1 ≤ ‖hA.supportInvSqrt * toMatrix n B * hA.supportInvSqrt‖ *
      ‖hB.supportInvSqrt * toMatrix n A * hB.supportInvSqrt‖ := by
  classical
  let C := psdCone n
  have hx : A ≠ 0 := fun h ↦ hA₀ (by rw [h, toMatrix_zero])
  have hy : B ≠ 0 := fun h ↦ hB₀ (by rw [h, toMatrix_zero])
  have hkAB v := (hker v).1
  have hkBA v := (hker v).2
  have hp := ProperCone.lowerRatio_mul_le_one_of_salient
    (C := C) (psdCone_salient (n := n)) hA hB hx hy
  rw [lowerRatio_eq_inv_norm_supportInvSqrt_or_zero hA hB hB₀,
    lowerRatio_eq_inv_norm_supportInvSqrt_or_zero hB hA hA₀,
    ite_eq_left hkAB, ite_eq_left hkBA, ← mul_inv] at hp
  exact (inv_le_one₀ (mul_pos (norm_supportInvSqrt_pos_of_kernel_le hA hB hB₀ hkAB)
    (norm_supportInvSqrt_pos_of_kernel_le hB hA hA₀ hkBA))).1 hp

open Classical in
/-- Wolf's Proposition 8.4: on equal supports Hilbert distance is the
logarithm of the product of two support-normalized operator norms.
Unequal supports give infinite distance, even for singular matrices
with the same ambient dimension. -/
theorem projectiveEDist_eq_log_norm_supportInvSqrt_or_top {A B : HermitianMatrix n}
    (hA : (toMatrix n A).PosSemidef) (hB : (toMatrix n B).PosSemidef)
    (hA₀ : toMatrix n A ≠ 0) (hB₀ : toMatrix n B ≠ 0) :
    (psdCone n).projectiveEDist A B =
      if ∀ v : n → ℂ, (toMatrix n A) *ᵥ v = 0 ↔ (toMatrix n B) *ᵥ v = 0
      then ENNReal.ofReal
        (Real.log (‖hA.supportInvSqrt * toMatrix n B * hA.supportInvSqrt‖ *
          ‖hB.supportInvSqrt * toMatrix n A * hB.supportInvSqrt‖))
      else ⊤ := by
  classical
  let C := psdCone n
  have hAn : A ≠ 0 := fun h ↦ hA₀ (by rw [h, toMatrix_zero])
  have hBn : B ≠ 0 := fun h ↦ hB₀ (by rw [h, toMatrix_zero])
  have hfin := ProperCone.projectiveEDist_ne_top_iff (C := C) hAn hBn
  split_ifs with hker
  · have hkAB v := (hker v).1
    have hkBA v := (hker v).2
    have hAB := (lowerRatio_pos_iff_kernel_le hA hB hB₀).2 hkAB
    have hBA := (lowerRatio_pos_iff_kernel_le hB hA hA₀).2 hkBA
    rw [ProperCone.projectiveEDist_eq_ofReal (C := C) hAn hBn hAB hBA,
      ProperCone.finiteProjectiveDistance,
      lowerRatio_eq_inv_norm_supportInvSqrt_or_zero hA hB hB₀,
      lowerRatio_eq_inv_norm_supportInvSqrt_or_zero hB hA hA₀, ite_eq_left hkAB, ite_eq_left hkBA,
      ← mul_inv, Real.log_inv, neg_neg]
  · by_contra htop
    obtain ⟨hAB, hBA⟩ := hfin.1 htop
    exact hker fun v ↦ ⟨(lowerRatio_pos_iff_kernel_le hA hB hB₀).1 hAB v,
      (lowerRatio_pos_iff_kernel_le hB hA hA₀).1 hBA v⟩

private noncomputable def traceReFunctional : HermitianMatrix n →L[ℝ] ℝ :=
  innerSL ℝ (ofMatrix n 1 Matrix.isHermitian_one)

private theorem traceReFunctional_apply (X : HermitianMatrix n) :
    traceReFunctional X = (toMatrix n X).trace.re := by
  simp only [traceReFunctional, innerSL_apply_apply, inner_eq_re_trace_mul,
    toMatrix_ofMatrix, one_mul]

private theorem traceReFunctional_nonneg (X : HermitianMatrix n) (hX : X ∈ psdCone n) :
    0 ≤ traceReFunctional X := by
  rw [traceReFunctional_apply]
  exact (Complex.nonneg_iff.mp (mem_psdCone_iff n X |>.mp hX).trace_nonneg).1

omit [DecidableEq n] in
/-- The projective diameter of a parameter interval of mixtures of two
density matrices equals the projective distance of its endpoint mixtures.
No commutation or full-rank assumption on the matrices is needed. -/
theorem iSup_projectiveEDist_densitySegment_eq_endpoints
    {A B : HermitianMatrix n} (hA : A ∈ psdCone n) (hB : B ∈ psdCone n)
    (htrA : (toMatrix n A).trace.re = 1) (htrB : (toMatrix n B).trace.re = 1)
    {m M : ℝ} (hm : 0 ≤ m) (hmM : m ≤ M) (hM : M ≤ 1) :
    (⨆ p : Set.Icc m M, ⨆ q : Set.Icc m M,
      (psdCone n).projectiveEDist (AffineMap.lineMap A B p.val) (AffineMap.lineMap A B q.val)) =
      (psdCone n).projectiveEDist (AffineMap.lineMap A B m) (AffineMap.lineMap A B M) := by
  classical
  exact ProperCone.iSup_projectiveEDist_lineMap_eq_endpoints
    (C := psdCone n) psdCone_salient hA hB (φ := traceReFunctional)
    traceReFunctional_nonneg ((traceReFunctional_apply A).trans htrA)
    ((traceReFunctional_apply B).trans htrB) hm hmM hM

omit [DecidableEq n] in
/-- A nontrivial interval of mixtures of two density matrices has finite
projective diameter unless an included original endpoint has a kernel not
contained in the kernel of the opposite preparation. -/
theorem projectiveEDist_densitySegment_ne_top_iff
    {A B : HermitianMatrix n} (hA : A ∈ psdCone n) (hB : B ∈ psdCone n)
    (htrA : (toMatrix n A).trace.re = 1) (htrB : (toMatrix n B).trace.re = 1)
    {m M : ℝ} (hm : 0 ≤ m) (hmM : m < M) (hM : M ≤ 1) :
    (psdCone n).projectiveEDist (AffineMap.lineMap A B m) (AffineMap.lineMap A B M) ≠ ⊤ ↔
      (m ≠ 0 ∨ ∀ v : n → ℂ, (toMatrix n A) *ᵥ v = 0 → (toMatrix n B) *ᵥ v = 0) ∧
      (M ≠ 1 ∨ ∀ v : n → ℂ, (toMatrix n B) *ᵥ v = 0 → (toMatrix n A) *ᵥ v = 0) := by
  classical
  have hn {X : HermitianMatrix n} (hX : (toMatrix n X).trace.re = 1) : toMatrix n X ≠ 0 := by
    intro hzero
    simp [hzero] at hX
  have hφA : traceReFunctional A = 1 := (traceReFunctional_apply _).trans htrA
  have hφB : traceReFunctional B = 1 := (traceReFunctional_apply _).trans htrB
  rw [ProperCone.projectiveEDist_lineMap_ne_top_iff (C := psdCone n) psdCone_salient hA hB
    (φ := traceReFunctional) traceReFunctional_nonneg hφA hφB hm hmM hM,
    lowerRatio_pos_iff_kernel_le hA hB (hn htrB),
    lowerRatio_pos_iff_kernel_le hB hA (hn htrA)]

end SemidefiniteProgram.HermitianMatrix
