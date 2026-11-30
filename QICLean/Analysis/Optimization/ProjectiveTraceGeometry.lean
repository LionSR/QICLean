/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.Optimization.HermitianMatrixCone
import QICLean.Analysis.Real.BirkhoffProjectiveDistance
import QICLean.Analysis.TraceNorm.ProjectiveTraceBound

/-!
# Hilbert projective distance bounds trace distance

The cone of Hermitian positive-semidefinite matrices has exactly the
Löwner order comparisons used in the matrix trace sandwich estimate.
Wolf (8.70) follows by taking the optimal cone scales and converting
their square-root ratio to the hyperbolic tangent of the log distance.
-/

open scoped MatrixOrder ComplexOrder ENNReal

namespace SemidefiniteProgram.HermitianMatrix

variable {n : Type*} [Fintype n]

/-- The matrix representation is injective on the Hermitian real space. -/
theorem toMatrix_injective : Function.Injective (toMatrix n) :=
  fun _ _ h ↦ Subtype.ext ((matrixRealLinearEquiv n).injective h)

/-- A lower-scale residual belongs to the positive cone exactly when the
corresponding Löwner comparison holds. -/
theorem sub_smul_mem_psdCone_iff (A B : HermitianMatrix n) (r : ℝ) :
    A - r • B ∈ psdCone n ↔ r • toMatrix n B ≤ toMatrix n A := by
  rw [mem_psdCone_iff, toMatrix_sub, toMatrix_smul, Matrix.le_iff]
  rfl

/-- The positive-semidefinite cone contains no opposite nonzero rays. -/
theorem psdCone_salient : ((psdCone n : ProperCone ℝ (HermitianMatrix n)) :
    ConvexCone ℝ (HermitianMatrix n)).Salient := by
  intro A hA hA₀ hneg
  have h₁ : 0 ≤ toMatrix n A := Matrix.nonneg_iff_posSemidef.mpr hA
  have h₂ : 0 ≤ -(toMatrix n A) := by
    have h : 0 ≤ toMatrix n (-A) := Matrix.nonneg_iff_posSemidef.mpr hneg
    rw [← zero_sub A, toMatrix_sub, toMatrix_zero, zero_sub] at h
    exact h
  have hz := le_antisymm (neg_nonneg.mp h₂) h₁
  apply hA₀
  apply toMatrix_injective
  simpa only [toMatrix_zero] using hz

/-- Trace-one Hermitian matrices represent nonzero vectors of the cone's
ambient real vector space. -/
theorem ne_zero_of_toMatrix_trace_eq_one {A : HermitianMatrix n}
    (hA : (toMatrix n A).trace = 1) : A ≠ 0 := by
  intro h
  rw [h, toMatrix_zero, Matrix.trace_zero] at hA
  exact zero_ne_one hA

/-- Wolf (8.70): the half trace distance between trace-one cone vectors is
bounded by the hyperbolic tangent of one quarter of their extended
Hilbert distance. Infinite distance gives the ordinary bound by one. -/
theorem traceDistance_le_projectiveContractionFactor [DecidableEq n] {A B : HermitianMatrix n}
    (hA : A ∈ psdCone n) (hB : B ∈ psdCone n)
    (htA : (toMatrix n A).trace = 1) (htB : (toMatrix n B).trace = 1) :
    Matrix.traceDistance (toMatrix n A) (toMatrix n B) ≤
      (ProperCone.projectiveContractionFactor ((psdCone n).projectiveEDist A B)).toReal := by
  let C := psdCone n
  change _ ≤ (ProperCone.projectiveContractionFactor (C.projectiveEDist A B)).toReal
  by_cases hTop : C.projectiveEDist A B = ⊤
  · simp only [ProperCone.projectiveContractionFactor, hTop, ite_true, ENNReal.toReal_one]
    exact Matrix.traceDistance_le_one hA hB htA htB
  have hA₀ := ne_zero_of_toMatrix_trace_eq_one htA
  have hB₀ := ne_zero_of_toMatrix_trace_eq_one htB
  obtain ⟨hAB, hBA⟩ := (ProperCone.projectiveEDist_ne_top_iff (C := C) hA₀ hB₀).1 hTop
  let m := C.lowerRatio A B
  let M := (C.lowerRatio B A)⁻¹
  have hm : 0 < m := hAB
  have hM : 0 < M := inv_pos.mpr hBA
  have hlo := (sub_smul_mem_psdCone_iff A B m).1
    (ProperCone.lowerRatio_mem_of_salient (C := C) (psdCone_salient (n := n)) hA hB hB₀).2
  have hhi : toMatrix n A ≤ M • toMatrix n B := by
    have hrev := (sub_smul_mem_psdCone_iff B A (C.lowerRatio B A)).1
      (ProperCone.lowerRatio_mem_of_salient (C := C) (psdCone_salient (n := n)) hB hA hA₀).2
    exact (le_inv_smul_iff_of_pos hBA).2 hrev
  have hbound := Matrix.traceDistance_le_sandwich_sqrt_ratio hA hB htA htB hm hlo hhi
  rw [Real.birkhoff_sqrt_ratio_eq_tanh hm hM] at hbound
  have hlog : Real.log (M / m) = C.finiteProjectiveDistance A B := by
    have hr : M / m = (C.lowerRatio A B * C.lowerRatio B A)⁻¹ := by
      dsimp [M, m]
      rw [div_eq_inv_mul, ← mul_inv]
    rw [hr, Real.log_inv]
    rfl
  rw [hlog] at hbound
  have hd : 0 ≤ C.finiteProjectiveDistance A B :=
    neg_nonneg.mpr (Real.log_nonpos (mul_pos hAB hBA).le
      (ProperCone.lowerRatio_mul_le_one_of_salient (C := C) (psdCone_salient (n := n))
        hA hB hA₀ hB₀))
  have hcoeff : 0 ≤ Real.tanh (C.finiteProjectiveDistance A B / 4) := by
    simpa only [zero_div, Real.tanh_zero] using Real.birkhoff_tanh_quarter_mono hd
  change _ ≤ (ProperCone.projectiveContractionFactor (C.projectiveEDist A B)).toReal
  rw [ProperCone.projectiveContractionFactor, ite_eq_right hTop,
    ProperCone.projectiveEDist_eq_ofReal (C := C) hA₀ hB₀ hAB hBA, ENNReal.toReal_ofReal hd,
    ENNReal.toReal_ofReal hcoeff]
  exact hbound

end SemidefiniteProgram.HermitianMatrix
