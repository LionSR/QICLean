/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.Optimization.HermitianMatrixCone
import QICLean.Analysis.Order.ConeDualRatios
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry
import QICLean.Analysis.TraceNorm.ProjectiveTraceBound

/-!
# Hilbert projective distance bounds trace distance

The cone of Hermitian positive-semidefinite matrices has exactly the
Löwner order comparisons used in the matrix trace sandwich estimate.
Wolf (8.70)–(8.71) first bounds the trace distance by the difference
of the reciprocals at the optimal cone scales, then by the hyperbolic
tangent of the log distance. An infinite upper scale contributes a zero
reciprocal and uses the attained lower bound alone.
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

/-- The middle quantity in Wolf (8.70). The reciprocal of one plus the
extended upper scale is zero when that scale is infinite. -/
noncomputable def projectiveTraceReciprocal (A B : HermitianMatrix n) : ℝ :=
  (1 + (psdCone n).lowerRatio A B)⁻¹ -
    ((1 + (psdCone n).upperRatio A B)⁻¹).toReal

/-- Wolf (8.70)–(8.71): the trace distance is bounded by the reciprocal
difference at the optimal scales, which in turn is bounded by the
Hilbert contraction factor. This includes singular matrices with
incomparable or strictly nested supports. -/
theorem traceDistance_le_projectiveTraceReciprocal_le_factor [DecidableEq n]
    {A B : HermitianMatrix n} (hA : A ∈ psdCone n) (hB : B ∈ psdCone n)
    (htA : (toMatrix n A).trace = 1) (htB : (toMatrix n B).trace = 1) :
    Matrix.traceDistance (toMatrix n A) (toMatrix n B) ≤ projectiveTraceReciprocal A B ∧
      projectiveTraceReciprocal A B ≤
        (ProperCone.projectiveContractionFactor ((psdCone n).projectiveEDist A B)).toReal := by
  let C := psdCone n
  let m := C.lowerRatio A B
  let r := C.lowerRatio B A
  let M := r⁻¹
  have hC := psdCone_salient (n := n)
  have hA₀ := ne_zero_of_toMatrix_trace_eq_one htA
  have hB₀ := ne_zero_of_toMatrix_trace_eq_one htB
  obtain ⟨hm, hmres⟩ := ProperCone.lowerRatio_mem_of_salient hC hA hB hB₀
  obtain ⟨hr, hrres⟩ := ProperCone.lowerRatio_mem_of_salient hC hB hA hA₀
  have hlo := (sub_smul_mem_psdCone_iff A B m).1 hmres
  have hboundOne : (1 + m)⁻¹ ≤ 1 := by
    rw [← one_div, div_le_iff₀ (by positivity)]
    linarith
  have hfactorTop (h : ¬ (0 < m ∧ 0 < r)) :
      (ProperCone.projectiveContractionFactor (C.projectiveEDist A B)).toReal = 1 := by
    have htop : C.projectiveEDist A B = ⊤ := by
      by_contra hn
      exact h ((ProperCone.projectiveEDist_ne_top_iff hA₀ hB₀).1 hn)
    simp [ProperCone.projectiveContractionFactor, htop]
  have hupper : C.upperRatio A B = (ENNReal.ofReal r)⁻¹ :=
    ProperCone.upperRatio_eq_inv_lowerRatio hC hA hB hA₀
  rcases hr.lt_or_eq with hr' | hr₀
  swap
  · change 0 = r at hr₀
    have hrec : projectiveTraceReciprocal A B = (1 + m)⁻¹ := by
      change (1 + m)⁻¹ - ((1 + C.upperRatio A B)⁻¹).toReal = _
      rw [hupper, ← hr₀]
      simp
    rw [hrec, hfactorTop (fun h => h.2.ne' hr₀.symm)]
    refine ⟨(Matrix.traceDistance_le_one_sub_of_lower_smul hA hB htA htB hlo).trans ?_,
      hboundOne⟩
    rw [← one_div]
    exact (le_div_iff₀ (by positivity)).2 (by nlinarith only [sq_nonneg m])
  have hM : 0 < M := inv_pos.mpr hr'
  have hhi : toMatrix n A ≤ M • toMatrix n B :=
    (le_inv_smul_iff_of_pos hr').2 ((sub_smul_mem_psdCone_iff B A r).1 hrres)
  have hrec : projectiveTraceReciprocal A B = (1 + m)⁻¹ - (1 + M)⁻¹ := by
    change (1 + m)⁻¹ - ((1 + C.upperRatio A B)⁻¹).toReal = _
    rw [hupper, ← ENNReal.ofReal_inv_of_pos hr', ENNReal.toReal_inv,
      ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_ofReal hM.le]
  rw [hrec]
  refine ⟨Matrix.traceDistance_le_sandwich_reciprocal_sub hA hB htA htB hm hlo hhi, ?_⟩
  rcases hm.lt_or_eq with hm' | hm₀
  swap
  · rw [hfactorTop (fun h => h.1.ne' hm₀.symm)]
    exact (sub_le_self _ (inv_nonneg.mpr (by positivity))).trans hboundOne
  have hmM : m ≤ M := by
    change m ≤ r⁻¹
    rw [← one_div, le_div_iff₀ hr']
    exact ProperCone.lowerRatio_mul_le_one_of_salient hC hA hB hA₀ hB₀
  have hlt : (1 + m)⁻¹ - (1 + M)⁻¹ ≤ Real.tanh (Real.log (M / m) / 4) := by
    have hden₁ : 1 + m ≠ 0 := by positivity
    have hden₂ : 1 + M ≠ 0 := by positivity
    have hrew : (1 + m)⁻¹ - (1 + M)⁻¹ = M / (1 + M) - m / (1 + m) := by
      field_simp
      ring
    rw [hrew, ← Real.birkhoff_sqrt_ratio_eq_tanh hm' hM]
    simpa only [mul_one] using (Real.birkhoff_logistic_derivative_bounds hm' hmM zero_le_one).2
  have hlog : Real.log (M / m) = C.finiteProjectiveDistance A B := by
    change Real.log (r⁻¹ / m) = -Real.log (m * r)
    rw [div_eq_mul_inv, ← mul_inv_rev, Real.log_inv]
  have hd := ProperCone.finiteProjectiveDistance_nonneg_of_salient
    hC hA hB hA₀ hB₀ hm' hr'
  have hcoeff : 0 ≤ Real.tanh (C.finiteProjectiveDistance A B / 4) := by
    simpa only [zero_div, Real.tanh_zero] using Real.birkhoff_tanh_quarter_mono hd
  have htop := (ProperCone.projectiveEDist_ne_top_iff (C := C) hA₀ hB₀).2 ⟨hm', hr'⟩
  rw [ProperCone.projectiveContractionFactor, ite_eq_right htop,
    ProperCone.projectiveEDist_eq_ofReal hA₀ hB₀ hm' hr', ENNReal.toReal_ofReal hd,
    ENNReal.toReal_ofReal hcoeff, ← hlog]
  exact hlt

/-- Wolf (8.71): the trace distance is bounded by the hyperbolic tangent
of one quarter of the extended Hilbert distance. Infinite distance
gives the ordinary bound by one. -/
theorem traceDistance_le_projectiveContractionFactor [DecidableEq n] {A B : HermitianMatrix n}
    (hA : A ∈ psdCone n) (hB : B ∈ psdCone n)
    (htA : (toMatrix n A).trace = 1) (htB : (toMatrix n B).trace = 1) :
    Matrix.traceDistance (toMatrix n A) (toMatrix n B) ≤
      (ProperCone.projectiveContractionFactor ((psdCone n).projectiveEDist A B)).toReal :=
  let h := traceDistance_le_projectiveTraceReciprocal_le_factor hA hB htA htB
  h.1.trans h.2

end SemidefiniteProgram.HermitianMatrix
