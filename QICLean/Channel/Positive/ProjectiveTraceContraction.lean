/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Algebra.Hermitian.MaximallyMixed
import QICLean.Analysis.Optimization.ProjectiveTraceGeometry
import QICLean.Analysis.TraceNorm.TraceNormContractivity

/-!
# Trace-norm contraction from projective diameter

Wolf's Equation (8.92) bounds the trace-norm contraction of a positive
trace-preserving map by the projective diameter of its image. Mixing the
inputs with the same full-rank state allows the diameter over interior
inputs to bound the output trace distance for every input pair. Jordan
normalization of the input difference then supplies the multiplicative
trace-norm bound.
-/

open Filter Set SemidefiniteProgram
open scoped MatrixOrder ComplexOrder ENNReal Topology

namespace Matrix

variable {D D' : ℕ}

local notation "Mat[" d "]" => Matrix (Fin d) (Fin d) ℂ
local notation "Herm[" d "]" => HermitianMatrix (Fin d)
local notation "Cone[" d "]" => HermitianMatrix.psdCone (Fin d)

private noncomputable def positiveHermitianLift (T : Mat[D] →ₗ[ℂ] Mat[D'])
    (hT : ∀ A, A.PosSemidef → (T A).PosSemidef) : Herm[D] →ₗ[ℝ] Herm[D'] where
  toFun A := HermitianMatrix.ofMatrix _ (T (HermitianMatrix.toMatrix _ A))
    (isHermitian_map_of_positive hT (HermitianMatrix.toMatrix_isHermitian _ A))
  map_add' A B := HermitianMatrix.toMatrix_injective (by simp)
  map_smul' r A := HermitianMatrix.toMatrix_injective (by simp)

private theorem toMatrix_positiveHermitianLift (T : Mat[D] →ₗ[ℂ] Mat[D'])
    (hT : ∀ A, A.PosSemidef → (T A).PosSemidef) (A : Herm[D]) :
    HermitianMatrix.toMatrix _ (positiveHermitianLift T hT A) =
      T (HermitianMatrix.toMatrix _ A) := by
  simp [positiveHermitianLift]

/-- The projective diameter of a positive matrix map, computed on the
positive-definite interior of the PSD cone in the real Hermitian space. -/
noncomputable def positiveMapProjectiveDiameter (T : Mat[D] →ₗ[ℂ] Mat[D'])
    (hT : ∀ A, A.PosSemidef → (T A).PosSemidef) : ℝ≥0∞ :=
  Cone[D].projectiveDiameter Cone[D'] (positiveHermitianLift T hT)

private theorem projectiveFactorReal_mono :
    Monotone (fun d : ℝ≥0∞ ↦ (ProperCone.projectiveContractionFactor d).toReal) := by
  intro a b h
  by_cases ha : a = ⊤
  · have hb : b = ⊤ := top_unique (ha ▸ h)
    simp [ha, hb]
  have hnonneg (d : ℝ≥0∞) : 0 ≤ Real.tanh (d.toReal / 4) := by
    simpa only [zero_div, Real.tanh_zero] using Real.birkhoff_tanh_quarter_mono
      (ENNReal.toReal_nonneg (a := d))
  change (ProperCone.projectiveContractionFactor a).toReal ≤
    (ProperCone.projectiveContractionFactor b).toReal
  by_cases hb : b = ⊤
  · simp only [ProperCone.projectiveContractionFactor, ha, hb, ite_true, ite_false,
      ENNReal.toReal_ofReal (hnonneg a), ENNReal.toReal_one]
    exact (Real.tanh_lt_one _).le
  simp only [ProperCone.projectiveContractionFactor, ha, hb, ite_false,
    ENNReal.toReal_ofReal (hnonneg a), ENNReal.toReal_ofReal (hnonneg b)]
  exact Real.birkhoff_tanh_quarter_mono (ENNReal.toReal_mono hb h)

private theorem traceDistance_map_le_of_posDef
    {T : Mat[D] →ₗ[ℂ] Mat[D']} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {A B : Mat[D]} (hA : A.PosDef) (hB : B.PosDef) (htA : A.trace = 1) (htB : B.trace = 1) :
    traceDistance (T A) (T B) ≤
      (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal := by
  let a := HermitianMatrix.ofMatrix (Fin D) A hA.isHermitian
  let b := HermitianMatrix.ofMatrix (Fin D) B hB.isHermitian
  let S := positiveHermitianLift T hT
  have ha : a ∈ interior (Cone[D] : Set (Herm[D])) :=
    (HermitianMatrix.mem_interior_psdCone_iff_posDef _ _).2 (by simpa [a] using hA)
  have hb : b ∈ interior (Cone[D] : Set (Herm[D])) :=
    (HermitianMatrix.mem_interior_psdCone_iff_posDef _ _).2 (by simpa [b] using hB)
  have hSa : HermitianMatrix.toMatrix _ (S a) = T A := by
    simp [S, a, toMatrix_positiveHermitianLift]
  have hSb : HermitianMatrix.toMatrix _ (S b) = T B := by
    simp [S, b, toMatrix_positiveHermitianLift]
  have hSa₀ : S a ∈ Cone[D'] := by
    rw [HermitianMatrix.mem_psdCone_iff, hSa]
    exact hT _ hA.posSemidef
  have hSb₀ : S b ∈ Cone[D'] := by
    rw [HermitianMatrix.mem_psdCone_iff, hSb]
    exact hT _ hB.posSemidef
  have htrace := HermitianMatrix.traceDistance_le_projectiveContractionFactor hSa₀ hSb₀
    (by rw [hSa, htr, htA]) (by rw [hSb, htr, htB])
  rw [hSa, hSb] at htrace
  apply htrace.trans (projectiveFactorReal_mono ?_)
  exact le_iSup_of_le ⟨a, ha⟩ (le_iSup_of_le ⟨b, hb⟩ le_rfl)

/-- The trace distance of any two channel outputs is bounded by the
tanh coefficient of the interior projective diameter. The inputs may
be singular, and no faithfulness of the outputs is required. -/
theorem traceDistance_map_le_projectiveDiameter
    {T : Mat[D] →ₗ[ℂ] Mat[D']} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {A B : Mat[D]} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htA : A.trace = 1) (htB : B.trace = 1) :
    traceDistance (T A) (T B) ≤
      (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal := by
  let _ : NeZero D := ⟨fun hD ↦ by
    subst D
    simp [trace] at htA⟩
  let e (n : ℕ) : ℝ := (1 / 2) * (1 / ((n : ℝ) + 1))
  have he₀ (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he₁ (n : ℕ) : e n < 1 := by
    have hd : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hi : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 hd
    dsimp [e]
    linarith
  let mix (n : ℕ) (X : Mat[D]) : Mat[D] :=
    ((1 - e n : ℝ) : ℂ) • X + (e n : ℂ) • maximallyMixedOn (dA := D)
  have hpd (n : ℕ) {X : Mat[D]} (hX : X.PosSemidef) : (mix n X).PosDef := by
    simpa only [mix, Complex.coe_smul] using
      PosDef.posSemidef_add (hX.smul (sub_nonneg.mpr (he₁ n).le))
        ((maximallyMixedOn_posDef (dA := D)).smul (he₀ n))
  have hmixtr (n : ℕ) {X : Mat[D]} (htX : X.trace = 1) : (mix n X).trace = 1 := by
    simp [mix, trace_add, trace_smul, htX, maximallyMixedOn_trace]
  have hlim : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero, e] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)
  have hcoef : Tendsto (fun n ↦ 1 - e n) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hlim
  have hlim' := hcoef.mul_const (traceDistance (T A) (T B))
  rw [one_mul] at hlim'
  apply le_of_tendsto' hlim'
  intro n
  have hb := traceDistance_map_le_of_posDef hT htr (hpd n hA) (hpd n hB)
    (hmixtr n htA) (hmixtr n htB)
  have hd : T (mix n A) - T (mix n B) = ((1 - e n : ℝ) : ℂ) • (T A - T B) := by
    simp only [mix, map_add, map_smul, add_sub_add_right_eq_sub, smul_sub]
  rw [traceDistance_eq_traceNorm, hd, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (he₁ n).le)] at hb
  rw [traceDistance_eq_traceNorm]
  linarith

/-- Wolf's Equation (8.92). For a positive trace-preserving linear map,
the trace-norm contraction on density-matrix differences is bounded by
the tanh of one quarter of its projective diameter, or one at infinity. -/
theorem traceNorm_map_sub_le_projectiveDiameter
    {T : Mat[D] →ₗ[ℂ] Mat[D']} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {A B : Mat[D]} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htA : A.trace = 1) (htB : B.trace = 1) :
    traceNorm (T A - T B) ≤ traceNorm (A - B) *
      (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal := by
  by_cases hAB : A = B
  · simp [hAB]
  have hZ : (A - B).IsHermitian := hA.isHermitian.sub hB.isHermitian
  have htZ : (A - B).trace = 0 := by rw [trace_sub, htA, htB, sub_self]
  obtain ⟨t, ht, P, Q, hP, htP, hQ, htQ, _, hPQ, hnorm⟩ :=
    exists_orthogonal_density_jordan_normalization hZ htZ (sub_ne_zero.mpr hAB)
  have hb := traceDistance_map_le_projectiveDiameter hT htr hP hQ htP htQ
  rw [traceDistance_eq_traceNorm] at hb
  have htNorm : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht]
  rw [hnorm, ← map_sub, hPQ, map_smul, map_sub, traceNorm_smul, htNorm]
  nlinarith only [mul_le_mul_of_nonneg_left hb ht.le]

end Matrix
