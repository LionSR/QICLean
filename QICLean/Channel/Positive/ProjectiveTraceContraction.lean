/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Algebra.Hermitian.MaximallyMixed
import QICLean.Analysis.Optimization.ProjectiveTraceGeometry
import QICLean.Analysis.TraceNorm.TraceNormContractivity
import QICLean.Spectral.Radius.TraceNormEigenvalueBound

/-!
# Trace-norm contraction from projective diameter

Wolf's Equation (8.92) bounds the trace-norm contraction of a positive
trace-preserving map by the projective diameter of its image. Mixing the
inputs with the same full-rank state allows the diameter over interior
inputs to bound the output trace distance for every input pair. Jordan
normalization of the input difference then supplies the multiplicative
trace-norm bound. The same coefficient controls all nonstationary
eigenvalues, including complex eigenvalues, and yields geometric bounds
for powers around a normalized fixed point.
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
  apply htrace.trans (ProperCone.projectiveContractionFactor_toReal_mono ?_)
  exact le_iSup_of_le ⟨a, ha⟩ (le_iSup_of_le ⟨b, hb⟩ le_rfl)

/-- The trace distance of two outputs of a positive trace-preserving map is
bounded by the tanh coefficient of the interior projective diameter. The inputs
may be singular, and no faithfulness of the outputs is required. -/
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

/-- The projective diameter coefficient bounds one-step contraction on
the entire traceless Hermitian space, not only density pairs. -/
theorem traceNorm_map_le_projectiveDiameter_of_traceless_hermitian
    {T : Mat[D] →ₗ[ℂ] Mat[D']} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) {H : Mat[D]} (hH : H.IsHermitian) (htH : H.trace = 0) :
    traceNorm (T H) ≤ traceNorm H *
      (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal := by
  by_cases hH₀ : H = 0
  · simp [hH₀]
  obtain ⟨t, ht, P, Q, hP, htP, hQ, htQ, _, hscale, hnorm⟩ :=
    exists_orthogonal_density_jordan_normalization hH htH hH₀
  have hb := traceDistance_map_le_projectiveDiameter hT htr hP hQ htP htQ
  rw [traceDistance_eq_traceNorm] at hb
  have htNorm : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht]
  rw [hnorm, hscale, map_smul, map_sub, traceNorm_smul, htNorm]
  nlinarith only [mul_le_mul_of_nonneg_left hb ht.le]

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
  rw [← map_sub]
  exact traceNorm_map_le_projectiveDiameter_of_traceless_hermitian hT htr
    (hA.isHermitian.sub hB.isHermitian) (by rw [trace_sub, htA, htB, sub_self])

private theorem rectangularTraceNorm_map_le_projectiveDiameter_of_traceless_hermitian
    {T : Mat[D] →ₗ[ℂ] Mat[D]} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) (H : Mat[D]) (hH : H.IsHermitian) (htH : H.trace = 0) :
    rectangularTraceNorm (T H) ≤
      (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal *
        rectangularTraceNorm H := by
  simpa only [rectangularTraceNorm_square, mul_comm] using
    traceNorm_map_le_projectiveDiameter_of_traceless_hermitian hT htr hH htH

/-- The modulus of every eigenvalue other than one is bounded by the
projective diameter coefficient. No complete positivity is required. -/
theorem norm_le_projectiveDiameter_of_ne_one_eigenvalue
    {T : Mat[D] →ₗ[ℂ] Mat[D]} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) {z : ℂ} (hz : z ≠ 1) (heig : Module.End.HasEigenvalue T z) :
    ‖z‖ ≤ (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal :=
  norm_le_of_ne_one_eigenvalue_of_traceNorm_contracts
    (fun _ hH => isHermitian_map_of_positive hT hH) htr ENNReal.toReal_nonneg
    (rectangularTraceNorm_map_le_projectiveDiameter_of_traceless_hermitian hT htr) hz heig

private theorem projectiveContractionFactor_toReal_lt_one {δ : ℝ≥0∞} (hδ : δ ≠ ⊤) :
    (ProperCone.projectiveContractionFactor δ).toReal < 1 := by
  have hnonneg : 0 ≤ Real.tanh (δ.toReal / 4) := by
    simpa only [zero_div, Real.tanh_zero] using
      Real.birkhoff_tanh_quarter_mono (a := 0) ENNReal.toReal_nonneg
  rw [ProperCone.projectiveContractionFactor, ite_eq_right hδ, ENNReal.toReal_ofReal hnonneg]
  exact Real.tanh_lt_one _

/-- Finite projective diameter puts every eigenvalue other than one
strictly inside the unit disc. -/
theorem norm_lt_one_of_ne_one_eigenvalue_of_projectiveDiameter_ne_top
    {T : Mat[D] →ₗ[ℂ] Mat[D]} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) (hδ : positiveMapProjectiveDiameter T hT ≠ ⊤)
    {z : ℂ} (hz : z ≠ 1) (heig : Module.End.HasEigenvalue T z) :
    ‖z‖ < 1 :=
  (norm_le_projectiveDiameter_of_ne_one_eigenvalue hT htr hz heig).trans_lt
    (projectiveContractionFactor_toReal_lt_one hδ)

/-- In finite projective diameter, a trace-one fixed point spans the
whole complex fixed space. A stationary state need not have full rank. -/
theorem fixedPoint_eq_trace_smul_of_projectiveDiameter_ne_top
    {T : Mat[D] →ₗ[ℂ] Mat[D]} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) (hδ : positiveMapProjectiveDiameter T hT ≠ ⊤)
    {σ X : Mat[D]} (htσ : σ.trace = 1) (hσ : T σ = σ) (hX : T X = X) :
    X = X.trace • σ := by
  let W := X - X.trace • σ
  have hW : T W = W := by
    simp only [W, map_sub, map_smul, hX, hσ]
  have hWtr : W.trace = 0 := by
    simp only [W, trace_sub, trace_smul, htσ, smul_eq_mul, mul_one, sub_self]
  have hW₀ : W = 0 := by
    by_contra hn
    have heig : Module.End.HasEigenvector T 1 W := ⟨by simpa only [Module.End.mem_eigenspace_iff,
      one_smul] using hW, hn⟩
    have h := norm_le_of_traceless_eigenvector_of_traceNorm_contracts
      (fun _ hH => isHermitian_map_of_positive hT hH) htr ENNReal.toReal_nonneg
      (rectangularTraceNorm_map_le_projectiveDiameter_of_traceless_hermitian hT htr) heig hWtr
    rw [norm_one] at h
    exact (not_lt_of_ge h) (projectiveContractionFactor_toReal_lt_one hδ)
  exact sub_eq_zero.mp hW₀

/-- The trace-norm estimate on differences of density matrices iterates
with the same rate and without a prefactor. -/
theorem traceNorm_pow_map_sub_le_projectiveDiameter
    {T : Mat[D] →ₗ[ℂ] Mat[D]} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {A B : Mat[D]} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htA : A.trace = 1) (htB : B.trace = 1) (k : ℕ) :
    traceNorm ((T ^ k) A - (T ^ k) B) ≤
      (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal ^ k *
        traceNorm (A - B) := by
  rw [← map_sub]
  have ht : (A - B).trace = 0 := by rw [trace_sub, htA, htB, sub_self]
  simpa only [rectangularTraceNorm_square] using
    rectangularTraceNorm_pow_apply_le_of_contracts_traceless_hermitian
      (fun _ hH => isHermitian_map_of_positive hT hH) htr ENNReal.toReal_nonneg
      (rectangularTraceNorm_map_le_projectiveDiameter_of_traceless_hermitian hT htr)
      k (hA.isHermitian.sub hB.isHermitian) ht

/-- Centering an arbitrary complex matrix at a trace-one fixed point
gives the geometric trace-norm bound, with prefactor two. -/
theorem traceNorm_pow_apply_sub_trace_smul_le_projectiveDiameter
    {T : Mat[D] →ₗ[ℂ] Mat[D]} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) {σ : Mat[D]}
    (htσ : σ.trace = 1) (hσ : T σ = σ) (X : Mat[D]) (k : ℕ) :
    traceNorm ((T ^ k) X - X.trace • σ) ≤
      (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal ^ k *
        (2 * traceNorm (X - X.trace • σ)) := by
  have hσpow : (T ^ k) σ = σ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, hσ]
  have ht : (X - X.trace • σ).trace = 0 := by
    rw [trace_sub, trace_smul, htσ, smul_eq_mul, mul_one, sub_self]
  have h := rectangularTraceNorm_pow_apply_le_of_contracts_traceless
    (fun _ hH => isHermitian_map_of_positive hT hH) htr ENNReal.toReal_nonneg
    (rectangularTraceNorm_map_le_projectiveDiameter_of_traceless_hermitian hT htr) k ht
  simpa only [rectangularTraceNorm_square, map_sub, map_smul, hσpow] using h

/-- There is no nontrivial length-two Jordan chain at eigenvalue one:
if the first residual is fixed, it must be zero. -/
theorem eq_fixed_of_sub_fixed_of_projectiveDiameter_ne_top
    {T : Mat[D] →ₗ[ℂ] Mat[D]} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) (hδ : positiveMapProjectiveDiameter T hT ≠ ⊤)
    {σ X : Mat[D]} (htσ : σ.trace = 1) (hσ : T σ = σ)
    (hX : T (T X - X) = T X - X) : T X = X := by
  have ht : (T X - X).trace = 0 := by rw [trace_sub, htr, sub_self]
  have h := fixedPoint_eq_trace_smul_of_projectiveDiameter_ne_top hT htr hδ htσ hσ hX
  rw [ht, zero_smul] at h
  exact sub_eq_zero.mp h

/-- Finite projective diameter gives trace-norm convergence of the
powers to the fixed line, with the input trace as its coefficient. -/
theorem tendsto_traceNorm_pow_apply_sub_trace_smul_of_projectiveDiameter_ne_top
    {T : Mat[D] →ₗ[ℂ] Mat[D]} (hT : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace) (hδ : positiveMapProjectiveDiameter T hT ≠ ⊤)
    {σ : Mat[D]} (htσ : σ.trace = 1) (hσ : T σ = σ) (X : Mat[D]) :
    Tendsto (fun k : ℕ => traceNorm ((T ^ k) X - X.trace • σ)) atTop (𝓝 0) := by
  let q := (ProperCone.projectiveContractionFactor (positiveMapProjectiveDiameter T hT)).toReal
  have hq : Tendsto (fun k : ℕ => q ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg
      (projectiveContractionFactor_toReal_lt_one hδ)
  refine squeeze_zero (g := fun k : ℕ => q ^ k * (2 * traceNorm (X - X.trace • σ)))
    (fun _ => traceNorm_nonneg _) (fun k => ?_) ?_
  · exact traceNorm_pow_apply_sub_trace_smul_le_projectiveDiameter hT htr htσ hσ X k
  · simpa only [zero_mul] using hq.mul_const (2 * traceNorm (X - X.trace • σ))

end Matrix
