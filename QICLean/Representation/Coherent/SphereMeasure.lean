/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import QICLean.Representation.Coherent.Measure
public import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Representation.Coherent.CoherentLog
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import QICLean.Representation.Coherent.InjectionPoly
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Coherent measures on the unit sphere

The coherent measure of the area-law paper, `05-replicas.tex`, equation
`replicas:husimi`, and `06-transport.tex`, equation `transport:coherent-measure`
(lines 367--375), is the image of the Haar measure with density
`D_k Re Tr(ρ P_{U e_a,k})` under the literal map `U ↦ U e_a` to the unit sphere.

The measure is finite for every matrix. For a positive semidefinite matrix its
integrals agree with `realCoherentIntegral`; for a positive trace-one matrix supported on
the symmetric subspace its mass is one. The zero matrix gives the zero measure.
The definition uses `ENNReal.ofReal` and is total even outside the positive cone;
the identification with the real coherent integral is asserted on that cone.

The proofs are written from the paper; no Lean source was adapted.
-/

@[expose] public section

open Matrix MeasureTheory PermutationRepresentation
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace TensorPower

/-- The unit-vector domain of the coherent measures (`06-transport.tex`,
equation `transport:coherent-measure`). Its measurable structure is the inherited
Borel structure of finite-dimensional Euclidean space. -/
abbrev CoherentSphere (Ω : Type*) [Fintype Ω] :=
  {θ : EuclideanSpace ℂ Ω // ‖θ‖ = 1}

variable {Ω : Type*} [Fintype Ω]

instance : CompactSpace (CoherentSphere Ω) := by
  change CompactSpace ↥({θ : EuclideanSpace ℂ Ω | ‖θ‖ = 1} : Set _)
  apply isCompact_iff_compactSpace.mp
  have htop :
      (inferInstance : PseudoMetricSpace (EuclideanSpace ℂ Ω)).toUniformSpace.toTopologicalSpace =
        PiLp.topologicalSpace 2 (fun _ : Ω => ℂ) := by
    with_reducible_and_instances rfl
  have hs := isCompact_sphere (0 : EuclideanSpace ℂ Ω) 1
  rw [htop] at hs
  have hnorm :
      (@SeminormedAddCommGroup.toSeminormedAddGroup (EuclideanSpace ℂ Ω)
        (PiLp.seminormedAddCommGroup (2 : ℝ≥0∞) (fun _ : Ω => ℂ))).toNorm =
        @PiLp.instNorm (2 : ℝ≥0∞) Ω (fun _ : Ω => ℂ) inferInstance
          (fun _ => Complex.instNorm) := by
    with_reducible_and_instances rfl
  simp only [Metric.sphere, dist_zero_right] at hs
  rw [hnorm] at hs
  exact hs

/-- The ambient coordinates of a unit vector depend continuously on that vector. -/
theorem continuous_coherentSphere_coe :
    Continuous fun θ : CoherentSphere Ω => (fun x => θ.val x) :=
  (PiLp.continuous_ofLp 2 (fun _ : Ω => ℂ)).comp continuous_subtypeVal

variable [DecidableEq Ω]

/-- The literal Haar-to-sphere map `U ↦ U e_a` used in
`06-transport.tex`, equation `transport:coherent-measure`. -/
def coherentSphereMap (a : Ω) (U : unitaryGroup Ω ℂ) : CoherentSphere Ω := by
  refine ⟨(EuclideanSpace.equiv Ω ℂ).symm
    ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1), ?_⟩
  have h := re_star_dotProduct_self_eq_norm_sq
    ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1)
  rw [dotProduct_comm, dotProduct_star_unitary_mulVec_single] at h
  have hn := norm_nonneg ((EuclideanSpace.equiv Ω ℂ).symm
    ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1))
  change (1 : ℝ) = ‖(EuclideanSpace.equiv Ω ℂ).symm
    ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1)‖ ^ 2 at h
  nlinarith only [h, hn]

@[simp]
theorem coherentSphereMap_apply (a : Ω) (U : unitaryGroup Ω ℂ) (x : Ω) :
    (coherentSphereMap a U).val x = ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1) x := rfl

/-- The Haar-to-sphere map is continuous. -/
theorem continuous_coherentSphereMap (a : Ω) : Continuous (coherentSphereMap a) := by
  apply Continuous.subtype_mk
  exact (PiLp.continuous_toLp 2 (fun _ : Ω => ℂ)).comp (continuous_unitary_mulVec_single a)

/-- The real Haar density `D_k Re Tr(ρ P_{U e_a,k})` from
`06-transport.tex`, equation `transport:coherent-measure`. -/
def coherentDensity (k : ℕ) (a : Ω)
    (ρ : Matrix (Fin k → Ω) (Fin k → Ω) ℂ) (U : unitaryGroup Ω ℂ) : ℝ :=
  (symDim Ω k : ℝ) *
    (ρ * coherentProj k ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1)).trace.re

variable (k : ℕ) (a : Ω) (ρ : Matrix (Fin k → Ω) (Fin k → Ω) ℂ)

/-- The density is jointly continuous in the matrix and the unitary. -/
theorem continuous_coherentDensity_joint :
    Continuous fun z : Matrix (Fin k → Ω) (Fin k → Ω) ℂ × unitaryGroup Ω ℂ =>
      coherentDensity k a z.1 z.2 := by
  exact continuous_const.mul (Complex.continuous_re.comp
    ((continuous_fst.mul (continuous_coherentProj k
      ((continuous_unitary_mulVec_single a).comp continuous_snd))).matrix_trace))

/-- For a fixed matrix the coherent density is continuous on the compact unitary group. -/
theorem continuous_coherentDensity : Continuous (coherentDensity k a ρ) := by
  change Continuous fun U : unitaryGroup Ω ℂ => (symDim Ω k : ℝ) *
    (ρ * coherentProj k ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1)).trace.re
  have hP : Continuous fun U : unitaryGroup Ω ℂ =>
      coherentProj k ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1) :=
    continuous_coherentProj k (continuous_unitary_mulVec_single a)
  have htr : Continuous fun U : unitaryGroup Ω ℂ =>
      (ρ * coherentProj k ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1)).trace :=
    ((continuous_const : Continuous fun _ : unitaryGroup Ω ℂ => ρ).matrix_mul hP).matrix_trace
  exact continuous_const.mul (Complex.continuous_re.comp htr)

omit [DecidableEq Ω] in
/-- The real trace pairing of a positive semidefinite matrix with a coherent projector is
nonnegative. -/
theorem re_trace_mul_coherentProj_nonneg {k : ℕ}
    {ρ : Matrix (Fin k → Ω) (Fin k → Ω) ℂ} (hρ : ρ.PosSemidef) (θ : Ω → ℂ) :
    0 ≤ (ρ * coherentProj k θ).trace.re := by
  rw [coherentProj, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  exact (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg _)).1

/-- Positivity of the density follows from the quadratic-form characterization of
positive semidefiniteness, without requiring the two matrix factors to commute. -/
theorem coherentDensity_nonneg (hρ : ρ.PosSemidef) (U : unitaryGroup Ω ℂ) :
    0 ≤ coherentDensity k a ρ U :=
  mul_nonneg (Nat.cast_nonneg _) (re_trace_mul_coherentProj_nonneg hρ _)

/-- Compactness gives absolute integrability for every matrix, without positivity. -/
theorem integrable_coherentDensity : Integrable (coherentDensity k a ρ) (unitaryHaar Ω) :=
  (continuous_coherentDensity k a ρ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Moving the dimension factor into the integral gives the accepted real coherent
integral. This algebraic identity does not require positivity or integrability hypotheses. -/
theorem integral_coherentDensity_mul (f : (Ω → ℂ) → ℝ) :
    (∫ U, coherentDensity k a ρ U * f ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1)
      ∂(unitaryHaar Ω)) = realCoherentIntegral k a ρ f := by
  rw [realCoherentIntegral, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun U => by dsimp [coherentDensity]; ring

/-- The coherent measure is the literal weighted Haar pushforward to the unit
sphere (`06-transport.tex`, equation `transport:coherent-measure`). -/
def coherentMeasure : Measure (CoherentSphere Ω) :=
  Measure.map (coherentSphereMap a)
    ((unitaryHaar Ω).withDensity (fun U => ENNReal.ofReal (coherentDensity k a ρ U)))

/-- The coherent measure is finite for every matrix. -/
instance isFiniteMeasure_coherentMeasure : IsFiniteMeasure (coherentMeasure k a ρ) := by
  let : IsFiniteMeasure ((unitaryHaar Ω).withDensity
      (fun U => ENNReal.ofReal (coherentDensity k a ρ U))) :=
    isFiniteMeasure_withDensity_ofReal (integrable_coherentDensity k a ρ).hasFiniteIntegral
  unfold coherentMeasure
  infer_instance

/-- On a Borel set the coherent measure is the integral of the density over the
literal Haar preimage of that set. -/
theorem coherentMeasure_apply {s : Set (CoherentSphere Ω)} (hs : MeasurableSet s) :
    coherentMeasure k a ρ s =
      ∫⁻ U in coherentSphereMap a ⁻¹' s, ENNReal.ofReal (coherentDensity k a ρ U)
        ∂(unitaryHaar Ω) := by
  rw [coherentMeasure, Measure.map_apply (continuous_coherentSphereMap a).measurable hs,
    withDensity_apply _ ((continuous_coherentSphereMap a).measurable hs)]

/-- Continuous real symbols are integrable against the finite coherent measure. -/
theorem integrable_coherentMeasure {f : CoherentSphere Ω → ℝ} (hf : Continuous f) :
    Integrable f (coherentMeasure k a ρ) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integration against the literal coherent measure agrees with the accepted
real coherent integral for a positive semidefinite matrix. -/
theorem integral_coherentMeasure (hρ : ρ.PosSemidef)
    {f : (Ω → ℂ) → ℝ} (hf : Continuous f) :
    (∫ θ, f (fun x => θ.val x) ∂coherentMeasure k a ρ) =
      realCoherentIntegral k a ρ f := by
  have hfc : Continuous fun θ : CoherentSphere Ω => f (fun x => θ.val x) :=
    hf.comp continuous_coherentSphere_coe
  rw [coherentMeasure,
    integral_map_of_stronglyMeasurable (continuous_coherentSphereMap a).measurable
      hfc.stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_coherentDensity k a ρ).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun U => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (coherentDensity_nonneg k a ρ hρ _),
    smul_eq_mul, coherentSphereMap_apply]
  exact integral_coherentDensity_mul k a ρ f

/-- A positive trace-one state on the symmetric subspace gives mass one, as in
`06-transport.tex`, equation `transport:coherent-measure`. -/
theorem coherentMeasure_real_univ (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hsym : symProj (copyPerm Ω k) * ρ = ρ) :
    (coherentMeasure k a ρ).real Set.univ = 1 := by
  have h := integral_coherentMeasure k a ρ hρ (f := fun _ => 1) continuous_const
  simpa [realCoherentIntegral_one a htr hsym] using h

@[simp]
theorem coherentDensity_zero (U : unitaryGroup Ω ℂ) :
    coherentDensity k a (0 : Matrix (Fin k → Ω) (Fin k → Ω) ℂ) U = 0 := by
  simp [coherentDensity]

/-- The zero state has zero coherent measure, preserving the accepted totalized
inactive-leaf definition. -/
@[simp]
theorem coherentMeasure_zero :
    coherentMeasure k a (0 : Matrix (Fin k → Ω) (Fin k → Ω) ℂ) = 0 := by
  simp [coherentMeasure]

end TensorPower

namespace TensorPower

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The coherent integral of a nonnegative function against a positive semidefinite
matrix is nonnegative. -/
theorem realCoherentIntegral_nonneg {k : ℕ} (a : Ω)
    {ρ : Matrix (Fin k → Ω) (Fin k → Ω) ℂ} (hρ : ρ.PosSemidef) {f : (Ω → ℂ) → ℝ}
    (hf : ∀ θ, 0 ≤ f θ) : 0 ≤ realCoherentIntegral k a ρ f :=
  mul_nonneg (Nat.cast_nonneg _) (MeasureTheory.integral_nonneg fun _ =>
    mul_nonneg (hf _) (re_trace_mul_coherentProj_nonneg hρ _))

/-- The coherent integral against a positive semidefinite matrix is monotone in the symbol:
if `f ≤ g` pointwise for continuous `f` and `g`, then `ℋ_ρ(f) ≤ ℋ_ρ(g)`. The operator form is
`TensorPower.coherentAverage_mono`. -/
theorem realCoherentIntegral_mono (k : ℕ) (a : Ω)
    {ρ : Matrix (Fin k → Ω) (Fin k → Ω) ℂ} (hρ : ρ.PosSemidef)
    {f g : (Ω → ℂ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ θ, f θ ≤ g θ) :
    realCoherentIntegral k a ρ f ≤ realCoherentIntegral k a ρ g := by
  unfold realCoherentIntegral
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply integral_mono (integrable_realCoherentIntegral_integrand k a ρ hf)
    (integrable_realCoherentIntegral_integrand k a ρ hg)
  intro U
  exact mul_le_mul_of_nonneg_right (hfg _) (re_trace_mul_coherentProj_nonneg hρ _)

/-- The coherent integral of a finite sum of continuous symbols is the sum of the coherent
integrals, for every matrix. The complex-valued form, with symbols on the unitary group, is
`TensorPower.coherentIntegral_sum`. -/
theorem realCoherentIntegral_sum (k : ℕ) (a : Ω)
    (ρ : Matrix (Fin k → Ω) (Fin k → Ω) ℂ) {ι : Type*} (s : Finset ι)
    (f : ι → (Ω → ℂ) → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    realCoherentIntegral k a ρ (fun θ => ∑ i ∈ s, f i θ) =
      ∑ i ∈ s, realCoherentIntegral k a ρ (f i) := by
  unfold realCoherentIntegral
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun i hi => integrable_realCoherentIntegral_integrand k a ρ (hf i hi),
    Finset.mul_sum]

/-- The coherent integral is homogeneous in the symbol, `ℋ_ρ(c f) = c ℋ_ρ(f)`, for every
matrix and every symbol. -/
theorem realCoherentIntegral_const_mul (k : ℕ) (a : Ω)
    (ρ : Matrix (Fin k → Ω) (Fin k → Ω) ℂ) (c : ℝ) (f : (Ω → ℂ) → ℝ) :
    realCoherentIntegral k a ρ (fun θ => c * f θ) = c * realCoherentIntegral k a ρ f := by
  unfold realCoherentIntegral
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  ring

end TensorPower
