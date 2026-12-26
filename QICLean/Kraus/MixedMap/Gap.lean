/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.MixedMap.GaugeRigidity
public import QICLean.Kraus.MixedMap.SpectralRadius
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import QICLean.Channel.Irreducible.Basic
import QICLean.Algebra.Matrix.MatrixKernelRigidity
import QICLean.Spectral.Radius.PowerDecay
import QICLean.Channel.FixedPoint.MeanErgodic.Cesaro
import QICLean.Channel.Irreducible.CollatzWielandt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Channel.Irreducible.Growth.KernelDescent
import QICLean.Channel.KrausMap.KrausMap

/-!
# Spectral gap for mixed finite-family maps

A modulus-one eigenvector of the mixed map of two irreducible trace-preserving finite matrix
families forces gauge-phase equivalence in equal dimension and equality of dimensions in the
rectangular case. Consequently, inequivalent square families and rectangular families of unequal
dimension have mixed spectral radius strictly below one. Their mixed-map powers tend to zero.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder BigOperators NNReal ENNReal Matrix.Norms.Operator

namespace Kraus

variable {ι : Type*} [Fintype ι] {D D₁ D₂ : ℕ}

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  ContinuousLinearMap.toNormedAddCommGroup
  ContinuousLinearMap.toNormedRing
  ContinuousLinearMap.toNormedAlgebra

/-- Gauge-phase equivalence of two square finite matrix families, expressed by an invertible
intertwiner. -/
def GaugePhaseEquiv
    (A B : ι → Matrix (Fin D) (Fin D) ℂ) : Prop :=
  ∃ (X Xinv : Matrix (Fin D) (Fin D) ℂ) (μ : ℂ),
    X * Xinv = 1 ∧ Xinv * X = 1 ∧ ‖μ‖ = 1 ∧
      ∀ i : ι, A i * X = μ • X * B i

omit [Fintype ι] in
/-- Undoing invertible gauges turns an intertwiner of the gauged families into an intertwiner of
the original families. -/
private lemma mul_ungauge_eq_of_gauged_intertwining
    {A : ι → Matrix (Fin D₁) (Fin D₁) ℂ} {B : ι → Matrix (Fin D₂) (Fin D₂) ℂ}
    {SA : Matrix (Fin D₁) (Fin D₁) ℂ} {SB : Matrix (Fin D₂) (Fin D₂) ℂ}
    {X : Matrix (Fin D₁) (Fin D₂) ℂ} {μ : ℂ}
    (hSA : IsUnit SA.det) (hSB : IsUnit SB.det)
    (hInter : ∀ i, gaugeFamily SA A i * X = μ • X * gaugeFamily SB B i) (i : ι) :
    A i * (SA * X * SB⁻¹) = μ • (SA * X * SB⁻¹) * B i := by
  have h := congrArg (fun T ↦ SA * T * SB⁻¹) (hInter i)
  simpa only [gaugeFamily_apply, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_nonsing_inv_cancel_left _ _ hSA, Matrix.mul_nonsing_inv _ hSB,
    Matrix.mul_one] using h

omit [Fintype ι] in
/-- Generic square gauge construction: once the gauged intertwiner is invertible, it upgrades to
gauge-phase equivalence for the original tensors. -/
theorem gaugePhaseEquiv_of_gauged_intertwining
    (A B : ι → Matrix (Fin D) (Fin D) ℂ)
    (SA SB X' : Matrix (Fin D) (Fin D) ℂ) (μ : ℂ)
    (hSA_det : SA.det ≠ 0) (hSB_det : SB.det ≠ 0)
    (hX'_u : IsUnit X'.det) (hμ : ‖μ‖ = 1)
    (hInter : ∀ i : ι,
      gaugeFamily SA A i * X' = μ • X' * gaugeFamily SB B i) :
    GaugePhaseEquiv A B := by
  have hSA_u : IsUnit SA.det := Ne.isUnit hSA_det
  have hSB_u : IsUnit SB.det := Ne.isUnit hSB_det
  refine ⟨SA * X' * SB⁻¹, SB * X'⁻¹ * SA⁻¹, μ, ?_, ?_, hμ,
    mul_ungauge_eq_of_gauged_intertwining hSA_u hSB_u hInter⟩
  · simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ hSB_u,
      Matrix.mul_nonsing_inv_cancel_left _ _ hX'_u, Matrix.mul_nonsing_inv _ hSA_u]
  · simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ hSA_u,
      Matrix.nonsing_inv_mul_cancel_left _ _ hX'_u, Matrix.mul_nonsing_inv _ hSB_u]

/-- An irreducible trace-preserving family has a positive definite fixed point `S * Sᴴ` with `S`
invertible. -/
private lemma exists_isUnit_det_mapLM_mul_conjTranspose_eq [NeZero D]
    (A : ι → Matrix (Fin D) (Fin D) ℂ)
    (hA_irr : IsIrreducibleMap (mapLM A)) (hA_tp : IsTP A) :
    ∃ S : Matrix (Fin D) (Fin D) ℂ,
      IsUnit S.det ∧ (S * Sᴴ).PosDef ∧ mapLM A (S * Sᴴ) = S * Sᴴ := by
  obtain ⟨ρ, hρ_psd, hρ_ne, hρ_fix⟩ :=
    IsPositiveMap.exists_posSemidef_fixedPoint (mapLM A)
      (isPositiveMap_mapLM A) (isTracePreservingMap_mapLM_of_isTP A hA_tp) (NeZero.pos D)
  have hρ_pd : ρ.PosDef :=
    posDef_of_posSemidef_eigenvector_irreducible
      (mapLM A) (isPositiveMap_mapLM A) hA_irr ρ 1 hρ_psd hρ_ne (by simpa using hρ_fix)
  obtain ⟨S, hS, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hρ_pd.isStrictlyPositive
  rw [Matrix.star_eq_conjTranspose] at hρ_pd hρ_fix
  refine ⟨Sᴴ, ?_, ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).1 ((Matrix.isUnit_conjTranspose S).2 hS)
  · rw [Matrix.conjTranspose_conjTranspose]
    exact ⟨hρ_pd, hρ_fix⟩

/-- Let `S * Sᴴ` be a positive definite fixed point of an irreducible family `A`. A nonzero
matrix `X` that intertwines the gauged family with a unital family has `X * Xᴴ` a nonzero multiple
of the identity: both `S * Sᴴ` and `S * (X * Xᴴ) * Sᴴ` are fixed points of `A`. -/
private lemma exists_self_mul_conjTranspose_eq_smul_one [NeZero D₁]
    {A : ι → Matrix (Fin D₁) (Fin D₁) ℂ} {B : ι → Matrix (Fin D₂) (Fin D₂) ℂ}
    {S : Matrix (Fin D₁) (Fin D₁) ℂ} {X : Matrix (Fin D₁) (Fin D₂) ℂ} {μ : ℂ}
    (hA_irr : IsIrreducibleMap (mapLM A)) (hS : IsUnit S.det)
    (hS_pd : (S * Sᴴ).PosDef) (hS_fix : mapLM A (S * Sᴴ) = S * Sᴴ)
    (hB : IsUnital B) (hInter : ∀ i, gaugeFamily S A i * X = μ • X * B i)
    (hμ : ‖μ‖ = 1) (hX : X ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ X * Xᴴ = c • (1 : Matrix (Fin D₁) (Fin D₁) ℂ) := by
  have hfix : mapLM A (S * (X * Xᴴ) * Sᴴ) = S * (X * Xᴴ) * Sᴴ :=
    mapLM_congruence_fixedPoint_of_gauge_fixedPoint A S (X * Xᴴ) hS
      (mapLM_self_mul_conjTranspose_fixed_of_intertwining (gaugeFamily S A) B X μ hB hInter hμ)
  obtain ⟨c, hc⟩ :=
    eigenvector_eq_smul_of_irreducible_positive
      (mapLM A) (isPositiveMap_mapLM A) hA_irr zero_le_one
      hS_pd (by simpa using hS_fix) (by simpa using hfix)
  have hXX := Matrix.ungauge_scalar_of_conjugated_scalar S (X * Xᴴ) c hS hc
  refine ⟨c, ?_, hXX⟩
  rintro rfl
  exact hX (Matrix.self_mul_conjTranspose_eq_zero.mp (by rw [hXX, zero_smul]))

/-- A modulus-one eigenvector of the mixed map of two irreducible trace-preserving families gives
an invertible, a priori rectangular, intertwiner of the two families. -/
private theorem exists_invertible_intertwiner_of_mixedMapLM_eigenvector [NeZero D₁] [NeZero D₂]
    (A : ι → Matrix (Fin D₁) (Fin D₁) ℂ) (B : ι → Matrix (Fin D₂) (Fin D₂) ℂ)
    (hA_irr : IsIrreducibleMap (mapLM A)) (hB_irr : IsIrreducibleMap (mapLM B))
    (hA_tp : IsTP A) (hB_tp : IsTP B)
    (X : Matrix (Fin D₁) (Fin D₂) ℂ) (μ : ℂ)
    (hFX : mixedMapLM A B X = μ • X) (hμ : ‖μ‖ = 1) (hX : X ≠ 0) :
    ∃ (Y : Matrix (Fin D₁) (Fin D₂) ℂ) (Yinv : Matrix (Fin D₂) (Fin D₁) ℂ),
      Y * Yinv = 1 ∧ Yinv * Y = 1 ∧ ∀ i, A i * Y = μ • Y * B i := by
  obtain ⟨SA, hSA, hSA_pd, hSA_fix⟩ := exists_isUnit_det_mapLM_mul_conjTranspose_eq A hA_irr hA_tp
  obtain ⟨SB, hSB, hSB_pd, hSB_fix⟩ := exists_isUnit_det_mapLM_mul_conjTranspose_eq B hB_irr hB_tp
  obtain ⟨hA_unital, hB_unital, hX', hInter1, hInter2⟩ :=
    gauged_intertwining_of_mixedMapLM_eigenvector A B SA SB _ _ hSA.ne_zero hSB.ne_zero rfl rfl
      hSA_fix hSB_fix hA_tp hB_tp X μ hFX hμ hX
  set Z := gaugeMixedEigenvector SA SB X
  have hInter1' (i : ι) : gaugeFamily SB B i * Zᴴ = star μ • Zᴴ * gaugeFamily SA A i := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, Matrix.smul_mul] using
        congrArg Matrix.conjTranspose (hInter1 i)
  obtain ⟨a, ha, hZZ⟩ := exists_self_mul_conjTranspose_eq_smul_one
    hA_irr hSA hSA_pd hSA_fix hB_unital hInter2 hμ hX'
  obtain ⟨b, hb, hZZ'⟩ := exists_self_mul_conjTranspose_eq_smul_one
    hB_irr hSB hSB_pd hSB_fix hA_unital hInter1' (by rwa [norm_star])
      (Matrix.conjTranspose_eq_zero.not.2 hX')
  rw [Matrix.conjTranspose_conjTranspose] at hZZ'
  obtain rfl : a = b := by
    have h : a • Z = b • Z := by
      rw [← Matrix.one_mul Z, ← Matrix.smul_mul, ← hZZ, Matrix.mul_assoc, hZZ', Matrix.mul_smul,
        Matrix.mul_one, Matrix.one_mul]
    exact smul_left_injective ℂ hX' h
  refine ⟨SA * Z * SB⁻¹, SB * (a⁻¹ • Zᴴ) * SA⁻¹, ?_, ?_,
    mul_ungauge_eq_of_gauged_intertwining hSA hSB hInter2⟩
  · calc SA * Z * SB⁻¹ * (SB * (a⁻¹ • Zᴴ) * SA⁻¹) = a⁻¹ • (SA * (Z * Zᴴ) * SA⁻¹) := by
          simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hSB,
            Matrix.mul_smul, Matrix.smul_mul]
      _ = 1 := by
          rw [hZZ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
            Matrix.mul_nonsing_inv _ hSA, inv_smul_smul₀ ha]
  · calc SB * (a⁻¹ • Zᴴ) * SA⁻¹ * (SA * Z * SB⁻¹) = a⁻¹ • (SB * (Zᴴ * Z) * SB⁻¹) := by
          simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hSA,
            Matrix.mul_smul, Matrix.smul_mul]
      _ = 1 := by
          rw [hZZ', Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
            Matrix.mul_nonsing_inv _ hSB, inv_smul_smul₀ ha]

section SameDimension

/-- A nonzero modulus-one mixed-map eigenvector forces gauge-phase equivalence of two
irreducible trace-preserving square families. -/
theorem modulus_one_mixedMapLM_eigenvector_implies_gauge_of_irreducible_TP [NeZero D]
    (A B : ι → Matrix (Fin D) (Fin D) ℂ) (X : Matrix (Fin D) (Fin D) ℂ) (μ : ℂ)
    (hA_irr : IsIrreducibleMap (mapLM A))
    (hB_irr : IsIrreducibleMap (mapLM B))
    (hA_tp : IsTP A)
    (hB_tp : IsTP B)
    (hFX : mixedMapLM A B X = μ • X)
    (hμ : ‖μ‖ = 1) (hX : X ≠ 0) :
    GaugePhaseEquiv A B := by
  obtain ⟨Y, Yinv, h1, h2, h⟩ := exists_invertible_intertwiner_of_mixedMapLM_eigenvector
    A B hA_irr hB_irr hA_tp hB_tp X μ hFX hμ hX
  exact ⟨Y, Yinv, μ, h1, h2, hμ, h⟩

/--
**Strict mixed-transfer-operator gap** for distinct irreducible left-canonical blocks
of the same bond dimension.
-/
theorem mixedMapSpectralRadius_lt_one_of_irreducible_TP
    (A B : ι → Matrix (Fin D) (Fin D) ℂ)
    (hA_irr : IsIrreducibleMap (mapLM A))
    (hB_irr : IsIrreducibleMap (mapLM B))
    (hA_tp : IsTP A)
    (hB_tp : IsTP B)
    (hAB : ¬ GaugePhaseEquiv A B) :
    mixedMapSpectralRadius A B < 1 := by
  rcases eq_or_ne D 0 with rfl | hD
  · exact absurd ⟨1, 1, 1, mul_one _, one_mul _, norm_one, fun i ↦ Subsingleton.elim _ _⟩ hAB
  have : NeZero D := ⟨hD⟩
  refine spectralRadius_lt_one_of_eigenvalues_lt_one (mixedMapLM A B) fun μ hμ ↦ ?_
  refine lt_of_le_of_ne (eigenvalue_norm_le_one_mixedMapLM_of_isTP A B hA_tp hB_tp μ hμ)
    fun hμ_one ↦ hAB ?_
  obtain ⟨X, hX⟩ := hμ.exists_hasEigenvector
  exact modulus_one_mixedMapLM_eigenvector_implies_gauge_of_irreducible_TP
    A B X μ hA_irr hB_irr hA_tp hB_tp hX.apply_eq_smul hμ_one hX.2

/-- If the mixed transfer spectral radius of two irreducible left-canonical tensors is at least
`1`, then the tensors are gauge-phase equivalent. -/
theorem modulus_one_mixedMapSpectralRadius_implies_gauge
    (A B : ι → Matrix (Fin D) (Fin D) ℂ)
    (hA_irr : IsIrreducibleMap (mapLM A))
    (hB_irr : IsIrreducibleMap (mapLM B))
    (hA_tp : IsTP A)
    (hB_tp : IsTP B)
    (hsr : mixedMapSpectralRadius A B ≥ 1) :
    GaugePhaseEquiv A B :=
  by_contra fun hAB ↦ hsr.not_gt
    (mixedMapSpectralRadius_lt_one_of_irreducible_TP A B hA_irr hB_irr hA_tp hB_tp hAB)

/-- If a mixed finite-family map has spectral radius below one, its powers converge pointwise
to zero. -/
theorem mixedMapLM_pow_tendsto_zero_of_spectralRadius_lt_one
    (A : ι → Matrix (Fin D₁) (Fin D₁) ℂ)
    (B : ι → Matrix (Fin D₂) (Fin D₂) ℂ)
    (h : mixedMapSpectralRadius A B < 1)
    (X : Matrix (Fin D₁) (Fin D₂) ℂ) :
    Filter.Tendsto (fun n => ((mixedMapLM A B) ^ n) X)
      Filter.atTop (nhds 0) := by
  obtain ⟨C, r, -, hr0, hr1, hbound⟩ := geometric_apply_bound_of_spectralRadius_lt_one
    (Module.End.toContinuousLinearMap (Matrix (Fin D₁) (Fin D₂) ℂ) (mixedMapLM A B)) h
  refine squeeze_zero_norm (a := fun n ↦ C * r ^ n * ‖X‖) (fun n ↦ ?_) ?_
  · have happly := hbound n X
    rwa [← map_pow] at happly
  · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C).mul_const ‖X‖

/-- Mixed-map iterates decay for inequivalent irreducible trace-preserving families. -/
theorem mixedMapLM_pow_tendsto_zero_of_irreducible_TP
    (A B : ι → Matrix (Fin D) (Fin D) ℂ)
    (hA_irr : IsIrreducibleMap (mapLM A))
    (hB_irr : IsIrreducibleMap (mapLM B))
    (hA_tp : IsTP A)
    (hB_tp : IsTP B)
    (hAB : ¬ GaugePhaseEquiv A B)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    Filter.Tendsto (fun n => ((mixedMapLM A B) ^ n) X)
      Filter.atTop (nhds 0) :=
  mixedMapLM_pow_tendsto_zero_of_spectralRadius_lt_one A B
    (mixedMapSpectralRadius_lt_one_of_irreducible_TP
      A B hA_irr hB_irr hA_tp hB_tp hAB) X

end SameDimension

/--
**Rectangular strict transfer-operator gap** for irreducible left-canonical blocks
of different bond sizes: a modulus-one eigenvector of the mixed map would give an invertible
rectangular intertwiner.
-/
theorem mixedMapSpectralRadius_lt_one_of_dim_ne_of_irreducible_TP
    [NeZero D₁] [NeZero D₂]
    (A : ι → Matrix (Fin D₁) (Fin D₁) ℂ)
    (B : ι → Matrix (Fin D₂) (Fin D₂) ℂ)
    (hA_irr : IsIrreducibleMap (mapLM A))
    (hB_irr : IsIrreducibleMap (mapLM B))
    (hA_tp : IsTP A)
    (hB_tp : IsTP B)
    (hD : D₁ ≠ D₂) :
    mixedMapSpectralRadius A B < 1 := by
  refine spectralRadius_lt_one_of_eigenvalues_lt_one (mixedMapLM A B) fun μ hμ ↦ ?_
  refine lt_of_le_of_ne (eigenvalue_norm_le_one_mixedMapLM_of_isTP A B hA_tp hB_tp μ hμ)
    fun hμ_one ↦ hD ?_
  obtain ⟨X, hX⟩ := hμ.exists_hasEigenvector
  obtain ⟨Y, Yinv, h1, h2, -⟩ := exists_invertible_intertwiner_of_mixedMapLM_eigenvector
    A B hA_irr hB_irr hA_tp hB_tp X μ hX.apply_eq_smul hμ_one hX.2
  simpa using Matrix.square_of_invertible Y Yinv h1 h2

/-- The trace of mixed-map iterates tends to zero for inequivalent irreducible
trace-preserving families. -/
theorem cross_correlation_tendsto_zero
    (A B : ι → Matrix (Fin D) (Fin D) ℂ)
    (hA_irr : IsIrreducibleMap (mapLM A))
    (hB_irr : IsIrreducibleMap (mapLM B))
    (hA_tp : IsTP A) (hB_tp : IsTP B)
    (hAB : ¬ GaugePhaseEquiv A B)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    Filter.Tendsto (fun N => Matrix.trace (((mixedMapLM A B) ^ N) X))
      Filter.atTop (nhds 0) := by
  simpa [Function.comp_def] using
    ((continuous_id.matrix_trace (R := ℂ) (n := Fin D)).tendsto 0).comp
      (mixedMapLM_pow_tendsto_zero_of_irreducible_TP A B hA_irr hB_irr hA_tp hB_tp hAB X)

/-- The trace of every iterate at a fixed point equals the original trace. -/
theorem self_correlation_persists
    (A : ι → Matrix (Fin D) (Fin D) ℂ)
    (ρ : Matrix (Fin D) (Fin D) ℂ)
    (hfp : mapLM A ρ = ρ) :
    ∀ N : ℕ, Matrix.trace (((mapLM A) ^ N) ρ) = Matrix.trace ρ := by
  intro N
  suffices hfix : ((mapLM A) ^ N) ρ = ρ by rw [hfix]
  induction N with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, hfp]

end Kraus
