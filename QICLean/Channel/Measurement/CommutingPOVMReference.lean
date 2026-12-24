/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.POVM.ProjectiveDiameter
public import QICLean.Channel.Positive.BasisMeasurePrepareReplacement
public import QICLean.Channel.Positive.TransposeDepolarizingReference
public import QICLean.Channel.KrausMap.KrausCPTP
import QICLean.Channel.KrausMap.LocalizedKrausCPTP
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# Commuting measurement readout with a reference

An untouched reference does not increase the worst replacement error of a finite
readout with pairwise commuting effects. A common eigenbasis turns the readout into
a basis measurement followed by preparation of classical output distributions.
This argument permits an arbitrary complex replacement matrix and also applies to
signed commuting Hermitian effect families.
-/

@[expose] public section

open Matrix
open scoped BigOperators ComplexOrder Kronecker Matrix

noncomputable section

local notation "Mat " m:max => Matrix (Fin m) (Fin m) ℂ
local notation "Joint " d:max r:max => Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ

namespace Matrix

variable {a b d n r : ℕ}

/-- The uniform replacement error bound over joint states with reference dimension `r`. -/
def ReferenceReplacementBound (r : ℕ) (T : Mat a →ₗ[ℂ] Mat b) (ζ : Mat b) (C : ℝ) : Prop :=
  ∀ X : Joint a r, X.PosSemidef → X.trace = 1 →
    traceNorm (tensorMapId T X - tensorMapId (tracePrepareMap (α := Fin a) ζ) X) ≤ C

/-- Preprocessing by a channel preserves a uniform reference replacement bound. -/
theorem ReferenceReplacementBound.comp_channel
    {T : Mat a →ₗ[ℂ] Mat b} {ζ : Mat b} {C : ℝ}
    (h : ReferenceReplacementBound r T ζ C) {S : Mat d →ₗ[ℂ] Mat a}
    (hS : IsChannel S) : ReferenceReplacementBound r (T.comp S) ζ C := by
  intro X hX htr
  let Y : Joint a r := tensorMapId S X
  have hSY := tensorMapIdLM_isChannel (δ := Fin r) hS
  have hy : Y.PosSemidef :=
    tensorMapId_posSemidef_of_isCPMap hS.cp hX
  have hyt : Y.trace = 1 := (hSY.tp X).trans htr
  have hrep : (tracePrepareMap (α := Fin a) ζ).comp S =
      tracePrepareMap (α := Fin d) ζ := by
    ext1 Z
    simp only [LinearMap.comp_apply, tracePrepareMap_apply, hS.tp Z]
  have hcomp (F : Mat a →ₗ[ℂ] Mat b) :
      tensorMapId (F.comp S) X = tensorMapId F Y :=
    DFunLike.congr_fun (tensorMapIdLM_comp (δ := Fin r) S F) X
  rw [hcomp T, ← hrep, hcomp _]
  exact h Y hy hyt

/-- A unitary change of inputs leaves every finite-reference uniform bound unchanged. -/
theorem referenceReplacementBound_comp_unitary_iff
    (T : Mat d →ₗ[ℂ] Mat b) (ζ : Mat b) (C : ℝ) (U : Mat d)
    (hU : Uᴴ * U = 1) (hV : U * Uᴴ = 1) :
    ReferenceReplacementBound r (T.comp (singleKrausMap U)) ζ C ↔
      ReferenceReplacementBound r T ζ C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_channel (singleKrausMap_isChannel U hU)⟩
  have hh := h.comp_channel (singleKrausMap_isChannel Uᴴ
    (show (Uᴴ)ᴴ * Uᴴ = 1 by simpa only [conjTranspose_conjTranspose] using hV))
  have heq : (T.comp (singleKrausMap U)).comp (singleKrausMap Uᴴ) = T := by
    apply LinearMap.ext
    intro X
    simp only [LinearMap.comp_apply, singleKrausMap_apply, conjTranspose_conjTranspose]
    apply congrArg T
    calc
      U * (Uᴴ * X * U) * Uᴴ = (U * Uᴴ) * X * (U * Uᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = X := by simp only [hV, Matrix.one_mul, Matrix.mul_one]
  rwa [heq] at hh

/-- The measure-and-prepare map formed by pairing effects with preparation matrices.
Linearity does not require either family to consist of positive matrices. -/
def finiteMeasurePrepare (F : Fin n → Mat d) (σ : Fin n → Mat b) : Mat d →ₗ[ℂ] Mat b where
  toFun X := ∑ i, (F i * X).trace • σ i
  map_add' X Y := by simp only [Matrix.mul_add, trace_add, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, RingHom.id_apply, mul_smul,
      Finset.smul_sum]

private theorem trace_mul_eq_sum_in_diagonal_basis
    (F U : Mat d) (c : Fin d → ℂ) (hdiag : F = U * diagonal c * Uᴴ) (X : Mat d) :
    (F * X).trace = ∑ j, (Uᴴ * X * U) j j * c j := by
  rw [hdiag, Matrix.mul_assoc (U * diagonal c), trace_mul_comm (U * diagonal c),
    ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, mul_diagonal]

/-- Diagonalized effects give a basis measurement with new preparations equal to
linear combinations of the old preparations, using one eigenvalue per effect. -/
theorem finiteMeasurePrepare_eq_basisMeasurePrepare_comp_of_diagonalization
    (F : Fin n → Mat d) (σ : Fin n → Mat b) (U : Mat d) (c : Fin n → Fin d → ℂ)
    (hdiag : ∀ i, F i = U * diagonal (c i) * Uᴴ) :
    finiteMeasurePrepare F σ =
      (basisMeasurePrepare fun j ↦ ∑ i, c i j • σ i).comp (singleKrausMap Uᴴ) := by
  ext1 X
  change (∑ i, (F i * X).trace • σ i) = _
  rw [LinearMap.comp_apply, singleKrausMap_apply, conjTranspose_conjTranspose,
    basisMeasurePrepare_apply]
  simp only [fun i ↦ trace_mul_eq_sum_in_diagonal_basis (F i) U (c i) (hdiag i) X,
    Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- The diagonal readout prepares the coordinate projection labelled by the outcome. -/
theorem effectReadoutMap_eq_finiteMeasurePrepare (F : Fin n → Mat d) :
    effectReadoutMap F = finiteMeasurePrepare F (fun i ↦ single i i 1) := by
  ext1 X
  rw [effectReadoutMap_apply]
  change diagonal (fun i ↦ (F i * X).trace) =
    ∑ i, (F i * X).trace • single i i 1
  ext i j
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq, Matrix.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  · rw [diagonal_apply_ne _ hij, Matrix.sum_apply]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have hk : ¬(k = i ∧ k = j) := fun h ↦ hij (h.1.symm.trans h.2)
    have hs : single k k (1 : ℂ) i j = 0 := Matrix.single_apply_of_ne k k 1 i j hk
    simp only [Matrix.smul_apply, hs, smul_zero]

/-- On a product input, a trace-one reference state contributes no additional
factor to the replacement error. -/
theorem traceNorm_sub_replacement_le_of_referenceReplacementBound [NeZero r]
    {T : Mat d →ₗ[ℂ] Mat n} {ζ : Mat n} {C : ℝ}
    (h : ReferenceReplacementBound r T ζ C) {P : Mat d} (hP : P ∈ densityMatrices d) :
    traceNorm (T P - ζ) ≤ C := by
  let R : Mat r := single (0 : Fin r) 0 1
  have hR : R ∈ densityMatrices r := single_mem_densityMatrices _
  have hh := h (P ⊗ₖ R) (hP.1.kronecker hR.1) (by rw [trace_kronecker, hP.2, hR.2, mul_one])
  rw [tensorMapId_kronecker, tensorMapId_kronecker, tracePrepareMap_apply, hP.2, one_smul,
    show T P ⊗ₖ R - ζ ⊗ₖ R = (T P - ζ) ⊗ₖ R from by
      ext x y
      simp only [kroneckerMap_apply, Matrix.sub_apply, sub_mul],
    traceNorm_kronecker,
    traceNorm_eq_re_trace_of_posSemidef hR.1, hR.2, Complex.one_re, mul_one] at hh
  exact hh

/-- A measure-and-prepare map with commuting Hermitian effects has the same
uniform replacement bounds with and without a nonempty finite reference, even
for signed effects, arbitrary preparations and an arbitrary complex center. -/
theorem referenceReplacementBound_finiteMeasurePrepare_iff_of_commute [NeZero r]
    (F : Fin n → Mat d) (hF : ∀ i, (F i).IsHermitian)
    (hc : ∀ i j, Commute (F i) (F j)) (τ : Fin n → Mat b) (ζ : Mat b) (C : ℝ) :
    ReferenceReplacementBound r (finiteMeasurePrepare F τ) ζ C ↔
      ∀ P ∈ densityMatrices d, traceNorm (finiteMeasurePrepare F τ P - ζ) ≤ C := by
  refine ⟨fun h P hP ↦ traceNorm_sub_replacement_le_of_referenceReplacementBound h hP, fun h ↦ ?_⟩
  obtain ⟨U, c, hU, hV, hd⟩ := exists_unitary_diagonal_of_pairwise_commute F hF hc
  let σ : Fin d → Mat b := fun j ↦ ∑ i, (c i j : ℂ) • τ i
  have heq : finiteMeasurePrepare F τ = (basisMeasurePrepare σ).comp (singleKrausMap Uᴴ) :=
    finiteMeasurePrepare_eq_basisMeasurePrepare_comp_of_diagonalization F τ U _ hd
  have hB (j : Fin d) : traceNorm (σ j - ζ) ≤ C := by
    let P : Mat d := single j j 1
    let Q := singleKrausMap U P
    have hp : P ∈ densityMatrices d := single_mem_densityMatrices j
    have hu := singleKrausMap_isChannel U hU
    have hq : Q ∈ densityMatrices d :=
      ⟨hu.cp.map_posSemidef hp.1, (hu.tp P).trans hp.2⟩
    have hq' : singleKrausMap Uᴴ Q = P := by
      simp only [Q, singleKrausMap_apply, conjTranspose_conjTranspose]
      calc
        Uᴴ * (U * P * Uᴴ) * U = (Uᴴ * U) * P * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
        _ = P := by simp only [hU, Matrix.one_mul, Matrix.mul_one]
    have hj := h Q hq
    simpa only [heq, LinearMap.comp_apply, hq', P, basisMeasurePrepare_single] using hj
  rw [heq, referenceReplacementBound_comp_unitary_iff (r := r) (basisMeasurePrepare σ) ζ C Uᴴ
    (by simpa only [conjTranspose_conjTranspose] using hV)
    (by simpa only [conjTranspose_conjTranspose] using hU)]
  exact (basisMeasurePrepare_reference_replacement_le_iff σ ζ C).mpr hB

end Matrix

namespace POVM

variable {d n r : ℕ}

/-- For a POVM with pairwise commuting effects, replacing the readout by any
fixed matrix has the same worst-case error on ordinary states and on states
with a nonempty finite untouched reference. This holds for each candidate
center, so it remains true when the center is optimized over any common set. -/
theorem referenceReplacementBound_iff_of_commute [NeZero r]
    (E : POVM d n) (hc : ∀ i j, Commute (E.ops i) (E.ops j)) (ζ : Mat n) (C : ℝ) :
    Matrix.ReferenceReplacementBound r (effectReadoutMap E.ops) ζ C ↔
      ∀ P ∈ densityMatrices d, traceNorm (effectReadoutMap E.ops P - ζ) ≤ C := by
  rw [effectReadoutMap_eq_finiteMeasurePrepare]
  exact referenceReplacementBound_finiteMeasurePrepare_iff_of_commute E.ops
    (fun i ↦ (E.posSemidef i).isHermitian) hc _ ζ C

/-- For commuting readouts with matching input and output dimensions, a density
replacement achieves a uniform bound for all references exactly when it can
achieve the same bound on ordinary density inputs. -/
theorem isReferenceReplacementBound_iff_of_commute
    (E : POVM d d) (hc : ∀ i j, Commute (E.ops i) (E.ops j)) (C : ℝ) :
    IsReferenceReplacementBound (effectReadoutMap E.ops) C ↔
      ∃ ζ ∈ densityMatrices d, ∀ P ∈ densityMatrices d,
        traceNorm (effectReadoutMap E.ops P - ζ) ≤ C := by
  constructor
  · rintro ⟨ζ, hζ, h⟩
    exact ⟨ζ, hζ, (E.referenceReplacementBound_iff_of_commute (r := 1) hc ζ C).mp (h 1)⟩
  · rintro ⟨ζ, hζ, h⟩
    refine ⟨ζ, hζ, ?_⟩
    intro k ρ hρ ht
    by_cases hk : k = 0
    · subst k
      simp [Matrix.trace] at ht
    · let : NeZero k := ⟨hk⟩
      exact (E.referenceReplacementBound_iff_of_commute (r := k) hc ζ C).mpr h ρ hρ ht

end POVM
