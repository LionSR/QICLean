/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.MixedMap.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Complex.Norm
import QICLean.Channel.KrausMap.KrausGauge
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Norm.MatrixOperatorSpace

/-!
# Gauge rigidity for finite matrix families

An invertible gauge sends a modulus-one eigenvector of a mixed Kraus map to an eigenvector of
the gauged map. Weighted Kadison--Schwarz equality gives intertwining relations for the gauged
matrix families. This is the common argument in Wolf Theorem 6.6 on peripheral spectra of
irreducible Schwarz maps and Pérez-García et al. (2007), Lemma 5, on mixed-transfer-operator
gaps. The resulting intertwining also produces fixed points by matrix congruence.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Operator MatrixOrder ComplexOrder BigOperators

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace

namespace Kraus

variable {ι : Type*} [Fintype ι] {D D₁ D₂ : ℕ}

/-- Gauge a finite square matrix family by `S`. -/
noncomputable def gaugeFamily (S : Matrix (Fin D) (Fin D) ℂ)
    (A : ι → Matrix (Fin D) (Fin D) ℂ) : ι → Matrix (Fin D) (Fin D) ℂ :=
  fun i ↦ S⁻¹ * A i * S

/-- Apply the two gauges to a rectangular matrix. -/
noncomputable def gaugeMixedEigenvector
    (SA : Matrix (Fin D₁) (Fin D₁) ℂ) (SB : Matrix (Fin D₂) (Fin D₂) ℂ)
    (X : Matrix (Fin D₁) (Fin D₂) ℂ) : Matrix (Fin D₁) (Fin D₂) ℂ :=
  SA⁻¹ * X * (SBᴴ)⁻¹

omit [Fintype ι] in
@[simp]
theorem gaugeFamily_apply (S : Matrix (Fin D) (Fin D) ℂ)
    (A : ι → Matrix (Fin D) (Fin D) ℂ) (i : ι) :
    gaugeFamily S A i = S⁻¹ * A i * S :=
  rfl

@[simp]
theorem gaugeMixedEigenvector_eq
    (SA : Matrix (Fin D₁) (Fin D₁) ℂ) (SB : Matrix (Fin D₂) (Fin D₂) ℂ)
    (X : Matrix (Fin D₁) (Fin D₂) ℂ) :
    gaugeMixedEigenvector SA SB X = SA⁻¹ * X * (SBᴴ)⁻¹ :=
  rfl

private theorem sum_gaugeFamily_conjTranspose_mul_self
    {D : ℕ} (A : ι → Matrix (Fin D) (Fin D) ℂ) (S : Matrix (Fin D) (Fin D) ℂ)
    (hS_u : IsUnit S.det) (hSh_u : IsUnit (Sᴴ).det) (hA_tp : IsTP A) :
    ∑ i : ι, (gaugeFamily S A i)ᴴ * (Sᴴ * S) * gaugeFamily S A i = Sᴴ * S := by
  have hterm :
      ∀ i : ι, (gaugeFamily S A i)ᴴ * (Sᴴ * S) * gaugeFamily S A i = Sᴴ * ((A i)ᴴ * A i) * S := by
    intro i
    calc
      (gaugeFamily S A i)ᴴ * (Sᴴ * S) * gaugeFamily S A i
          = (Sᴴ * (A i)ᴴ * (Sᴴ)⁻¹) * (Sᴴ * S) * (S⁻¹ * A i * S) := by
              change
                (S⁻¹ * A i * S)ᴴ * (Sᴴ * S) * (S⁻¹ * A i * S) =
                  (Sᴴ * (A i)ᴴ * (Sᴴ)⁻¹) * (Sᴴ * S) * (S⁻¹ * A i * S)
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
                Matrix.mul_assoc]
      _ = Sᴴ * ((A i)ᴴ * A i) * S := by
          simp only [Matrix.mul_assoc]
          rw [Matrix.nonsing_inv_mul_cancel_left _ _ hSh_u,
            Matrix.mul_nonsing_inv_cancel_left _ _ hS_u]
  change (∑ i : ι, (A i)ᴴ * A i) = 1 at hA_tp
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, hA_tp, Matrix.mul_one]

/-- Equality in the Kadison--Schwarz inequality for a mixed Kraus map. With
`Z i = X * (B i)ᴴ - μ • ((A i)ᴴ * X)`, the sum `∑ i, (Z i)ᴴ * Z i` is the difference of
`∑ i, B i * (Xᴴ * X) * (B i)ᴴ` and `Xᴴ * X`, whose trace against the invariant weight `ρ`
vanishes. -/
private theorem intertwining_of_mixed_eigenvector {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : ι → Matrix m m ℂ} {B : ι → Matrix n n ℂ}
    (hA : ∑ i, A i * (A i)ᴴ = 1) {ρ : Matrix n n ℂ} (hρ : ρ.PosDef)
    (hB : ∑ i, (B i)ᴴ * ρ * B i = ρ) {X : Matrix m n ℂ} {μ : ℂ}
    (hX : ∑ i, A i * X * (B i)ᴴ = μ • X) (hμ : ‖μ‖ = 1) (i : ι) :
    X * (B i)ᴴ = μ • ((A i)ᴴ * X) := by
  classical
  have hμ' : μ * star μ = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hμ]; norm_num
  let Z : ι → Matrix m n ℂ := fun j ↦ X * (B j)ᴴ - μ • ((A j)ᴴ * X)
  have hX' : ∑ j, B j * Xᴴ * (A j)ᴴ = star μ • Xᴴ := by
    simpa only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using congrArg Matrix.conjTranspose hX
  have hZ : ∑ j, (Z j)ᴴ * Z j = ∑ j, B j * (Xᴴ * X) * (B j)ᴴ - Xᴴ * X := by
    have hterm (j : ι) : (Z j)ᴴ * Z j = B j * (Xᴴ * X) * (B j)ᴴ -
        μ • (B j * Xᴴ * (A j)ᴴ * X) - star μ • (Xᴴ * (A j * X * (B j)ᴴ)) +
          Xᴴ * (A j * (A j)ᴴ) * X := by
      simp only [Z, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, smul_sub, smul_smul, hμ', one_smul, Matrix.mul_assoc]
      abel
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
      ← Matrix.sum_mul, ← Matrix.mul_sum, hX, hX', hA, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hμ', mul_comm (star μ), one_smul, Matrix.mul_one]
    abel
  have hpsd : (∑ j, (Z j)ᴴ * Z j).PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ ↦ Matrix.posSemidef_conjTranspose_mul_self (Z j)
  have htr : Matrix.trace (ρ * ∑ j, (Z j)ᴴ * Z j) = 0 := by
    have h (j : ι) : Matrix.trace (ρ * (B j * (Xᴴ * X) * (B j)ᴴ)) =
        Matrix.trace ((B j)ᴴ * ρ * B j * (Xᴴ * X)) := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hZ, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_sum, Matrix.trace_sum]
    simp only [h]
    rw [← Matrix.trace_sum, ← Matrix.sum_mul, hB, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    (Matrix.posSemidef_conjTranspose_mul_self (Z j)).nonneg).mp
      (Matrix.posSemidef_eq_zero_of_posDef_trace_mul_eq_zero hpsd hρ htr) i (Finset.mem_univ i)
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hzero)

/-- A modulus-one mixed-map eigenvector yields intertwining relations after canonical gauges.

The argument is that of Wolf, Theorem 6.6, and Pérez-García et al. (2007), Lemma 5. -/
theorem gauged_intertwining_of_mixedMapLM_eigenvector
    (A : ι → Matrix (Fin D₁) (Fin D₁) ℂ)
    (B : ι → Matrix (Fin D₂) (Fin D₂) ℂ)
    (SA : Matrix (Fin D₁) (Fin D₁) ℂ) (SB : Matrix (Fin D₂) (Fin D₂) ℂ)
    (ρA : Matrix (Fin D₁) (Fin D₁) ℂ) (ρB : Matrix (Fin D₂) (Fin D₂) ℂ)
    (hSA_det : SA.det ≠ 0) (hSB_det : SB.det ≠ 0)
    (hSA_mul : SA * SAᴴ = ρA) (hSB_mul : SB * SBᴴ = ρB)
    (hρA_fix : mapLM A ρA = ρA)
    (hρB_fix : mapLM B ρB = ρB)
    (hA_tp : IsTP A)
    (hB_tp : IsTP B)
    (X : Matrix (Fin D₁) (Fin D₂) ℂ) (μ : ℂ)
    (hFX : mixedMapLM A B X = μ • X)
    (hμ : ‖μ‖ = 1) (hX : X ≠ 0) :
    IsUnital (gaugeFamily SA A) ∧
      IsUnital (gaugeFamily SB B) ∧
      gaugeMixedEigenvector SA SB X ≠ 0 ∧
      (∀ i : ι,
        gaugeMixedEigenvector SA SB X * (gaugeFamily SB B i)ᴴ =
          μ • ((gaugeFamily SA A i)ᴴ * gaugeMixedEigenvector SA SB X)) ∧
      (∀ i : ι,
        gaugeFamily SA A i * gaugeMixedEigenvector SA SB X =
          μ • gaugeMixedEigenvector SA SB X * gaugeFamily SB B i) := by
  classical
  change (∑ i : ι, (A i)ᴴ * A i) = 1 at hA_tp
  change (∑ i : ι, (B i)ᴴ * B i) = 1 at hB_tp
  have hSA_u : IsUnit SA.det := Ne.isUnit hSA_det
  have hSB_u : IsUnit SB.det := Ne.isUnit hSB_det
  have hSAh_det : (SAᴴ).det ≠ 0 := by
    simpa [Matrix.det_conjTranspose] using star_ne_zero.mpr hSA_det
  have hSBh_det : (SBᴴ).det ≠ 0 := by
    simpa [Matrix.det_conjTranspose] using star_ne_zero.mpr hSB_det
  have hSAh_u : IsUnit (SAᴴ).det := Ne.isUnit hSAh_det
  have hSBh_u : IsUnit (SBᴴ).det := Ne.isUnit hSBh_det
  let A' : ι → Matrix (Fin D₁) (Fin D₁) ℂ := gaugeFamily SA A
  let B' : ι → Matrix (Fin D₂) (Fin D₂) ℂ := gaugeFamily SB B
  let X' : Matrix (Fin D₁) (Fin D₂) ℂ := gaugeMixedEigenvector SA SB X
  have hA'unital : ∑ i : ι, A' i * (A' i)ᴴ = 1 := by
    simpa [A', gaugeFamily, IsUnital] using
      gauged_isUnital_of_map_fixedPoint A SA ρA hSA_u hSA_mul
        (by simpa only [mapLM_apply] using hρA_fix)
  have hB'unital : ∑ i : ι, B' i * (B' i)ᴴ = 1 := by
    simpa [B', gaugeFamily, IsUnital] using
      gauged_isUnital_of_map_fixedPoint B SB ρB hSB_u hSB_mul
        (by simpa only [mapLM_apply] using hρB_fix)
  have hX'ne : X' ≠ 0 := by
    intro h0
    apply hX
    have key : SA * X' * SBᴴ = X := by
      simp only [X', gaugeMixedEigenvector, Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv_cancel_left _ _ hSA_u,
        Matrix.nonsing_inv_mul _ hSBh_u, Matrix.mul_one]
    rw [← key, h0, Matrix.mul_zero, Matrix.zero_mul]
  have hFXsum : ∑ i : ι, A i * X * (B i)ᴴ = μ • X := by
    simpa only [mixedMapLM_apply] using hFX
  have hFX' : ∑ i : ι, A' i * X' * (B' i)ᴴ = μ • X' := by
    have hterm : ∀ i : ι, A' i * X' * (B' i)ᴴ = SA⁻¹ * (A i * X * (B i)ᴴ) * (SBᴴ)⁻¹ := by
      intro i
      simp only [A', B', X', gaugeFamily, gaugeMixedEigenvector, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_nonsing_inv, Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv_cancel_left _ _ hSA_u,
        Matrix.nonsing_inv_mul_cancel_left _ _ hSBh_u]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Matrix.sum_mul, ← Matrix.mul_sum, hFXsum]
    simp only [X', gaugeMixedEigenvector, Matrix.mul_smul, Matrix.smul_mul]
  have hweight {D : ℕ} {S : Matrix (Fin D) (Fin D) ℂ} (hS : IsUnit S.det) : (Sᴴ * S).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self S
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det S).mpr hS))
  refine ⟨hA'unital, hB'unital, hX'ne,
    intertwining_of_mixed_eigenvector hA'unital (hweight hSB_u)
      (sum_gaugeFamily_conjTranspose_mul_self B SB hSB_u hSBh_u hB_tp) hFX' hμ, fun i ↦ ?_⟩
  -- The second relation is the adjoint of the first one for `X'ᴴ` with the families exchanged.
  have hFX'h : ∑ i : ι, B' i * X'ᴴ * (A' i)ᴴ = star μ • X'ᴴ := by
    simpa only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using congrArg Matrix.conjTranspose hFX'
  have h := congrArg Matrix.conjTranspose
    (intertwining_of_mixed_eigenvector hB'unital (hweight hSA_u)
      (sum_gaugeFamily_conjTranspose_mul_self A SA hSA_u hSAh_u hA_tp) hFX'h
      ((norm_star μ).trans hμ) i)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_star,
    Matrix.conjTranspose_conjTranspose, Matrix.smul_mul] using h

/-- If `A i * X = μ • X * B i` and `B` is unital, then `X * Xᴴ` is fixed by
`mapLM A`. -/
theorem mapLM_self_mul_conjTranspose_fixed_of_intertwining
    (A : ι → Matrix (Fin D₁) (Fin D₁) ℂ)
    (B : ι → Matrix (Fin D₂) (Fin D₂) ℂ)
    (X : Matrix (Fin D₁) (Fin D₂) ℂ) (μ : ℂ)
    (hB_unital : IsUnital B)
    (hInter : ∀ i : ι, A i * X = μ • X * B i)
    (hμ : ‖μ‖ = 1) :
    mapLM A (X * Xᴴ) = X * Xᴴ := by
  have hμ_star_mul : star μ * μ = 1 := by
    simpa [Complex.normSq_eq_norm_sq, hμ] using
      (Complex.normSq_eq_conj_mul_self (z := μ)).symm
  have hterm :
      ∀ i : ι, A i * (X * Xᴴ) * (A i)ᴴ = X * (B i * (B i)ᴴ) * Xᴴ := by
    intro i
    have hAX : A i * X = μ • (X * B i) := by
      simpa [smul_mul_assoc] using hInter i
    calc
      A i * (X * Xᴴ) * (A i)ᴴ = (A i * X) * (A i * X)ᴴ := by
        simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul]
      _ = (μ • (X * B i)) * (μ • (X * B i))ᴴ := by
        simp only [hAX]
      _ = (X * B i) * (X * B i)ᴴ := by
        calc
          (μ • (X * B i)) * (μ • (X * B i))ᴴ =
              (star μ * μ) • ((X * B i) * (X * B i)ᴴ) := by
                simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
                  smul_smul]
          _ = (X * B i) * (X * B i)ᴴ := by
                rw [hμ_star_mul]
                simp only [one_smul]
      _ = X * (B i * (B i)ᴴ) * Xᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  calc
    mapLM A (X * Xᴴ) = ∑ i : ι, A i * (X * Xᴴ) * (A i)ᴴ := by
      simp only [mapLM_apply, map_apply]
    _ = ∑ i : ι, X * (B i * (B i)ᴴ) * Xᴴ := by
      simp only [hterm]
    _ = X * (∑ i : ι, B i * (B i)ᴴ) * Xᴴ := by
      simp only [← Matrix.sum_mul, ← Matrix.mul_sum]
    _ = X * Xᴴ := by
      simp only [IsUnital] at hB_unital
      simp only [hB_unital, Matrix.mul_one]

/-- A fixed point for a gauged family gives a congruent fixed point for the original family. -/
theorem mapLM_congruence_fixedPoint_of_gauge_fixedPoint
    (A : ι → Matrix (Fin D) (Fin D) ℂ) (S σ : Matrix (Fin D) (Fin D) ℂ)
    (hS : IsUnit S.det)
    (hσ : mapLM (gaugeFamily S A) σ = σ) :
    mapLM A (S * σ * Sᴴ) = S * σ * Sᴴ := by
  let A' : ι → Matrix (Fin D) (Fin D) ℂ := gaugeFamily S A
  have hAiS : ∀ i : ι, A i * S = S * A' i := by
    intro i
    simpa [A', gaugeFamily, Matrix.mul_assoc] using
      (Matrix.mul_nonsing_inv_cancel_left (A := S) (B := A i * S) hS).symm
  have hShAiH : ∀ i : ι, Sᴴ * (A i)ᴴ = (A' i)ᴴ * Sᴴ := by
    intro i
    simpa only [Matrix.conjTranspose_mul] using
      congrArg Matrix.conjTranspose (hAiS i)
  have hterm :
      ∀ i : ι,
        A i * (S * σ * Sᴴ) * (A i)ᴴ = S * (A' i * σ * (A' i)ᴴ) * Sᴴ := by
    intro i
    calc
      A i * (S * σ * Sᴴ) * (A i)ᴴ = (A i * S) * σ * (Sᴴ * (A i)ᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = (S * A' i) * σ * ((A' i)ᴴ * Sᴴ) := by
        rw [hAiS i, hShAiH i]
      _ = S * (A' i * σ * (A' i)ᴴ) * Sᴴ := by
        simp only [Matrix.mul_assoc]
  calc
    mapLM A (S * σ * Sᴴ) = ∑ i : ι, A i * (S * σ * Sᴴ) * (A i)ᴴ := by
      simp only [mapLM_apply, map_apply]
    _ = ∑ i : ι, S * (A' i * σ * (A' i)ᴴ) * Sᴴ := by
      simp only [hterm]
    _ = S * (∑ i : ι, A' i * σ * (A' i)ᴴ) * Sᴴ := by
      simp only [← Matrix.sum_mul, ← Matrix.mul_sum]
    _ = S * mapLM A' σ * Sᴴ := by
      simp only [mapLM_apply, map_apply]
    _ = S * σ * Sᴴ := by rw [hσ]

end Kraus
