/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Measurement.InformationallyCompleteEffects
public import QICLean.Channel.POVM.ProjectiveDiameter
public import QICLean.Algebra.Kronecker.MaximallyEntangled
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import QICLean.Analysis.TraceNorm.BlockDiagonal
import QICLean.Channel.Positive.MeasurePrepareBinary
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Finite-reference error for signed measurement readouts

The joint readout of a signed family is a finite block diagonal of
conditional slices. Its trace norm is bounded by the expectation of the sum
of the absolute values of the tested observables. The maximally entangled
input gives the normalized trace of that sum. If the sum is scalar, the
two bounds coincide, including for errors from a fixed diagonal replacement.

See Puchała, Pawela, Krawiec and Kukulski, arXiv:1804.05856, equation (9).
The bounds here are stated separately for each finite reference and apply
to Hermitian families without requiring a normalization of their sum.
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder

noncomputable section

namespace Matrix

variable {d n r : ℕ}

local notation "Mat " m:max => Matrix (Fin m) (Fin m) ℂ
local notation "Joint " m:max k:max => Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ

/-- A signed Hermitian test has slice norm at most the trace of the
slice against its absolute value. No normalization is required. -/
theorem traceNorm_conditionalSlice_le_trace_abs
    {ρ : Joint d r} (hρ : ρ.PosSemidef) {F : Mat d} (hF : F.IsHermitian) :
    traceNorm (conditionalSlice ρ F) ≤ (conditionalSlice ρ (CFC.abs F)).trace.re := by
  let L := conditionalSliceLM ρ
  let P := L (F⁺)
  let N := L (F⁻)
  have hp : P.PosSemidef :=
    hρ.conditionalSlice (nonneg_iff_posSemidef.mp (CFC.posPart_nonneg F))
  have hn : N.PosSemidef :=
    hρ.conditionalSlice (nonneg_iff_posSemidef.mp (CFC.negPart_nonneg F))
  have hd : P - N = L F := by
    rw [show P - N = L (F⁺) - L (F⁻) from rfl, ← map_sub,
      CFC.posPart_sub_negPart _ (isSelfAdjoint_iff.mpr hF)]
  have hs : P + N = L (CFC.abs F) := by
    rw [show P + N = L (F⁺) + L (F⁻) from rfl, ← map_add,
      CFC.posPart_add_negPart _ (isSelfAdjoint_iff.mpr hF)]
  change traceNorm (L F) ≤ (L (CFC.abs F)).trace.re
  rw [← hd, ← hs]
  apply (hermitian_traceNorm_le_iff_exists_posSemidef_sub
    (hp.isHermitian.sub hn.isHermitian) _).2
  exact ⟨P, N, hp, hn, rfl, by rw [trace_add, Complex.add_re]⟩

/-- The conditional slice of a pure outer product with coefficient
matrix `B` sandwiches the transposed test between `B` and `Bᴴ`. -/
theorem conditionalSlice_vecMulVec_coefficients (B : Matrix (Fin r) (Fin d) ℂ)
    (F : Mat d) :
    let v : Fin d × Fin r → ℂ := fun p ↦ B p.2 p.1
    conditionalSlice (vecMulVec v (star v)) F = B * Fᵀ * Bᴴ := by
  dsimp only
  ext k l
  simp only [conditionalSlice, vecMulVec_apply, Pi.star_apply, Matrix.mul_apply,
    transpose_apply, conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- On the maximally entangled input, each slice is a normalized
transpose, even when the tested matrix is not positive. -/
theorem conditionalSlice_omegaProj (F : Mat d) :
    conditionalSlice (omegaProj d) F = ((d : ℂ)⁻¹) • Fᵀ := by
  let c : ℂ := 1 / ((d : ℝ).sqrt : ℂ)
  have hc : star c = c := by simp [c]
  have hs : c * c = (d : ℂ)⁻¹ := by
    have hh : (((d : ℝ).sqrt : ℂ) * ((d : ℝ).sqrt : ℂ)) = (d : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    dsimp only [c]
    rw [one_div, ← mul_inv, hh]
  have hv : omegaVec d = fun p ↦ (c • (1 : Mat d)) p.2 p.1 := by
    funext ⟨i, j⟩
    by_cases h : i = j <;> simp [omegaVec_apply, h, eq_comm, c, smul_eq_mul]
  rw [omegaProj, hv, conditionalSlice_vecMulVec_coefficients]
  rw [conjTranspose_smul, hc, conjTranspose_one, smul_mul_assoc,
    one_mul, mul_smul_comm, mul_one, smul_smul, hs]

/-- Joint signed readout is the block diagonal of the conditional
slices, with the classical outcome put before the reference index. -/
theorem tensorMapId_effectReadoutMap_eq_blockDiagonal (F : Fin n → Mat d) (ρ : Joint d r) :
    tensorMapId (effectReadoutMap F) ρ =
      reindex (Equiv.prodComm (Fin r) (Fin n)) (Equiv.prodComm (Fin r) (Fin n))
        (blockDiagonal fun i ↦ conditionalSlice ρ (F i)) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [tensorMapId_apply, effectReadoutMap_apply, diagonal_apply, reindex_apply,
    submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap, blockDiagonal_apply]
  by_cases h : i = j
  · subst j
    simp only [ite_true, conditionalSlice, trace, diag, Matrix.mul_apply, bipartiteSlice_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · simp only [ite_eq_right h]

/-- The exact joint trace norm is the sum of the reference-block norms. -/
theorem traceNorm_tensorMapId_effectReadoutMap (F : Fin n → Mat d) (ρ : Joint d r) :
    traceNorm (tensorMapId (effectReadoutMap F) ρ) =
      ∑ i, traceNorm (conditionalSlice ρ (F i)) := by
  rw [tensorMapId_effectReadoutMap_eq_blockDiagonal, traceNorm_reindex,
    traceNorm_blockDiagonal]

/-- Subtracting a diagonal fixed replacement amounts to shifting each
effect by the corresponding scalar multiple of the identity. -/
theorem tensorMapId_effectReadoutMap_sub_diagonal (E : Fin n → Mat d) (p : Fin n → ℝ)
    (ρ : Joint d r) :
    tensorMapId (effectReadoutMap E) ρ -
      tensorMapId (tracePrepareMap (α := Fin d) (diagonal fun i ↦ (p i : ℂ))) ρ =
      tensorMapId (effectReadoutMap fun i ↦ E i - (p i : ℂ) • 1) ρ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.sub_apply, tensorMapId_apply, effectReadoutMap_apply, tracePrepareMap_apply,
    diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    simp only [ite_true, sub_mul, trace_sub, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul]
    ring
  · simp only [ite_eq_right h, mul_zero, sub_zero]

/-- For every positive joint input, the nuclear norm is bounded by the
input marginal's expectation of the sum of the absolute signed effects. -/
theorem traceNorm_effectReadoutMap_reference_le {F : Fin n → Mat d}
    (hF : ∀ i, (F i).IsHermitian) {ρ : Joint d r} (hρ : ρ.PosSemidef) :
    traceNorm (tensorMapId (effectReadoutMap F) ρ) ≤
      ((partialTraceRight ρ) * ∑ i, CFC.abs (F i)).trace.re := by
  rw [traceNorm_tensorMapId_effectReadoutMap]
  calc
    _ ≤ ∑ i, (conditionalSlice ρ (CFC.abs (F i))).trace.re :=
      Finset.sum_le_sum fun i _ ↦ traceNorm_conditionalSlice_le_trace_abs hρ (hF i)
    _ = _ := by
      simp only [trace_conditionalSlice, ← trace_partialTraceRight_mul, Matrix.mul_sum,
        trace_sum, Complex.re_sum]

/-- The largest eigenvalue of the sum of absolute signed effects
bounds the error for every normalized input and every finite reference. -/
theorem traceNorm_effectReadoutMap_reference_le_maxEigenvalue
    [Nonempty (Fin d)] {F : Fin n → Mat d} (hF : ∀ i, (F i).IsHermitian)
    {ρ : Joint d r} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hS : (∑ i, CFC.abs (F i)).IsHermitian) :
    traceNorm (tensorMapId (effectReadoutMap F) ρ) ≤ maxEigenvalue hS := by
  have hm : partialTraceRight ρ ∈ densityMatrices d :=
    ⟨hρ.partialTraceRight, by rw [trace_partialTraceRight, htr]⟩
  have hr : ((∑ i, CFC.abs (F i)) * partialTraceRight ρ).trace.re ∈
      Set.Icc (minEigenvalue hS) (maxEigenvalue hS) := by
    rw [← hS.image_re_trace_mul_densityMatrices]
    exact ⟨partialTraceRight ρ, hm, rfl⟩
  exact (traceNorm_effectReadoutMap_reference_le hF hρ).trans
    (by simpa only [trace_mul_comm (partialTraceRight ρ)] using hr.2)

/-- The maximally entangled input gives the normalized trace of the sum
of the absolute signed effects. -/
theorem traceNorm_effectReadoutMap_omegaProj {F : Fin n → Mat d}
    (hF : ∀ i, (F i).IsHermitian) :
    traceNorm (tensorMapId (effectReadoutMap F) (omegaProj d)) =
      (∑ i, CFC.abs (F i)).trace.re / (d : ℝ) := by
  rw [traceNorm_tensorMapId_effectReadoutMap]
  simp_rw [conditionalSlice_omegaProj, traceNorm_smul, norm_inv, Complex.norm_natCast]
  rw [trace_sum, Complex.re_sum, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [(hF i).traceNorm_transpose, traceNorm_eq_re_trace_abs]

/-- A scalar sum of absolute signed effects gives a sharp bound for
every finite reference. The normalized maximally entangled input with
reference dimension equal to the input dimension attains it. -/
theorem effectReadoutMap_reference_scalar_bound {F : Fin n → Mat d}
    (hd : 0 < d) (hF : ∀ i, (F i).IsHermitian) {c : ℝ}
    (hc : ∑ i, CFC.abs (F i) = (c : ℂ) • 1) :
    (∀ (k : ℕ) (ρ : Joint d k), ρ.PosSemidef → ρ.trace = 1 →
      traceNorm (tensorMapId (effectReadoutMap F) ρ) ≤ c) ∧
    traceNorm (tensorMapId (effectReadoutMap F) (omegaProj d)) = c := by
  constructor
  · intro k ρ hρ htr
    have h := traceNorm_effectReadoutMap_reference_le hF hρ
    simpa only [hc, mul_smul_comm, mul_one, trace_smul, trace_partialTraceRight, htr,
      smul_eq_mul, mul_one, Complex.ofReal_re] using h
  · rw [traceNorm_effectReadoutMap_omegaProj hF, hc, trace_smul, trace_one,
      Fintype.card_fin, smul_eq_mul, Complex.re_ofReal_mul, Complex.natCast_re,
      mul_div_cancel_right₀ _ (by exact_mod_cast hd.ne')]

/-- If the sum of the absolute shifted effects is scalar, a maximally
entangled input attains the largest finite-reference error to the fixed
diagonal replacement. The bound also holds for larger reference spaces. -/
theorem effectReadoutMap_reference_fixed_diagonal_isGreatest {E : Fin n → Mat d}
    (hd : 0 < d) (hE : ∀ i, (E i).IsHermitian) (p : Fin n → ℝ) {c : ℝ}
    (hc : ∑ i, CFC.abs (E i - (p i : ℂ) • 1) = (c : ℂ) • 1) :
    IsGreatest
      {s : ℝ | ∃ (k : ℕ) (ρ : Joint d k), ρ.PosSemidef ∧ ρ.trace = 1 ∧
        traceNorm (tensorMapId (effectReadoutMap E) ρ -
          tensorMapId (tracePrepareMap (α := Fin d) (diagonal fun i ↦ (p i : ℂ))) ρ) = s} c := by
  have hh (i : Fin n) : (E i - (p i : ℂ) • (1 : Mat d)).IsHermitian := by
    refine (hE i).sub ?_
    change ((p i : ℂ) • (1 : Mat d))ᴴ = _
    simp
  obtain ⟨hub, heq⟩ := effectReadoutMap_reference_scalar_bound hd hh hc
  constructor
  · refine ⟨d, omegaProj d, posSemidef_vecMulVec_self_star _, trace_omegaProj hd, ?_⟩
    rwa [tensorMapId_effectReadoutMap_sub_diagonal]
  · rintro s ⟨k, ρ, hρ, htr, rfl⟩
    rw [tensorMapId_effectReadoutMap_sub_diagonal]
    exact hub k ρ hρ htr

end Matrix
