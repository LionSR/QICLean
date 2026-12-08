/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QICLean.Channel.Positive.MeasurePrepareBinary
import QICLean.Channel.Measurement.InformationallyCompleteEffects
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# Binary measure-and-prepare channels with a reference

The binary channel's difference from a replacement on its output line factors across the
output and reference. The reference factor is a conditional slice against a shifted effect,
whose trace norm is bounded by the maximum absolute shifted eigenvalue. Product inputs
from the extreme eigenspaces attain the bounds, so an arbitrary finite reference does not
increase the minimax error. This gives a reference version of the binary application of
the ordinary output-diameter identity (Pathirana, arXiv:2605.00157, Proposition 2.2).
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Set

noncomputable section

namespace Matrix

variable {a b r : ℕ}

local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
local notation "BiMat " n:max k:max => Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ

/-- A conditional slice entry is the trace pairing with the corresponding
bipartite input slice. -/
theorem conditionalSlice_eq_trace_mul_bipartiteSlice
    (ρ : BiMat a r) (F : Mat a) (i j : Fin r) :
    conditionalSlice ρ F i j = (F * bipartiteSlice ρ i j).trace := by
  simp only [conditionalSlice, trace, diag, Matrix.mul_apply, bipartiteSlice_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem conditionalSlice_one_eq_partialTraceLeft (ρ : BiMat a r) :
    conditionalSlice ρ 1 = partialTraceLeft ρ := by
  rw [conditionalSlice_eq_partialTraceLeft, one_kronecker_one, mul_one]

/-- If a tested Hermitian observable is between `-s I` and `s I`, its conditional
slice against a positive bipartite input has trace norm at most `s tr ρ`.
This holds for singular marginals and for unnormalized inputs. -/
theorem rectangularTraceNorm_conditionalSlice_le_of_order {ρ : BiMat a r} {F : Mat a}
    (hρ : ρ.PosSemidef) {s : ℝ} (hlo : ((s : ℂ) • 1 + F).PosSemidef)
    (hhi : ((s : ℂ) • 1 - F).PosSemidef) :
    rectangularTraceNorm (conditionalSlice ρ F) ≤ s * ρ.trace.re := by
  let L := conditionalSliceLM ρ
  let P := (1 / 2 : ℂ) • L ((s : ℂ) • 1 + F)
  let N := (1 / 2 : ℂ) • L ((s : ℂ) • 1 - F)
  have hc : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
    have h : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by
      exact_mod_cast (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using h
  have hP : P.PosSemidef := (hρ.conditionalSlice hlo).smul hc
  have hN : N.PosSemidef := (hρ.conditionalSlice hhi).smul hc
  have hd : P - N = L F := by
    simp only [P, N]
    rw [← smul_sub, ← map_sub]
    rw [show (s : ℂ) • (1 : Mat a) + F - ((s : ℂ) • 1 - F) = (2 : ℂ) • F by module]
    rw [map_smul, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hs : P + N = (s : ℂ) • partialTraceLeft ρ := by
    simp only [P, N]
    rw [← smul_add, ← map_add]
    rw [show (s : ℂ) • (1 : Mat a) + F + ((s : ℂ) • 1 - F) =
        (2 : ℂ) • ((s : ℂ) • (1 : Mat a)) by module]
    rw [map_smul, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul,
      map_smul]
    simp [L, conditionalSlice_one_eq_partialTraceLeft]
  have hH : (conditionalSlice ρ F).IsHermitian := by
    change (L F).IsHermitian
    rw [← hd]
    exact hP.isHermitian.sub hN.isHermitian
  apply (hermitian_rectangularTraceNorm_le_iff_exists_posSemidef_sub hH _).2
  refine ⟨P, N, hP, hN, hd.symm, le_of_eq ?_⟩
  have htr := congrArg (fun X : Mat r ↦ X.trace.re) hs
  simpa only [trace_add, Complex.add_re, trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, trace_partialTraceLeft] using htr

/-- On a joint input, the difference from a fixed mixture of the same two preparations
is the output difference tensored with a single shifted-effect slice on the reference. -/
theorem tensorMapId_binaryMeasurePrepare_sub_mixture (E : Mat a) (A B : Mat b)
    (c : ℝ) (ρ : BiMat a r) :
    tensorMapId (binaryMeasurePrepare E A B) ρ -
      tensorMapId (tracePrepareMap (α := Fin a)
        (((1 - c : ℝ) : ℂ) • A + (c : ℂ) • B)) ρ =
      (B - A) ⊗ₖ conditionalSlice ρ (E - (c : ℂ) • 1) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.sub_apply, tensorMapId_apply, binaryMeasurePrepare_apply, tracePrepareMap_apply,
    kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    sub_mul, one_mul, trace_sub]
  rw [conditionalSlice_eq_trace_mul_bipartiteSlice]
  simp only [sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

private theorem centeredEffect_posSemidef_bounds {E : Mat a} [Nonempty (Fin a)]
    (hE : E.IsHermitian) (c : ℝ) :
    let s := max (c - minEigenvalue hE) (maxEigenvalue hE - c)
    ((s : ℂ) • 1 + (E - (c : ℂ) • 1)).PosSemidef ∧
      ((s : ℂ) • 1 - (E - (c : ℂ) • 1)).PosSemidef := by
  dsimp only
  let m := minEigenvalue hE
  let M := maxEigenvalue hE
  let s := max (c - m) (M - c)
  have hlo : 0 ≤ s - (c - m) := sub_nonneg.mpr (le_max_left _ _)
  have hhi : 0 ≤ s - (M - c) := sub_nonneg.mpr (le_max_right _ _)
  have addScalar (v : ℝ) (hv : 0 ≤ v) :
      ((v : ℂ) • (1 : Mat a)).PosSemidef :=
    PosSemidef.one.smul (by exact_mod_cast hv)
  constructor
  · have h := (sub_minEigenvalue_smul_one_posSemidef hE).add (addScalar _ hlo)
    convert h using 1
    push_cast
    module
  · have h := (maxEigenvalue_smul_one_sub_posSemidef hE).add (addScalar _ hhi)
    convert h using 1
    push_cast
    module

/-- For any fixed mixture parameter, the trace-norm replacement error on a density
input with any finite reference is bounded by the farther spectral endpoint times the
preparation separation. No channel normalization is needed for this estimate. -/
theorem binaryMeasurePrepare_reference_mixture_upper [Nonempty (Fin a)] {E : Mat a}
    (hE : E.IsHermitian) (A B : Mat b) (c : ℝ) {ρ : BiMat a r}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    rectangularTraceNorm (tensorMapId (binaryMeasurePrepare E A B) ρ -
      tensorMapId (tracePrepareMap (α := Fin a)
        (((1 - c : ℝ) : ℂ) • A + (c : ℂ) • B)) ρ) ≤
      max (c - minEigenvalue hE) (maxEigenvalue hE - c) * traceNorm (B - A) := by
  obtain ⟨hlo, hhi⟩ := centeredEffect_posSemidef_bounds hE c
  have hy := rectangularTraceNorm_conditionalSlice_le_of_order hρ hlo hhi
  rw [ht, Complex.one_re, mul_one] at hy
  rw [tensorMapId_binaryMeasurePrepare_sub_mixture, rectangularTraceNorm_kronecker,
    rectangularTraceNorm_square, mul_comm (traceNorm _)]
  exact mul_le_mul_of_nonneg_right hy (traceNorm_nonneg _)

private theorem reference_error_product_input {E : Mat a} (A B D : Mat b)
    (P : Mat a) (hP : P ∈ densityMatrices a) (R : Mat r) (hR : R ∈ densityMatrices r) :
    rectangularTraceNorm (tensorMapId (binaryMeasurePrepare E A B) (P ⊗ₖ R) -
      tensorMapId (tracePrepareMap (α := Fin a) D) (P ⊗ₖ R)) =
        traceNorm (binaryMeasurePrepare E A B P - D) := by
  rw [tensorMapId_kronecker, tensorMapId_kronecker, tracePrepareMap_apply, hP.2, one_smul]
  change rectangularTraceNorm ((binaryMeasurePrepare E A B P) ⊗ₖ R - D ⊗ₖ R) = _
  rw [show (binaryMeasurePrepare E A B P) ⊗ₖ R - D ⊗ₖ R =
      (binaryMeasurePrepare E A B P - D) ⊗ₖ R by
        ext ⟨i, k⟩ ⟨j, l⟩
        simp [kroneckerMap_apply, sub_mul],
    rectangularTraceNorm_kronecker, rectangularTraceNorm_square,
    rectangularTraceNorm_eq_re_trace_of_posSemidef hR.1, hR.2, Complex.one_re, mul_one]

/-- The bound for any fixed mixture parameter is attained by a product density input
for every nonzero reference dimension. Its first factor can be chosen at an extreme
eigenvalue of the effect. -/
theorem binaryMeasurePrepare_reference_mixture_attains [Nonempty (Fin a)]
    {E : Mat a} (hE : E.PosSemidef) (A B : Mat b) (c : ℝ) (hr : 0 < r) :
    ∃ P ∈ densityMatrices a, ∃ R ∈ densityMatrices r,
      ((E * P).trace.re = minEigenvalue hE.isHermitian ∨
        (E * P).trace.re = maxEigenvalue hE.isHermitian) ∧
      rectangularTraceNorm (tensorMapId (binaryMeasurePrepare E A B) (P ⊗ₖ R) -
        tensorMapId (tracePrepareMap (α := Fin a)
          (((1 - c : ℝ) : ℂ) • A + (c : ℂ) • B)) (P ⊗ₖ R)) =
        max (c - minEigenvalue hE.isHermitian) (maxEigenvalue hE.isHermitian - c) *
          traceNorm (B - A) := by
  let m := minEigenvalue hE.isHermitian
  let M := maxEigenvalue hE.isHermitian
  let s := max (c - m) (M - c)
  let C := ((1 - c : ℝ) : ℂ) • A + (c : ℂ) • B
  have hmM : m ≤ M := (minEigenvalue_le hE.isHermitian (Classical.choice inferInstance)).trans
    (le_maxEigenvalue hE.isHermitian _)
  have hlo : c - m ≤ s := le_max_left _ _
  have hhi : M - c ≤ s := le_max_right _ _
  have hs : 0 ≤ s := by linarith
  have hfar : ∃ t ∈ Icc m M, (t = m ∨ t = M) ∧ |t - c| = s := by
    rcases le_total (M - c) (c - m) with h | h
    · have hsm : s = c - m := max_eq_left h
      refine ⟨m, ⟨le_rfl, hmM⟩, Or.inl rfl, ?_⟩
      rw [hsm, abs_of_nonpos (by linarith)]
      ring
    · have hsM : s = M - c := max_eq_right h
      exact ⟨M, ⟨hmM, le_rfl⟩, Or.inr rfl, (abs_of_nonneg (by linarith)).trans hsM.symm⟩
  obtain ⟨t, ht, hEnd, hts⟩ := hfar
  rw [← hE.isHermitian.image_re_trace_mul_densityMatrices] at ht
  obtain ⟨P, hP, hp⟩ := ht
  obtain ⟨R, hR⟩ := densityMatrices_nonempty hr
  change (E * P).trace.re = t at hp
  refine ⟨P, hP, R, hR, by rw [hp]; exact hEnd, ?_⟩
  rw [reference_error_product_input A B C P hP R hR,
    binaryMeasurePrepare_apply_density hE hP]
  rw [hp, show ((1 - t : ℝ) : ℂ) • A + (t : ℂ) • B - C =
      ((t - c : ℝ) : ℂ) • (B - A) by
        dsimp only [C]
        push_cast
        module,
    traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, hts]

/-- The optimal reference-extended replacement error of a binary channel equals its
ordinary trace-memory coefficient. The midpoint works for every finite reference,
including entangled inputs, and a one-dimensional reference suffices for the lower bound. -/
theorem binaryMeasurePrepare_reference_midpoint_minimax [Nonempty (Fin a)]
    {E : Mat a} {A B : Mat b} (hE : E.PosSemidef) (hEc : (1 - E).PosSemidef)
    (hA : A ∈ densityMatrices b) (hB : B ∈ densityMatrices b) :
    let T := binaryMeasurePrepare E A B
    let m := minEigenvalue hE.isHermitian
    let M := maxEigenvalue hE.isHermitian
    let C := ((1 - (m + M) / 2 : ℝ) : ℂ) • A + (((m + M) / 2 : ℝ) : ℂ) • B
    C ∈ densityMatrices b ∧
      IsLeast {q : ℝ | ∃ D : Mat b, ∀ (k : ℕ) (ρ : BiMat a k),
        ρ.PosSemidef → ρ.trace = 1 →
        rectangularTraceNorm (tensorMapId T ρ -
          tensorMapId (tracePrepareMap (α := Fin a) D) ρ) ≤ q}
        (traceMemoryCoefficient T) ∧
      ∀ (k : ℕ) (ρ : BiMat a k), ρ.PosSemidef → ρ.trace = 1 →
        rectangularTraceNorm (tensorMapId T ρ -
          tensorMapId (tracePrepareMap (α := Fin a) C) ρ) ≤ traceMemoryCoefficient T := by
  dsimp only
  let m := minEigenvalue hE.isHermitian
  let M := maxEigenvalue hE.isHermitian
  let c := (m + M) / 2
  let C := ((1 - c : ℝ) : ℂ) • A + (c : ℂ) • B
  let T := binaryMeasurePrepare E A B
  obtain ⟨hC, hleast, _⟩ := binaryMeasurePrepare_midpoint_minimax hE hEc hA hB
  have hup (k : ℕ) (ρ : BiMat a k) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
      rectangularTraceNorm (tensorMapId T ρ -
        tensorMapId (tracePrepareMap (α := Fin a) C) ρ) ≤ traceMemoryCoefficient T := by
    refine (binaryMeasurePrepare_reference_mixture_upper hE.isHermitian A B c hρ ht).trans_eq ?_
    change max (c - m) (M - c) * traceNorm (B - A) = traceMemoryCoefficient T
    rw [show c - m = (M - m) / 2 by dsimp [c]; ring,
      show M - c = (M - m) / 2 by dsimp [c]; ring, max_self,
      traceMemoryCoefficient_binaryMeasurePrepare hE]
    ring
  refine ⟨hC, ⟨⟨C, hup⟩, ?_⟩, hup⟩
  rintro q ⟨D, hD⟩
  apply hleast.2
  refine ⟨D, fun P hP ↦ ?_⟩
  let R : Mat 1 := 1
  have hR : R ∈ densityMatrices 1 := ⟨PosSemidef.one, by simp [R]⟩
  have hPR := hD 1 (P ⊗ₖ R) (hP.1.kronecker hR.1)
    (by rw [trace_kronecker, hP.2, hR.2, one_mul])
  rwa [reference_error_product_input A B D P hP R hR] at hPR

end Matrix
