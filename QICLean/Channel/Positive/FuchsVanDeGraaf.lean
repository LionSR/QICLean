/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceInequality.RootFidelity
public import QICLean.Analysis.TraceNorm.TraceDistance
import QICLean.Analysis.Real.MeasurementFidelity
import QICLean.Analysis.TraceNorm.JordanSupport
import QICLean.Analysis.TraceNorm.WeightedRectangular
import QICLean.Channel.Positive.QuantumChernoff
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Fidelity and trace distance of mixed states

The fidelity \(F(\rho,\sigma)=\lVert\sqrt\rho\sqrt\sigma\rVert_1\) of two density matrices is at
most the fidelity of the outcome distributions of any measurement, and
\[1-F(\rho,\sigma)\le\tfrac12\lVert\rho-\sigma\rVert_1\le\sqrt{1-F(\rho,\sigma)^2}.\]

The inequalities are quoted by Reeb, Kastoryano and Wolf, arXiv:1102.5170, Equation (67). The
upper bound applies the inequality for two probability distributions to the measurement that
attains the trace distance.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The fidelity is at most the fidelity of the outcome distributions of a measurement. -/
theorem rootFidelity_le_sum_sqrt {ι : Type*} [Fintype ι] {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {E : ι → Matrix n n ℂ} (hE : ∀ i, (E i).PosSemidef)
    (hE1 : ∑ i, E i = 1) :
    rootFidelity ρ σ ≤ ∑ i, √((E i * ρ).trace.re * (E i * σ).trace.re) := by
  obtain ⟨U, hU, htr⟩ := exists_mem_unitaryGroup_trace_eq_rootFidelity ρ σ
  have hrρ : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg ρ)).1
  have hrσ : (CFC.sqrt σ)ᴴ = CFC.sqrt σ := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg σ)).1
  have hsρ : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hsσ : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  have hrE i : (CFC.sqrt (E i))ᴴ = CFC.sqrt (E i) :=
    (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (E i))).1
  have hsE i : CFC.sqrt (E i) * CFC.sqrt (E i) = E i :=
    CFC.sqrt_mul_sqrt_self (E i) (hE i).nonneg
  let P i := CFC.sqrt (E i) * CFC.sqrt σ
  let Q i := CFC.sqrt (E i) * CFC.sqrt ρ * U
  have hsum : ((CFC.sqrt ρ * CFC.sqrt σ)ᴴ * U).trace = ∑ i, ((P i)ᴴ * Q i).trace := by
    have h i : (P i)ᴴ * Q i = CFC.sqrt σ * E i * CFC.sqrt ρ * U := by
      simp only [P, Q, conjTranspose_mul, hrE, hrσ]
      rw [← hsE i]
      simp only [Matrix.mul_assoc]
      rw [hsE i]
    simp only [h]
    rw [← trace_sum, ← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, hE1, Matrix.mul_one,
      conjTranspose_mul, hrρ, hrσ]
  have hP i : frobeniusNormSq (P i) = (E i * σ).trace.re := by
    rw [frobeniusNormSq_eq_re_trace_mul_conjTranspose]
    simp only [P, conjTranspose_mul, hrE, hrσ]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt σ), hsσ, trace_mul_comm, Matrix.mul_assoc,
      hsE, trace_mul_comm]
  have hQ i : frobeniusNormSq (Q i) = (E i * ρ).trace.re := by
    rw [frobeniusNormSq_eq_re_trace_mul_conjTranspose]
    have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
    have h : Q i * (Q i)ᴴ = CFC.sqrt (E i) * (ρ * CFC.sqrt (E i)) := by
      simp only [Q, conjTranspose_mul, hrE, hrρ]
      calc _ = CFC.sqrt (E i) * CFC.sqrt ρ * (U * Uᴴ) * (CFC.sqrt ρ * CFC.sqrt (E i)) := by
            simp only [Matrix.mul_assoc]
        _ = CFC.sqrt (E i) * ((CFC.sqrt ρ * CFC.sqrt ρ) * CFC.sqrt (E i)) := by
            rw [hUU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hsρ]
    rw [h, trace_mul_comm, Matrix.mul_assoc, hsE, trace_mul_comm]
  have hF : rootFidelity ρ σ = ‖∑ i, ((P i)ᴴ * Q i).trace‖ := by
    rw [← hsum, htr, Complex.norm_real, Real.norm_of_nonneg (rootFidelity_nonneg ρ σ)]
  rw [hF]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ Real.le_sqrt_of_sq_le ?_)
  rw [← hP, ← hQ, mul_comm]
  exact norm_trace_conjTranspose_mul_sq_le_frobeniusNormSq _ _

/-- One minus the fidelity is at most the trace distance. -/
theorem one_sub_rootFidelity_le_traceDistance {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) :
    1 - rootFidelity ρ σ ≤ traceDistance ρ σ := by
  have hhalf : (1 : ℝ) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := optimalHypothesisTestError_le_petzOverlap hρ hσ hρ1 hσ1 hhalf hhalf
  rw [optimalHypothesisTestError_eq hρ.isHermitian hσ.isHermitian hρ1 hσ1,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.rpow_add (by norm_num),
    show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one, ← smul_sub, CFC.abs_smul,
    trace_smul, Complex.smul_re, smul_eq_mul, Real.norm_of_nonneg (by norm_num)] at h
  have hT : (CFC.abs (ρ - σ)).trace.re = 2 * traceDistance ρ σ := by
    rw [traceDistance, traceNorm_eq_re_trace_abs]
    ring
  have hF : petzOverlap (1 / 2) ρ σ ≤ rootFidelity ρ σ := by
    refine ((Complex.re_le_norm _).trans (le_of_eq ?_)).trans
      (norm_trace_sqrt_mul_sqrt_le_rootFidelity ρ σ)
    rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  rw [hT] at h
  linarith

/-- The trace distance is at most \(\sqrt{1-F^2}\). -/
theorem traceDistance_le_sqrt_one_sub_rootFidelity_sq {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) :
    traceDistance ρ σ ≤ √(1 - rootFidelity ρ σ ^ 2) := by
  have hH := hρ.isHermitian.sub hσ.isHermitian
  let P := hH.posPartSupportProj
  have hP : P.PosSemidef := hH.posPartSupportProj_posSemidef
  have hP1 : (1 - P).PosSemidef := le_iff.1 hH.posPartSupportProj_le_one
  let E : Bool → Matrix n n ℂ := fun b ↦ if b then P else 1 - P
  have hE b : (E b).PosSemidef := by cases b <;> simpa [E]
  have hE1 : ∑ b, E b = 1 := by simp [E]
  have hdiff : (P * ρ).trace.re - (P * σ).trace.re = traceDistance ρ σ := by
    rw [← (re_trace_posPart_eq_traceDistance hρ.isHermitian hσ.isHermitian
      (hρ1.trans hσ1.symm)).1, ← hH.posPartSupportProj_mul_self, Matrix.mul_sub, trace_sub,
      Complex.sub_re]
  have hsum {τ : Matrix n n ℂ} (hτ1 : τ.trace = 1) : ∑ b, (E b * τ).trace.re = 1 := by
    rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, hE1, Matrix.one_mul, hτ1, Complex.one_re]
  have hnn {τ : Matrix n n ℂ} (hτ : τ.PosSemidef) b : 0 ≤ (E b * τ).trace.re :=
    (hE b).re_trace_mul_nonneg hτ
  have h := (Real.one_sub_fidelity_le_and_le_sqrt (hnn hρ) (hnn hσ) (hsum hρ1) (hsum hσ1)).2
  have hT : traceDistance ρ σ ≤ (∑ b, |(E b * ρ).trace.re - (E b * σ).trace.re|) / 2 := by
    have h₁ := hsum hρ1
    have h₂ := hsum hσ1
    rw [Fintype.sum_bool] at h₁ h₂ ⊢
    have h₃ := le_abs_self ((E true * ρ).trace.re - (E true * σ).trace.re)
    have h₄ := neg_le_abs ((E false * ρ).trace.re - (E false * σ).trace.re)
    have h₅ : (E true * ρ).trace.re - (E true * σ).trace.re = traceDistance ρ σ := hdiff
    linarith
  exact hT.trans (h.trans (Real.sqrt_le_sqrt (sub_le_sub_left
    (pow_le_pow_left₀ (rootFidelity_nonneg ρ σ) (rootFidelity_le_sum_sqrt hρ hσ hE hE1) 2) 1)))

end Matrix
