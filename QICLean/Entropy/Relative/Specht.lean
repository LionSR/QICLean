/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.GoldenThompson
public import QICLean.Analysis.Real.Specht
import QICLean.Analysis.TraceNorm.JordanSupport
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Sharp entropy dual bound from spectral width

The exponential chord and Golden–Thompson give a centered exponential
moment bound and an entropy-penalized expectation bound. Dependence
on the observable is only through its spectral width.
-/

@[expose] public section

open NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {H ρ σ : Matrix n n ℂ} {l w : ℝ}
local notation "Mat" => Matrix n n ℂ

/-- Functional calculus transfers the exponential chord on a spectral interval. -/
theorem IsHermitian.exp_chord (hH : H.IsHermitian)
    (hs : ∀ x ∈ spectrum ℝ H, x ∈ Set.Icc l (l + w)) :
    Real.exp l • (1 : Mat) ≤ exp H ∧
    exp H ≤ Real.exp l • (1 + Real.expSecant w • (H - l • (1 : Mat))) := by
  have he : exp H = cfc Real.exp H :=
    (CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint).symm
  have hc (a : ℝ) : cfc (fun _ : ℝ ↦ a) H = a • (1 : Mat) := by
    rw [cfc_const _ H, Algebra.algebraMap_eq_smul_one]
  rw [he]
  constructor
  · rw [← hc]
    exact cfc_mono fun x hx ↦ Real.exp_le_exp.mpr (hs x hx).1
  have hu : cfc (fun x ↦ Real.exp l * (1 + Real.expSecant w * (x - l))) H =
      Real.exp l • (1 + Real.expSecant w • (H - l • (1 : Mat))) := by
    rw [cfc_const_mul .., cfc_add .., cfc_const_one ℝ H, cfc_const_mul .., cfc_sub ..,
      cfc_id' ℝ H, hc]
  rw [← hu]
  refine cfc_mono (fun x hx ↦ ?_)
  obtain ⟨hx₁, hx₂⟩ := hs x hx
  simpa only [← Real.exp_add, add_sub_cancel] using
    mul_le_mul_of_nonneg_left
      (Real.exp_le_one_add_expSecant_mul (sub_nonneg.mpr hx₁) (show x - l ≤ w by linarith))
      (Real.exp_pos l).le

/-- **Specht's inequality for a quantum state.** The state need not commute with
the observable and may be singular. -/
theorem log_trace_exp_mul_sub_le_logSpecht (hH : H.IsHermitian)
    (hσ : σ.PosSemidef) (ht : σ.trace = 1)
    (hw : 0 ≤ w) (hs : ∀ x ∈ spectrum ℝ H, x ∈ Set.Icc l (l + w)) :
    Real.log (exp H * σ).trace.re - (σ * H).trace.re ≤ Real.logSpecht w := by
  obtain ⟨hl, hu⟩ := hH.exp_chord hs
  have hp := hσ.re_trace_mul_le_re_trace_mul hl
  have hb := hσ.re_trace_mul_le_re_trace_mul hu
  simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, trace_add,
    trace_sub, trace_smul, ht, Complex.smul_re, Complex.one_re, Complex.add_re,
    Complex.sub_re, smul_eq_mul, mul_one] at hp hb
  have h := (Real.exp_pos l).trans_le hp
  have he := Real.log_sub_le_logSpecht hw (div_pos h (Real.exp_pos l))
    ((div_le_iff₀' (Real.exp_pos l)).mpr hb)
  rw [Real.log_div h.ne' (Real.exp_pos l).ne', Real.log_exp] at he
  rw [trace_mul_comm]
  linarith only [he]

/-- Sharp upper bound on a change in expectation after paying the relative entropy. -/
theorem trace_change_sub_relativeEntropy_le_logSpecht (hH : H.IsHermitian)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hσ : σ.PosDef) (hu : σ.trace = 1)
    (hw : 0 ≤ w) (hs : ∀ x ∈ spectrum ℝ H, x ∈ Set.Icc l (l + w)) :
    (H * (ρ - σ)).trace.re - quantumRelativeEntropy ρ σ ≤ Real.logSpecht w := by
  have h := re_trace_mul_sub_quantumRelativeEntropy_le_log_trace hρ ht hH hσ
  have h' := log_trace_exp_mul_sub_le_logSpecht hH hσ.posSemidef hu hw hs
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, trace_mul_comm H ρ, trace_mul_comm H σ]
  linarith only [h, h']

/-- A radius estimate for the entropy dual bound. -/
theorem trace_change_sub_relativeEntropy_le_logSpecht_of_norm (hH : H.IsHermitian)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hσ : σ.PosDef) (hu : σ.trace = 1)
    {r : ℝ} (hr : ‖H‖ ≤ r) :
    (H * (ρ - σ)).trace.re - quantumRelativeEntropy ρ σ ≤ Real.logSpecht (2 * r) := by
  have h := (norm_nonneg H).trans hr
  refine trace_change_sub_relativeEntropy_le_logSpecht hH hρ ht hσ hu (by positivity)
    (l := -r) ?_
  intro x hx
  rw [show -r + 2 * r = r by ring]
  exact abs_le.mp ((spectrum.norm_le_norm_of_mem hx).trans hr)

/-- Relative entropy between two faithful states is controlled by the
spectral width of their log-likelihood difference, in either direction. -/
theorem quantumRelativeEntropy_le_logSpecht (hρ : ρ.PosDef) (ht : ρ.trace = 1)
    (hσ : σ.PosDef) (hu : σ.trace = 1) (hw : 0 ≤ w)
    (hs : ∀ x ∈ spectrum ℝ (CFC.log σ - CFC.log ρ), x ∈ Set.Icc l (l + w)) :
    quantumRelativeEntropy ρ σ ≤ Real.logSpecht w := by
  have hh := (IsSelfAdjoint.log (a := σ)).isHermitian.sub
    (IsSelfAdjoint.log (a := ρ)).isHermitian
  have h := trace_change_sub_relativeEntropy_le_logSpecht hh hσ.posSemidef hu hρ ht hw hs
  rw [trace_mul_comm, Matrix.sub_mul, trace_sub, Complex.sub_re, quantumRelativeEntropy] at h
  rw [quantumRelativeEntropy, ← neg_sub (CFC.log σ) (CFC.log ρ), Matrix.mul_neg,
    trace_neg, Complex.neg_re]
  linarith only [h]

end Matrix
