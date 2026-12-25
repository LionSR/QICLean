/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.HermitianMatrixCone
public import QICLean.Analysis.Real.ConeBaseNorm
public import QICLean.Analysis.TraceNorm.TraceDistance
import QICLean.Analysis.Optimization.TraceEffectTesting
import QICLean.Analysis.TraceNorm.JordanSupport

/-!
# The base norm of the positive semidefinite cone

For the cone of positive semidefinite matrices and the trace functional, the negativity of a
Hermitian matrix is the trace of its negative part and the base norm is the trace norm
(arXiv:1102.5170, Section 3).
-/

@[expose] public section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace SemidefiniteProgram.HermitianMatrix

variable {n : Type*} [Fintype n]

/-- The trace as a linear functional on Hermitian matrices. -/
noncomputable def traceFunctional (n : Type*) [Fintype n] : StrongDual ℝ (HermitianMatrix n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (toMatrix n A).trace.re
      map_add' := fun A B ↦ by simp [trace_add]
      map_smul' := fun r A ↦ by simp [trace_smul] }

@[simp] theorem traceFunctional_apply (A : HermitianMatrix n) :
    traceFunctional n A = (toMatrix n A).trace.re := rfl

theorem traceFunctional_nonneg {A : HermitianMatrix n} (hA : A ∈ psdCone n) :
    0 ≤ traceFunctional n A :=
  (Complex.nonneg_iff.1 ((mem_psdCone_iff n A).1 hA).trace_nonneg).1

theorem traceFunctional_pos {A : HermitianMatrix n} (hA : A ∈ psdCone n) (hA₀ : A ≠ 0) :
    0 < traceFunctional n A := by
  classical
  have h := (mem_psdCone_iff n A).1 hA
  refine (traceFunctional_nonneg hA).lt_of_ne' fun h0 ↦ hA₀ ?_
  apply toMatrix_injective
  rw [toMatrix_zero]
  exact h.trace_eq_zero_iff.1 (Complex.ext h0 (Complex.nonneg_iff.1 h.trace_nonneg).2.symm)

open scoped Classical in
private theorem re_trace_negPart_le {X B : Matrix n n ℂ} (hX : X.IsHermitian)
    (hB : B.PosSemidef) (hXB : (X + B).PosSemidef) : (X⁻).trace.re ≤ B.trace.re := by
  have h₁ := (le_iff.1 hX.posPartSupportProj_le_one).re_trace_mul_nonneg hXB
  have h₂ := hX.posPartSupportProj_posSemidef.re_trace_mul_nonneg hB
  have h₃ := congrArg (fun X : Matrix n n ℂ ↦ X.trace.re) (CFC.posPart_sub_negPart X hX)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, hX.posPartSupportProj_mul_self] at h₁
  simp only [trace_sub, trace_add, Complex.sub_re, Complex.add_re] at h₁ h₃
  linarith

private theorem negativity_psdCone_of_decomposition {A N : HermitianMatrix n}
    (hN : (toMatrix n N).PosSemidef) (hAN : (toMatrix n A + toMatrix n N).PosSemidef)
    (h : ∀ B : Matrix n n ℂ, B.PosSemidef → (toMatrix n A + B).PosSemidef →
      (toMatrix n N).trace.re ≤ B.trace.re) :
    (psdCone n).negativity (traceFunctional n) A = (toMatrix n N).trace.re := by
  have hN' : N ∈ psdCone n := (mem_psdCone_iff n N).2 hN
  have hAN' : A + N ∈ psdCone n := (mem_psdCone_iff n _).2 (by rwa [toMatrix_add])
  refine ProperCone.negativity_eq_of_forall_le (C := psdCone n) (e := traceFunctional n) (v := A)
    (c := N) (fun _ ↦ traceFunctional_nonneg) hN' hAN'
    fun B hB hAB ↦ ?_
  exact h _ ((mem_psdCone_iff n B).1 hB) (by
    have h' := (mem_psdCone_iff n _).1 hAB
    rwa [toMatrix_add] at h')

open scoped Classical in
/-- The negativity of a Hermitian matrix for the cone of positive semidefinite matrices is the
trace of its negative part. -/
theorem negativity_psdCone (A : HermitianMatrix n) :
    (psdCone n).negativity (traceFunctional n) A = ((toMatrix n A)⁻).trace.re := by
  have hH := toMatrix_isHermitian n A
  have hneg : ((toMatrix n A)⁻).PosSemidef := nonneg_iff_posSemidef.1 (CFC.negPart_nonneg _)
  have hpos : ((toMatrix n A)⁺).PosSemidef := nonneg_iff_posSemidef.1 (CFC.posPart_nonneg _)
  have hnp : toMatrix n A + (toMatrix n A)⁻ = (toMatrix n A)⁺ :=
    (sub_eq_iff_eq_add.1 (CFC.posPart_sub_negPart (toMatrix n A) hH)).symm
  have hN := toMatrix_ofMatrix n _ hneg.isHermitian
  rw [← hN]
  exact negativity_psdCone_of_decomposition (by rwa [hN]) (by rwa [hN, hnp])
    fun B hB hAB ↦ by rw [hN]; exact re_trace_negPart_le hH hB hAB

/-- The base norm of the positive semidefinite cone is the trace norm. -/
theorem baseNorm_psdCone [DecidableEq n] (A : HermitianMatrix n) :
    (psdCone n).baseNorm (traceFunctional n) A = traceNorm (toMatrix n A) := by
  have hH := toMatrix_isHermitian n A
  have h := congrArg (fun X : Matrix n n ℂ ↦ X.trace.re)
    (CFC.posPart_sub_negPart (toMatrix n A) hH)
  simp only [trace_sub, Complex.sub_re] at h
  rw [ProperCone.baseNorm, negativity_psdCone, traceFunctional_apply,
    hH.traceNorm_eq_re_trace_posPart_add_negPart]
  linarith

end SemidefiniteProgram.HermitianMatrix
