/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.MaximalRelativeEntropy
public import QICLean.Entropy.Relative.LiebTraceExponential
public import QICLean.Entropy.Relative.Pinsker
import QICLean.Analysis.Support.InverseSandwich
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Entropy.Relative.KleinInequality
import QICLean.Entropy.Relative.SupportIntegral

/-!
# Variational bounds from energy–entropy balance

Let `A,B,C` satisfy the matrix energy–entropy inequality of
arXiv:2311.18706, Theorem 3.4. Replace the second correlation by an
upper bound `D` and introduce a Hermitian potential `V`. A bound on
`β tr C + tr (A V)` then controls `tr A` by the partition function
`tr exp (log D - V)`. The potential and reference matrix need not commute.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open NormedSpace

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
  {A B C D V : Matrix n n ℂ} {β : ℝ}

/-- The reference correlation may be replaced by an upper bound.
This follows by adjoining the pair `(0, D - B)` to the sum inequality. -/
theorem EnergyEntropyBound.mono_right (h : EnergyEntropyBound β A B C) (hBD : B ≤ D) :
    EnergyEntropyBound β A D C := by
  have h₀ : EnergyEntropyBound β (0 : Matrix n n ℂ) (D - B) 0 :=
    ⟨PosSemidef.zero, Matrix.le_iff.mp hBD, isHermitian_zero, fun _ _ ↦ zero_mulVec _,
      by simp [operatorRelativeEntropy]⟩
  let X : Bool → Matrix n n ℂ := fun b ↦ if b then A else 0
  let Y : Bool → Matrix n n ℂ := fun b ↦ if b then B else D - B
  let Z : Bool → Matrix n n ℂ := fun b ↦ if b then C else 0
  have ht (i : Bool) : EnergyEntropyBound β (X i) (Y i) (Z i) := by
    cases i
    · exact h₀
    · exact h
  simpa [Fintype.sum_bool, X, Y, Z] using EnergyEntropyBound.sum ht

/-- A relative entropy lower bound with an arbitrary Hermitian potential.
It includes zero mass and uses `log 0 = 0` in the functional calculus. -/
theorem trace_sub_le_quantumRelativeEntropy_add_trace_mul (hA : A.PosSemidef)
    (D : Matrix n n ℂ) (hV : V.IsHermitian) (t : ℝ) :
    A.trace.re - Real.exp t * (exp (CFC.log D - V)).trace.re ≤
      quantumRelativeEntropy A D + (A * V).trace.re - t * A.trace.re := by
  have hy : (exp (-V + CFC.log D)).PosDef :=
    (hV.neg.add (IsSelfAdjoint.log (a := D)).isHermitian).posDef_exp
  have hyt := hy.smul (Real.exp_pos t)
  have hk := re_trace_sub_re_trace_le_quantumRelativeEntropy hA hyt.posSemidef
    fun _ hv ↦ by rw [eq_zero_of_mulVec_eq_zero hyt.det_pos.ne' hv, mulVec_zero]
  rw [quantumRelativeEntropy_smul_right A hy (Real.exp_pos t),
    quantumRelativeEntropy_exp_add_log _ _ hV.neg, Matrix.mul_neg, trace_neg,
    Complex.neg_re, sub_neg_eq_add, Real.log_exp, trace_smul, Complex.smul_re,
    smul_eq_mul, add_comm (-V), ← sub_eq_add_neg] at hk
  exact hk

/-- An energy estimate with an additive error gives a trace bound with
the same error. -/
theorem EnergyEntropyBound.trace_le_exp_mul_add (h : EnergyEntropyBound β A B C)
    (hBD : B ≤ D) (hV : V.IsHermitian) {t e : ℝ}
    (hC : β * C.trace.re + (A * V).trace.re ≤ t * A.trace.re + e) :
    A.trace.re ≤ Real.exp t * (exp (CFC.log D - V)).trace.re + e := by
  linarith [trace_sub_le_quantumRelativeEntropy_add_trace_mul h.left D hV t,
    (h.mono_right hBD).quantumRelativeEntropy_le]

/-- The logarithmic variational bound with its exact relative-entropy
remainder. Both arguments of the remainder have trace one. -/
theorem quantumRelativeEntropy_add_trace_mul_eq (hA : A.PosSemidef)
    (ht : 0 < A.trace.re) (D : Matrix n n ℂ) (hV : V.IsHermitian) :
    let T := A.trace.re
    let Y := exp (CFC.log D - V)
    let Z := Y.trace.re
    quantumRelativeEntropy A D + (A * V).trace.re =
      T * Real.log (T / Z) + T * quantumRelativeEntropy (T⁻¹ • A) (Z⁻¹ • Y) := by
  let T := A.trace.re
  let Y := exp (CFC.log D - V)
  let Z := Y.trace.re
  have : Nonempty n := by
    by_contra! hn
    simp at ht
  have hy : Y.PosDef := ((IsSelfAdjoint.log (a := D)).isHermitian.sub hV).posDef_exp
  have hz : 0 < Z := (Complex.pos_iff.mp hy.trace_pos).1
  have htz : 0 < T / Z := div_pos ht hz
  have hty := hy.smul htz
  have hm := quantumRelativeEntropy_smul_support hA hty.posSemidef
    (fun _ hv ↦ by rw [eq_zero_of_mulVec_eq_zero hty.det_pos.ne' hv, mulVec_zero])
    (inv_pos.mpr ht)
  have hc : T⁻¹ * (T / Z) = Z⁻¹ := by rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ ht.ne',
    one_mul]
  have he : quantumRelativeEntropy A Y =
      quantumRelativeEntropy A D + (A * V).trace.re := by
    rw [show Y = exp (-V + CFC.log D) from by rw [add_comm, ← sub_eq_add_neg],
      quantumRelativeEntropy_exp_add_log _ _ hV.neg, Matrix.mul_neg, trace_neg, Complex.neg_re,
      sub_neg_eq_add]
  rw [smul_smul, hc, quantumRelativeEntropy_smul_right A hy htz, he] at hm
  change _ = T * Real.log (T / Z) + T * quantumRelativeEntropy (T⁻¹ • A) (Z⁻¹ • Y)
  rw [hm, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  dsimp only [T]
  ring

/-- A trace-norm stability estimate for the logarithmic energy–entropy
bound. It measures the deviation of the normalized correlation from
the normalized exponential of the potential and the reference logarithm. -/
theorem EnergyEntropyBound.traceNorm_sq_le (h : EnergyEntropyBound β A B C)
    (hBD : B ≤ D) (ht : 0 < A.trace.re) (hV : V.IsHermitian) :
    let T := A.trace.re
    let Y := exp (CFC.log D - V)
    let Z := Y.trace.re
    T * Real.log (T / Z) + T / 2 * (T⁻¹ • A - Z⁻¹ • Y).traceNorm ^ 2 ≤
      β * C.trace.re + (A * V).trace.re := by
  let T := A.trace.re
  let Y := exp (CFC.log D - V)
  let Z := Y.trace.re
  have : Nonempty n := by
    by_contra! hn
    simp at ht
  have hy : Y.PosDef := ((IsSelfAdjoint.log (a := D)).isHermitian.sub hV).posDef_exp
  have hz : 0 < Z := (Complex.pos_iff.mp hy.trace_pos).1
  have hnorm {M : Matrix n n ℂ} (hM : M.IsHermitian) (hp : 0 < M.trace.re) :
      (M.trace.re⁻¹ • M).trace = 1 := by
    rw [trace_smul, Complex.real_smul, Complex.ofReal_inv, ← hM.trace_eq_ofReal_re,
      inv_mul_cancel₀ (fun h0 ↦ hp.ne' (by rw [h0, Complex.zero_re]))]
  have hσ := hy.smul (inv_pos.mpr hz)
  have hp := half_mul_traceNorm_sub_sq_le_quantumRelativeEntropy
    (h.left.smul (inv_pos.mpr ht).le) (hnorm h.left.isHermitian ht)
    hσ.posSemidef (hnorm hy.isHermitian hz)
    (fun _ hv ↦ by rw [eq_zero_of_mulVec_eq_zero hσ.det_pos.ne' hv, mulVec_zero])
  refine le_trans ?_ (add_le_add_left (h.mono_right hBD).quantumRelativeEntropy_le
    (A * V).trace.re)
  rw [quantumRelativeEntropy_add_trace_mul_eq h.left ht D hV]
  apply add_le_add_right
  simpa only [← mul_assoc, mul_one_div] using mul_le_mul_of_nonneg_left hp ht.le


/-- The logarithmic variational bound, with zero trace allowed. -/
theorem EnergyEntropyBound.trace_mul_log_div_le (h : EnergyEntropyBound β A B C)
    (hBD : B ≤ D) (hV : V.IsHermitian) :
    A.trace.re * Real.log (A.trace.re / (exp (CFC.log D - V)).trace.re) ≤
      β * C.trace.re + (A * V).trace.re := by
  rcases (Complex.nonneg_iff.mp h.left.trace_nonneg).1.eq_or_lt with hz | ht
  · have hA := h.left.trace_eq_zero_iff.mp (by
      rw [h.left.isHermitian.trace_eq_ofReal_re, ← hz, Complex.ofReal_zero])
    simpa [hA, quantumRelativeEntropy] using h.quantumRelativeEntropy_le
  · exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (half_pos ht).le (sq_nonneg _))) (h.traceNorm_sq_le hBD ht hV)


/-- Scaling the second argument of operator relative entropy subtracts
the scalar logarithm times the first matrix, including singular pairs. -/
theorem operatorRelativeEntropy_smul_right (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : ∀ v : n → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0) {c : ℝ} (hc : 0 < c) :
    operatorRelativeEntropy A (hB.smul hc.le) =
      operatorRelativeEntropy A hB - Real.log c • A := by
  let R := hB.supportInvSqrt
  let X := R * A * R
  obtain ⟨hX, hrec⟩ : X.PosSemidef ∧ CFC.sqrt B * X * CFC.sqrt B = A :=
    hA.supportInvSqrt_normalization hB hker
  have hk (v : n → ℂ) (hv : (c • B) *ᵥ v = 0) : A *ᵥ v = 0 :=
    hker v ((smul_eq_zero_iff_right hc.ne').mp ((smul_mulVec c B v).symm.trans hv))
  have hx : (hB.smul hc.le).supportInvSqrt * A * (hB.smul hc.le).supportInvSqrt = c⁻¹ • X := by
    rw [hB.supportInvSqrt_smul hc, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← mul_inv, Real.mul_self_sqrt hc.le]
  rw [operatorRelativeEntropy_eq_sqrt_mul hA _ hk, operatorRelativeEntropy_eq_sqrt_mul hA hB hker]
  dsimp only
  rw [hx, hB.sqrt_smul hc.le, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt hc.le, Matrix.smul_mul (c⁻¹), Matrix.mul_smul _ (c⁻¹),
    Matrix.smul_mul (c⁻¹), smul_inv_smul₀ hc.ne', log_smul_posSemidef hX (inv_pos.mpr hc),
    Real.log_inv, Matrix.mul_add X, Matrix.mul_smul X, hX.isHermitian.mul_supportProj_self,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    show CFC.sqrt B * X * CFC.sqrt B = A from hrec, neg_smul, add_comm, sub_eq_add_neg]

/-- If the second weight is rescaled, its logarithm is the correction
to the energy term in the matrix inequality. -/
theorem EnergyEntropyBound.smul_right (h : EnergyEntropyBound β A B C)
    {c : ℝ} (hc : 0 < c) :
    EnergyEntropyBound 1 A (c • B) (β • C - Real.log c • A) := by
  refine ⟨h.left, h.right.smul hc.le, (h.hermitian.smul (IsSelfAdjoint.all β)).sub
    (h.left.isHermitian.smul (IsSelfAdjoint.all _)), ?_, ?_⟩
  · intro v hv
    rw [smul_mulVec, smul_eq_zero_iff_right hc.ne'] at hv
    exact h.support v hv
  · rw [one_smul, operatorRelativeEntropy_smul_right h.left h.right h.support hc]
    exact sub_le_sub h.le le_rfl


end Matrix
