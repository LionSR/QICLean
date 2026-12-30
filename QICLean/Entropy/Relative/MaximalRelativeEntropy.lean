/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Convexity.EnergyEntropyBalance
public import QICLean.Entropy.VonNeumann.Entropy
import Mathlib.MeasureTheory.Integral.Bochner.Set
import QICLean.Algebra.Hermitian.HermitianPartSum
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.OrthogonalResolution
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Entropy.Relative.SupportRelativeEntropyGap
import QICLean.Entropy.Relative.SupportRelativeModular

/-!
# The Belavkin–Staszewski bound and its equality case

On the finite-relative-entropy domain the Umegaki relative entropy is at most
the trace of the operator relative entropy. Equality holds precisely for
commuting matrices. Both matrices may be singular.

The reference is Hiai and Mosonyi, arXiv:1604.03089v4, Example 4.4.
The proof decomposes both matrices along the spectral projections of the
relative density on the support. Equality in the resulting sum inequality
identifies the square-root ratio on each summand.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open MeasureTheory

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
  {A B C : Matrix n n ℂ}

/-- Joint subadditivity of the Umegaki entropy, including singular pairs
satisfying the support condition. -/
theorem quantumRelativeEntropy_sum_le {A B : ι → Matrix n n ℂ}
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hker : ∀ i (v : n → ℂ), B i *ᵥ v = 0 → A i *ᵥ v = 0) :
    quantumRelativeEntropy (∑ i, A i) (∑ i, B i) ≤
      ∑ i, quantumRelativeEntropy (A i) (B i) := by
  apply sub_nonneg.mp
  rw [← (supportRelativeEntropyFamilyGapIntegrand_integrableOn_and_integral_eq
    A B hA hB hker).2]
  exact setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
    supportRelativeEntropyFamilyGapIntegrand_nonneg A B hA hB hker ht

/-- Relative entropy of a nonnegative multiple with respect to the
original matrix. -/
theorem quantumRelativeEntropy_smul_self (hB : B.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    quantumRelativeEntropy (c • B) B = (c * Real.log c) * B.trace.re := by
  unfold quantumRelativeEntropy
  rcases hc.eq_or_lt with rfl | hc
  · simp
  rw [log_smul_posSemidef hB hc, add_sub_cancel_right, Matrix.smul_mul, Matrix.mul_smul,
    hB.isHermitian.mul_supportProj_self, smul_smul, trace_smul, Complex.smul_re, smul_eq_mul]

/-- Equality in joint subadditivity for pairs of the form `(r i • Y i, Y i)`
forces the two sums to commute. This is the equality step in the reverse
test for arXiv:1604.03089v4, Example 4.4. -/
theorem commute_of_quantumRelativeEntropy_sum_smul_eq {Y : ι → Matrix n n ℂ}
    {r : ι → ℝ} (hY : ∀ i, (Y i).PosSemidef) (hr : ∀ i, 0 ≤ r i)
    (he : quantumRelativeEntropy (∑ i, r i • Y i) (∑ i, Y i) =
      ∑ i, quantumRelativeEntropy (r i • Y i) (Y i)) :
    Commute (∑ i, r i • Y i) (∑ i, Y i) := by
  let A := ∑ i, r i • Y i
  let B := ∑ i, Y i
  have hA : A.PosSemidef := posSemidef_sum _ fun i _ ↦ (hY i).smul (hr i)
  have hB : B.PosSemidef := posSemidef_sum _ fun i _ ↦ hY i
  let Z := CFC.sqrt A * hB.supportInvSqrt
  have hker (i : ι) (v : n → ℂ) (hv : Y i *ᵥ v = 0) : (r i • Y i) *ᵥ v = 0 := by
    rw [smul_mulVec, hv, smul_zero]
  have hi (i : ι) : Z * Y i = Real.sqrt (r i) • Y i := by
    have h := supportRelativeModular_sqrt_ratio_eq_of_resolvent_mulVec_eq
      ((hY i).smul (hr i)) (hY i) hA hB
      (fun {_} ht ↦ supportRelativeModular_resolvent_mulVec_eq_of_relativeEntropy_sum_eq
        (fun j ↦ r j • Y j) Y (fun j ↦ (hY j).smul (hr j)) hY hker he ht i)
    have hh := congrArg (· * Y i) h
    simp only [Matrix.mul_assoc, (hY i).isHermitian.supportProj_mul_self] at hh
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hY i).sqrt_smul (hr i), Matrix.smul_mul,
      (hY i).sqrt_mul_supportInvSqrt, Matrix.smul_mul, (hY i).supportProj_mul_self] at hh
    exact hh.symm
  have hz : Z * B = CFC.sqrt A * CFC.sqrt B := by
    rw [show Z = CFC.sqrt A * hB.supportInvSqrt from rfl, Matrix.mul_assoc,
      show hB.supportInvSqrt * B = CFC.sqrt B from by
        calc
          _ = hB.supportInvSqrt * (CFC.sqrt B * CFC.sqrt B) := by
            rw [CFC.sqrt_mul_sqrt_self B hB.nonneg]
          _ = CFC.sqrt B := by
            rw [← Matrix.mul_assoc, hB.supportInvSqrt_mul_sqrt, hB.supportProj_mul_sqrt]]
  have hh : (CFC.sqrt A * CFC.sqrt B).IsHermitian := by
    rw [← hz, show B = ∑ i, Y i from rfl, Finset.mul_sum]
    exact isHermitian_sum _ fun i _ ↦ by
      rw [hi]
      exact (hY i).isHermitian.smul (IsSelfAdjoint.all _)
  have hc : Commute (CFC.sqrt A) (CFC.sqrt B) := by
    have h := hh.eq
    rw [conjTranspose_mul, (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq] at h
    exact h.symm
  have h := hc.pow_pow 2 2
  rw [sq, sq, CFC.sqrt_mul_sqrt_self A hA.nonneg, CFC.sqrt_mul_sqrt_self B hB.nonneg] at h
  exact h


/-- A finite reverse test. The three matrices are sums of the same
positive matrices with coefficients `u`, `1` and `u log u`, respectively.
For commuting inputs each summand intertwines the corresponding pair.
See arXiv:1604.03089v4, Example 4.4. -/
theorem exists_operatorRelativeEntropy_decomposition (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hker : ∀ v : n → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0) :
    ∃ (s : Finset ℝ) (Y : s → Matrix n n ℂ),
      (∀ i : s, 0 ≤ (i : ℝ)) ∧ (∀ i, (Y i).PosSemidef) ∧
      (∑ i : s, (i : ℝ) • Y i) = A ∧ (∑ i, Y i) = B ∧
      (∑ i : s, ((i : ℝ) * Real.log i) • Y i) = operatorRelativeEntropy A hB ∧
      (Commute A B → ∀ i : s, A * Y i = Y i * ((i : ℝ) • B)) := by
  let S := CFC.sqrt B
  let R := hB.supportInvSqrt
  let X := R * A * R
  have hS : S.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hR : R.IsHermitian := hB.supportInvSqrt_isHermitian
  have hX : X.PosSemidef := by
    have h := hA.conjTranspose_mul_mul_same R
    rwa [hR.eq] at h
  have hAX : S * X * S = A := by
    rw [show X = R * A * R from rfl, ← Matrix.mul_assoc S _ R, ← Matrix.mul_assoc S R,
      Matrix.mul_assoc _ R, show S * R = hB.supportProj from hB.sqrt_mul_supportInvSqrt,
      show R * S = hB.supportProj from hB.supportInvSqrt_mul_sqrt]
    exact hB.isHermitian.supportProj_mul_mul_supportProj_of_mulVec_kernel_le hA.isHermitian hker
  let s := hX.isHermitian.eigenvalueSet
  let P (i : s) := hX.isHermitian.spectralProj i
  have hp : IsOrthogonalResolution P := hX.isHermitian.isOrthogonalResolution_spectralProj
  let Y (i : s) := S * P i * S
  have hE (f : ℝ → ℝ) :
      (∑ i : s, f i • Y i) = S * hX.isHermitian.cfc f * S := by
    rw [hX.isHermitian.cfc_eq_sum_smul_spectralProj, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Complex.coe_smul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨s, Y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property
    rw [← hj]
    exact hX.eigenvalues_nonneg j
  · intro i
    have hi : (P i).PosSemidef :=
      (hX.isHermitian.isHermitian_spectralProj i).posSemidef_of_mul_self (hp.mul_self i)
    have h := hi.conjTranspose_mul_mul_same S
    rwa [hS.eq] at h
  · have h := hE id
    rw [hX.isHermitian.cfc_id, hAX] at h
    exact h
  · dsimp only [Y]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hp.sum_eq, Matrix.mul_one, hSS]
  · have h := hE (fun x ↦ x * Real.log x)
    rw [← hX.isHermitian.self_mul_cfc, ← hX.isHermitian.cfc_eq] at h
    exact h.trans (operatorRelativeEntropy_eq_sqrt_mul hA hB hker).symm
  · intro hc i
    have hSA : S * A = A * S := by
      rw [show S = CFC.sqrt B from rfl, hB.sqrt_eq_cfc_real_sqrt, ← hB.isHermitian.cfc_eq]
      exact ConditionalMovement.QuantumSSA.cfc_intertwine
        hB.isHermitian hB.isHermitian A hc.symm.eq Real.sqrt
    have hBX : B * X = A := by
      have hBR : B * R = S := by
        calc
          _ = S * (S * R) := by rw [← Matrix.mul_assoc, hSS]
          _ = S := by
            rw [show S * R = hB.supportProj from hB.sqrt_mul_supportInvSqrt]
            exact hB.sqrt_mul_supportProj
      rw [show X = R * A * R from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hBR, hSA,
        Matrix.mul_assoc, show S * R = hB.supportProj from hB.sqrt_mul_supportInvSqrt]
      exact hB.isHermitian.mul_supportProj_eq_self_of_mulVec_kernel_le hker
    have hXB : X * B = A := by
      have h := congrArg Matrix.conjTranspose hBX
      rwa [conjTranspose_mul, hX.isHermitian.eq, hB.isHermitian.eq, hA.isHermitian.eq] at h
    have hPB : P i * B = B * P i :=
      (hX.isHermitian.commute_spectralProj (hXB.trans hBX.symm) i).eq
    have hXP : X * P i = (i : ℝ) • P i := by
      have h := hX.isHermitian.eq_hom
      rw [IsOrthogonalResolution.hom_apply] at h
      conv_lhs => lhs; rw [h]
      change (∑ j : s, ((j : ℝ) : ℂ) • P j) * P i = _
      rw [Matrix.sum_mul, Finset.sum_eq_single i]
      · rw [Matrix.smul_mul, hp.mul_self, Complex.coe_smul]
      · intro j _ hj
        rw [Matrix.smul_mul, hp.mul_of_ne hj, smul_zero]
      · simp
    have hAP : A * P i = (i : ℝ) • (P i * B) := by
      rw [← hBX, Matrix.mul_assoc, hXP, Matrix.mul_smul, hPB]
    have hBS : B * S = S * B := by rw [← hSS, Matrix.mul_assoc]
    rw [show Y i = S * P i * S from rfl, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A, ← hSA,
      Matrix.mul_assoc S A, hAP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.mul_assoc, hBS]


/-- The Umegaki relative entropy is at most the Belavkin–Staszewski
relative entropy. Equality holds precisely for commuting matrices.
Hiai and Mosonyi, arXiv:1604.03089v4, Example 4.4. -/
theorem quantumRelativeEntropy_le_trace_operatorRelativeEntropy_and_eq_iff
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : ∀ v : n → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0) :
    quantumRelativeEntropy A B ≤ (operatorRelativeEntropy A hB).trace.re ∧
      (quantumRelativeEntropy A B = (operatorRelativeEntropy A hB).trace.re ↔
        Commute A B) := by
  obtain ⟨s, Y, hr, hY, h₁, h₂, hf, hc⟩ :=
    exists_operatorRelativeEntropy_decomposition hA hB hker
  have he : (operatorRelativeEntropy A hB).trace.re =
      ∑ i : s, quantumRelativeEntropy ((i : ℝ) • Y i) (Y i) := by
    rw [← hf, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [quantumRelativeEntropy_smul_self (hY i) (hr i), trace_smul, Complex.smul_re,
      smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [he, ← h₁, ← h₂]
    exact quantumRelativeEntropy_sum_le (fun i ↦ (hY i).smul (hr i)) hY fun i v hv ↦ by
      rw [smul_mulVec, hv, smul_zero]
  · rw [he, ← h₁, ← h₂]
    exact commute_of_quantumRelativeEntropy_sum_smul_eq hY hr
  · intro h
    have ht (i : s) :
        (((i : ℝ) • Y i) * (CFC.log A - CFC.log B)).trace =
          (((i : ℝ) * Real.log i) • Y i).trace := by
      rcases (hr i).eq_or_lt with hz | hi
      · simp [← hz]
      have hlog : CFC.log A * Y i = Y i * CFC.log ((i : ℝ) • B) :=
        ConditionalMovement.QuantumSSA.cfc_intertwine hA.isHermitian
          (hB.smul hi.le).isHermitian (Y i) (hc h i) Real.log
      have hy : Y i * hB.isHermitian.supportProj = Y i := by
        refine hB.isHermitian.mul_supportProj_eq_self_of_mulVec_kernel_le fun v hv ↦ ?_
        rw [← h₂] at hv
        exact PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero hY hv i
      rw [Matrix.smul_mul, trace_smul, Matrix.mul_sub, trace_sub,
        Matrix.trace_mul_comm (Y i) (CFC.log A), hlog, log_smul_posSemidef hB hi,
        Matrix.mul_add, Matrix.mul_smul, hy, trace_add, add_sub_cancel_right,
        trace_smul, smul_smul, trace_smul]
    unfold quantumRelativeEntropy
    conv_lhs => arg 1; arg 1; lhs; rw [← h₁]
    rw [Matrix.sum_mul, trace_sum, ← hf, trace_sum]
    exact congrArg Complex.re (Finset.sum_congr rfl fun i _ ↦ ht i)

/-- The trace form of matrix energy–entropy balance. -/
theorem EnergyEntropyBound.quantumRelativeEntropy_le {β : ℝ}
    (h : EnergyEntropyBound β A B C) :
    quantumRelativeEntropy A B ≤ β * C.trace.re := by
  refine (quantumRelativeEntropy_le_trace_operatorRelativeEntropy_and_eq_iff
    h.left h.right h.support).1.trans ?_
  have ht := (Complex.nonneg_iff.mp (Matrix.le_iff.mp h.le).trace_nonneg).1
  rwa [trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul, sub_nonneg] at ht


/-- The trace inequality is saturated precisely when the correlation
matrices commute and the full matrix inequality is saturated. -/
theorem EnergyEntropyBound.quantumRelativeEntropy_eq_iff {β : ℝ}
    (h : EnergyEntropyBound β A B C) :
    quantumRelativeEntropy A B = β * C.trace.re ↔
      Commute A B ∧ operatorRelativeEntropy A h.right = β • C := by
  obtain ⟨hl, he⟩ := quantumRelativeEntropy_le_trace_operatorRelativeEntropy_and_eq_iff
    h.left h.right h.support
  constructor
  · intro ht
    have hp := Matrix.le_iff.mp h.le
    have htr := Complex.nonneg_iff.mp hp.trace_nonneg
    have hr := htr.1
    rw [trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul, sub_nonneg] at hr
    have heq := le_antisymm hl (hr.trans ht.ge)
    refine ⟨he.mp heq, Eq.symm (sub_eq_zero.mp (hp.trace_eq_zero_iff.mp ?_))⟩
    refine Complex.ext ?_ htr.2.symm
    rw [trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul, ← heq, ht,
      sub_self, Complex.zero_re]
  · rintro ⟨hc, ht⟩
    rw [he.mpr hc, ht, trace_smul, Complex.smul_re, smul_eq_mul]


end Matrix
