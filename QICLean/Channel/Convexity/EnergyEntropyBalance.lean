/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Convexity.OperatorRelativeEntropy
import QICLean.Algebra.Hermitian.HermitianPartSum
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# Matrix energy–entropy balance

The feasible triples in the matrix energy–entropy inequality of Fawzi,
Fawzi and Scalet (arXiv:2311.18706, Theorem 3.4) form a cone. Positive
linear maps act on these triples. Both facts hold on the boundary where
the two correlation matrices may have a common kernel.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The matrix energy–entropy conditions in arXiv:2311.18706, Theorem 3.4.
The first two matrices give the two orderings of a correlation, and the
last matrix gives the energy change. -/
structure EnergyEntropyBound (β : ℝ) (A B C : Matrix n n ℂ) : Prop where
  left : A.PosSemidef
  right : B.PosSemidef
  hermitian : C.IsHermitian
  support : ∀ v : n → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0
  le : operatorRelativeEntropy A right ≤ β • C

variable {A B C : Matrix n n ℂ} {β : ℝ}

/-- Positive linear images preserve all the matrix energy–entropy conditions. -/
theorem EnergyEntropyBound.map (h : EnergyEntropyBound β A B C)
    {T : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hT : IsPositiveMap T) :
    EnergyEntropyBound β (T A) (T B) (T C) := by
  obtain ⟨hk, hle⟩ := hT.operatorRelativeEntropy_map h.left h.right h.support
  refine ⟨hT _ h.left, hT _ h.right, hT.map_isHermitian h.hermitian, hk, hle.trans ?_⟩
  have hh := hT.map_le_map h.le
  rwa [T.map_smul_of_tower] at hh

/-- A common nonnegative scale may be applied to all three matrices,
for instance the reciprocal of a partition function. -/
theorem EnergyEntropyBound.smul (h : EnergyEntropyBound β A B C)
    {c : ℝ} (hc : 0 ≤ c) :
    EnergyEntropyBound β (c • A) (c • B) (c • C) :=
  h.map (T := c • LinearMap.id) fun _ hX ↦ hX.smul hc

/-- Energy–entropy bounds at one inverse temperature may be summed. -/
theorem EnergyEntropyBound.sum {ι : Type*} [Fintype ι] {A B C : ι → Matrix n n ℂ}
    (h : ∀ i, EnergyEntropyBound β (A i) (B i) (C i)) :
    EnergyEntropyBound β (∑ i, A i) (∑ i, B i) (∑ i, C i) := by
  refine ⟨posSemidef_sum _ fun i _ ↦ (h i).left, posSemidef_sum _ fun i _ ↦ (h i).right,
    isHermitian_sum _ fun i _ ↦ (h i).hermitian,
    fun _ hv ↦ PosSemidef.sum_mulVec_eq_zero_of_kernel_le (fun i ↦ (h i).right)
      (fun i ↦ (h i).support) hv, ?_⟩
  refine (operatorRelativeEntropy_sum_le (fun i ↦ (h i).left) (fun i ↦ (h i).right)
    (fun i ↦ (h i).support)).trans ?_
  rw [Finset.smul_sum]
  exact Finset.sum_le_sum fun i _ ↦ (h i).le

/-- The supporting lines of `x log x`, applied to operator relative entropy. -/
theorem affine_le_operatorRelativeEntropy (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : ∀ v : n → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0) (t : ℝ) :
    (1 + t) • A - Real.exp t • B ≤ operatorRelativeEntropy A hB := by
  obtain ⟨X, hX, hXA, hf⟩ := exists_sqrt_mul_log_eq_operatorRelativeEntropy hA hB hker
  have ha : cfc (fun x : ℝ ↦ (1 + t) * x - Real.exp t * 1) X =
      (1 + t) • X - Real.exp t • (1 : Matrix n n ℂ) := by
    have := hX.isHermitian.isSelfAdjoint
    rw [cfc_sub .., cfc_const_mul .., cfc_const_mul .., cfc_const_one ℝ X, cfc_id' ℝ X]
  have hl : cfc (fun x : ℝ ↦ x * Real.log x) X = X * CFC.log X := by
    rw [hX.isHermitian.cfc_eq, CFC.log, hX.isHermitian.cfc_eq, hX.isHermitian.self_mul_cfc]
  have hh : (1 + t) • X - Real.exp t • (1 : Matrix n n ℂ) ≤ X * CFC.log X := by
    rw [← ha, ← hl]
    refine cfc_mono (fun x hx ↦ ?_) (hg := X.finite_real_spectrum.continuousOn _)
    rcases (spectrum_nonneg_of_nonneg hX.nonneg hx).eq_or_lt with rfl | hx
    · simpa using (Real.exp_pos t).le
    · have h := Real.add_one_le_exp (t - Real.log x)
      rw [Real.exp_sub, Real.exp_log hx] at h
      linarith [(le_div_iff₀ hx).mp h]
  have hp := (Matrix.le_iff.mp hh).conjTranspose_mul_mul_same (CFC.sqrt B)
  have hs := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  rw [hs.eq, Matrix.mul_sub, Matrix.sub_mul, hf, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hXA, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self _ hB.nonneg] at hp
  exact Matrix.le_iff.mpr hp

/-- A family of linear constraints on a feasible energy–entropy triple. -/
theorem EnergyEntropyBound.affine_le (h : EnergyEntropyBound β A B C) (t : ℝ) :
    (1 + t) • A - Real.exp t • B ≤ β • C :=
  (affine_le_operatorRelativeEntropy h.left h.right h.support t).trans h.le


/-- A bound on the energy change controls the relative size of the two
correlations. The additive error passes through with coefficient one. -/
theorem EnergyEntropyBound.le_exp_smul_add (h : EnergyEntropyBound β A B C)
    {t : ℝ} {E : Matrix n n ℂ} (hC : β • C ≤ t • A + E) :
    A ≤ Real.exp t • B + E := by
  have hc := (h.affine_le t).trans hC
  rw [sub_le_iff_le_add, add_smul, one_smul, add_comm A, add_assoc,
    add_le_add_iff_left, add_comm E] at hc
  exact hc

/-- A positive test of the first correlation is exponentially bounded by
the same test of the second correlation and the mean energy change. -/
theorem EnergyEntropyBound.trace_mul_le_exp_mul (h : EnergyEntropyBound β A B C)
    {P : Matrix n n ℂ} (hP : P.PosSemidef) {t : ℝ}
    (hC : β * (P * C).trace.re ≤ t * (P * A).trace.re) :
    (P * A).trace.re ≤ Real.exp t * (P * B).trace.re := by
  have ht := (hP.trace_mul_nonneg (Matrix.le_iff.mp (h.affine_le t))).1
  simp only [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
    Complex.real_smul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, zero_mul, sub_zero] at ht
  linarith

/-- The scalar energy–entropy inequality for an arbitrary positive test,
including tests of singular correlation matrices. -/
theorem EnergyEntropyBound.trace_mul_log_le (h : EnergyEntropyBound β A B C)
    {P : Matrix n n ℂ} (hP : P.PosSemidef) (ha : 0 < (P * A).trace.re) :
    0 < (P * B).trace.re ∧
      (P * A).trace.re * Real.log ((P * A).trace.re / (P * B).trace.re) ≤
        β * (P * C).trace.re := by
  let t := β * (P * C).trace.re / (P * A).trace.re
  have ht : t * (P * A).trace.re = β * (P * C).trace.re := div_mul_cancel₀ _ ha.ne'
  have he := h.trace_mul_le_exp_mul hP ht.ge
  have hb := pos_of_mul_pos_right (ha.trans_le he) (Real.exp_pos t).le
  refine ⟨hb, ?_⟩
  have hl := Real.log_le_iff_le_exp (div_pos ha hb) |>.mpr ((div_le_iff₀ hb).mpr he)
  rw [mul_comm, ← ht]
  exact mul_le_mul_of_nonneg_right hl ha.le


end Matrix
