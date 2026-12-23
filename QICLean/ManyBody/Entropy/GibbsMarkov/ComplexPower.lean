/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.Defs
public import QICLean.Analysis.FunctionalCalculus.MatrixPowers
public import QICLean.Analysis.FunctionalCalculus.TraceCFC
public import QICLean.Analysis.FunctionalCalculus.CfcKronecker
public import QICLean.Analysis.Norm.FrobeniusHilbert
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Complex matrix powers and tripartition trace factorization

This module defines the holomorphic complex matrix power `posDefPow M z = exp (z • CFC.log M)` for
finite complex matrices, establishes its algebraic, unitary, analytic, placement, and Gibbs-state
properties, and proves the tripartition trace factorization and Frobenius Cauchy-Schwarz helpers
needed for the Hirschman strip argument in Section 3 of Isaac H. Kim (`hexagon:2612.03328v1`).
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace ManyBody.GlobalMarkov

section ComplexPower

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Complex matrix power `M ^ z := exp (z • log M)` defined via the continuous functional calculus
logarithm and the normed-space exponential. For `M.PosDef`, this agrees with `M` at `z = 1` and
defines an entire one-parameter group. -/
noncomputable def posDefPow (M : Matrix α α ℂ) (z : ℂ) : Matrix α α ℂ :=
  NormedSpace.exp (z • CFC.log M)

@[simp]
theorem posDefPow_zero (M : Matrix α α ℂ) : posDefPow M 0 = 1 := by
  simp [posDefPow]

theorem posDefPow_one {M : Matrix α α ℂ} (hM : M.PosDef) : posDefPow M 1 = M := by
  rw [posDefPow, one_smul, CFC.exp_log M hM.isStrictlyPositive]

theorem posDefPow_add (M : Matrix α α ℂ) (z w : ℂ) :
    posDefPow M (z + w) = posDefPow M z * posDefPow M w := by
  let _ : NormedAlgebra ℚ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [posDefPow, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl (CFC.log M)).smul_left z).smul_right w)

theorem posDefPow_neg_one_mul {M : Matrix α α ℂ} (hM : M.PosDef) :
    posDefPow M (-1) * M = 1 := by
  nth_rw 2 [← posDefPow_one hM]
  rw [← posDefPow_add, neg_add_cancel, posDefPow_zero]

theorem mul_posDefPow_neg_one {M : Matrix α α ℂ} (hM : M.PosDef) :
    M * posDefPow M (-1) = 1 := by
  nth_rw 1 [← posDefPow_one hM]
  rw [← posDefPow_add, add_neg_cancel, posDefPow_zero]

theorem posDefPow_half_mul_half {M : Matrix α α ℂ} (hM : M.PosDef) :
    posDefPow M (1 / 2) * posDefPow M (1 / 2) = M := by
  rw [← posDefPow_add, add_halves, posDefPow_one hM]

theorem posDefPow_conjTranspose (M : Matrix α α ℂ) (z : ℂ) :
    (posDefPow M z)ᴴ = posDefPow M (star z) := by
  rw [posDefPow, posDefPow, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
    show (CFC.log M)ᴴ = CFC.log M from IsSelfAdjoint.log]

theorem posDefPow_real_isHermitian (M : Matrix α α ℂ) (r : ℝ) :
    (posDefPow M (r : ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, posDefPow_conjTranspose, Complex.star_def, Complex.conj_ofReal]

theorem posDefPow_im_mem_unitaryGroup (M : Matrix α α ℂ) (t : ℝ) :
    posDefPow M (t * Complex.I) ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, posDefPow_conjTranspose,
    star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, ← posDefPow_add]
  have h0 : (t : ℂ) * Complex.I + (t : ℂ) * -Complex.I = 0 := by ring
  rw [h0, posDefPow_zero]

theorem commute_log_posDefPow (M : Matrix α α ℂ) (z : ℂ) :
    Commute (CFC.log M) (posDefPow M z) := by
  let _ : NormedAlgebra ℚ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact ((Commute.refl (CFC.log M)).smul_right z).exp_right

theorem hasDerivAt_posDefPow_right (M : Matrix α α ℂ) (z : ℂ) :
    HasDerivAt (posDefPow M) (posDefPow M z * CFC.log M) z :=
  hasDerivAt_exp_smul_const (𝕂 := ℂ) (CFC.log M) z

theorem hasDerivAt_posDefPow (M : Matrix α α ℂ) (z : ℂ) :
    HasDerivAt (posDefPow M) (CFC.log M * posDefPow M z) z := by
  rw [(commute_log_posDefPow M z).eq]
  exact hasDerivAt_posDefPow_right M z

theorem differentiable_posDefPow (M : Matrix α α ℂ) : Differentiable ℂ (posDefPow M) :=
  fun z ↦ (hasDerivAt_posDefPow M z).differentiableAt

theorem norm_posDefPow_le_on_strip (M : Matrix α α ℂ) (a b : ℝ) :
    ∃ C : ℝ, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖posDefPow M z‖ ≤ C := by
  have hcont : Continuous (fun r : ℝ ↦ posDefPow M (r : ℂ)) :=
    (differentiable_posDefPow M).continuous.comp Complex.continuous_ofReal
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc a b) hcont.continuousOn
  refine ⟨max C 0, fun z ha hb ↦ ?_⟩
  have hsplit : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  rw [hsplit, posDefPow_add]
  have hu : ‖posDefPow M ((z.im : ℂ) * Complex.I)‖ ≤ 1 :=
    CStarRing.norm_le_one_of_mem_unitary (posDefPow_im_mem_unitaryGroup M z.im)
  have hre : ‖posDefPow M (z.re : ℂ)‖ ≤ max C 0 :=
    (hC z.re ⟨ha, hb⟩).trans (le_max_left C 0)
  exact (norm_mul_le _ _).trans ((mul_le_mul hre hu (norm_nonneg _) (le_max_right C 0)).trans_eq
    (mul_one _))

theorem exp_smul_one (c : ℂ) :
    NormedSpace.exp (c • (1 : Matrix α α ℂ)) = Complex.exp c • (1 : Matrix α α ℂ) := by
  have h : c • (1 : Matrix α α ℂ) = Matrix.diagonal (fun _ : α ↦ c) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
  rw [h, Matrix.exp_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal, ← Complex.exp_eq_exp_ℂ]

/-- Explicit logarithm of a quantum Gibbs state:
`log (gibbsState β H) = (-log Tr(e^{-β H})) • 1 + (-β) • H`. -/
theorem cfc_log_gibbsState [Nonempty α] (β : ℝ) {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    CFC.log (gibbsState β H) =
      (-(Real.log (NormedSpace.exp (-(β : ℝ) • H)).trace.re) : ℂ) • (1 : Matrix α α ℂ) +
        (-(β : ℝ)) • H := by
  let _ : NormedAlgebra ℚ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  set E := NormedSpace.exp (-(β : ℝ) • H)
  have hE_pd : E.PosDef := (hH.smul (IsSelfAdjoint.all (-β))).posDef_exp
  have hZ : 0 < E.trace.re := (Complex.pos_iff.mp hE_pd.trace_pos).1
  have h1 : gibbsState β H = ((E.trace.re⁻¹ : ℝ) • (1 : Matrix α α ℂ)) * E := by
    dsimp only [gibbsState]
    rw [Matrix.smul_mul, Matrix.one_mul]
  have hsc_pd : ((E.trace.re⁻¹ : ℝ) • (1 : Matrix α α ℂ)).PosDef :=
    Matrix.PosDef.one.smul (inv_pos.mpr hZ)
  have hcomm : Commute ((E.trace.re⁻¹ : ℝ) • (1 : Matrix α α ℂ)) E :=
    (Commute.one_left E).smul_left (E.trace.re⁻¹ : ℝ)
  have hlog_sc : CFC.log ((E.trace.re⁻¹ : ℝ) • (1 : Matrix α α ℂ)) =
      (-(Real.log E.trace.re) : ℂ) • (1 : Matrix α α ℂ) := by
    have hexp : NormedSpace.exp ((-(Real.log E.trace.re) : ℂ) • (1 : Matrix α α ℂ)) =
        (E.trace.re⁻¹ : ℝ) • (1 : Matrix α α ℂ) := by
      rw [exp_smul_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg,
        Real.exp_log hZ, Complex.coe_smul]
    rw [← hexp]
    have hsa : IsSelfAdjoint ((-(Real.log E.trace.re) : ℂ) • (1 : Matrix α α ℂ)) := by
      rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, ← Complex.ofReal_neg, Complex.star_def, Complex.conj_ofReal]
    exact CFC.log_exp _ hsa
  rw [h1, Matrix.PosDef.cfc_log_mul hsc_pd hE_pd hcomm, hlog_sc,
    CFC.log_exp _ (hH.smul (IsSelfAdjoint.all (-β))).isSelfAdjoint]

theorem posDefPow_gibbsState_im [Nonempty α] (β : ℝ) {H : Matrix α α ℂ} (hH : H.IsHermitian)
    (t : ℝ) :
    posDefPow (gibbsState β H) (t * Complex.I) =
      Complex.exp (-(t * Complex.I *
          (Real.log (NormedSpace.exp (-(β : ℝ) • H)).trace.re : ℂ))) •
        NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H) := by
  let _ : NormedAlgebra ℚ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  set Z := (NormedSpace.exp (-(β : ℝ) • H)).trace.re
  have hsmul_H : ((t : ℂ) * Complex.I) • (-(β : ℝ)) • H =
      (-(Complex.I * ((β * t : ℝ) : ℂ))) • H := by
    rw [← Complex.coe_smul, smul_smul]; congr 1; push_cast; ring
  have hsmul : ((t : ℂ) * Complex.I) • CFC.log (gibbsState β H) =
      (-((t : ℂ) * Complex.I * (Real.log Z : ℂ))) • (1 : Matrix α α ℂ) +
        (-(Complex.I * ((β * t : ℝ) : ℂ))) • H := by
    rw [cfc_log_gibbsState β hH, smul_add, smul_smul, hsmul_H]
    congr 1; congr 1; ring
  have hcomm : Commute
      ((-((t : ℂ) * Complex.I * (Real.log Z : ℂ))) • (1 : Matrix α α ℂ))
      ((-(Complex.I * ((β * t : ℝ) : ℂ))) • H) :=
    ((Commute.one_left H).smul_left _).smul_right _
  rw [posDefPow, hsmul, NormedSpace.exp_add_of_commute hcomm, exp_smul_one, Matrix.smul_mul,
    Matrix.one_mul]

end ComplexPower

section Placement

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

theorem place_cfc_log (R : Finset V) {M : Matrix (RegionConfig X R) (RegionConfig X R) ℂ}
    (hM : M.IsHermitian) :
    place R (CFC.log M) = CFC.log (place R M) := by
  have hcont : ContinuousOn Real.log (spectrum ℝ M) := M.finite_real_spectrum.continuousOn Real.log
  have hcontφ : Continuous (placeHom (X := X) R) :=
    LinearMap.continuous_of_finiteDimensional (placeHom (X := X) R).toLinearMap
  rw [CFC.log, CFC.log]
  exact (StarAlgHomClass.map_cfc (placeHom (X := X) R) Real.log M hcont hcontφ hM
    (isHermitian_place hM))

theorem place_posDefPow (R : Finset V) {M : Matrix (RegionConfig X R) (RegionConfig X R) ℂ}
    (hM : M.IsHermitian) (z : ℂ) :
    place R (posDefPow M z) = posDefPow (place R M) z := by
  rw [posDefPow, posDefPow, place_exp, place_smul, place_cfc_log R hM]

end Placement

/-! ### Frobenius, trace, and partial-trace helpers -/

section TraceHelpers

variable {α β : Type*} [Fintype α] [Fintype β]

theorem norm_trace_conjTranspose_mul_le (A B : Matrix α β ℂ) :
    ‖(Aᴴ * B).trace‖ ≤
      Real.sqrt (Matrix.frobeniusNormSq A) * Real.sqrt (Matrix.frobeniusNormSq B) := by
  rw [← Matrix.inner_frobeniusEquivEuclidean A B]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (Matrix.frobeniusEquivEuclidean α β A)
    (Matrix.frobeniusEquivEuclidean α β B)
  have hnorm (X : Matrix α β ℂ) :
      ‖Matrix.frobeniusEquivEuclidean α β X‖ = Real.sqrt (Matrix.frobeniusNormSq X) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    congr 1
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), Matrix.inner_frobeniusEquivEuclidean,
      Matrix.trace_mul_comm, RCLike.re_eq_complex_re,
      ← Matrix.frobeniusNormSq_eq_re_trace_mul_conjTranspose]
  simpa only [hnorm] using hcs

theorem frobeniusNormSq_conjTranspose (A : Matrix α β ℂ) :
    Matrix.frobeniusNormSq Aᴴ = Matrix.frobeniusNormSq A := by
  rw [Matrix.frobeniusNormSq_eq_re_trace_mul_conjTranspose,
    Matrix.frobeniusNormSq_eq_re_trace_mul_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

theorem norm_trace_mul_le_sqrt_frobenius (A B : Matrix α α ℂ) :
    ‖(A * B).trace‖ ≤
      Real.sqrt (Matrix.frobeniusNormSq A) * Real.sqrt (Matrix.frobeniusNormSq B) := by
  have h := norm_trace_conjTranspose_mul_le Aᴴ B
  rwa [Matrix.conjTranspose_conjTranspose, frobeniusNormSq_conjTranspose] at h

theorem frobeniusNormSq_submatrix_equiv (e : α ≃ β) (A : Matrix β β ℂ) :
    Matrix.frobeniusNormSq (A.submatrix e e) = Matrix.frobeniusNormSq A := by
  rw [Matrix.frobeniusNormSq_eq_re_trace_mul_conjTranspose,
    Matrix.frobeniusNormSq_eq_re_trace_mul_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv]

theorem trace_mul_of_isHermitian_eq_ofReal {A B : Matrix α α ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace.re : ℂ) = (A * B).trace := by
  apply Complex.conj_eq_iff_re.mp
  rw [← RCLike.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    hA.eq, hB.eq, Matrix.trace_mul_comm]

theorem trace_mul_cfc_log_eq_neg_vonNeumannEntropy [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsHermitian) :
    (ρ * CFC.log ρ).trace = -(vonNeumannEntropy ρ hρ : ℂ) := by
  rw [vonNeumannEntropy_eq_neg_trace_mul_log hρ, Complex.ofReal_neg, neg_neg]
  exact (trace_mul_of_isHermitian_eq_ofReal hρ IsSelfAdjoint.log).symm

theorem exp_neg_I_smul_mem_unitaryGroup [DecidableEq α] {H : Matrix α α ℂ}
    (hH : H.IsHermitian) (r : ℝ) :
    NormedSpace.exp (-(Complex.I * (r : ℂ)) • H) ∈ Matrix.unitaryGroup α ℂ := by
  have heq : -(Complex.I * (r : ℂ)) • H = (-r : ℝ) • (Complex.I • H) := by
    rw [← Complex.coe_smul, smul_smul]; congr 1; push_cast; ring
  rw [heq, Matrix.mem_unitaryGroup_iff]
  exact Matrix.hermitianUnitaryPath_mul_conjTranspose H hH (-r)

theorem norm_trace_le_card_mul_norm [DecidableEq α] (A : Matrix α α ℂ) :
    ‖A.trace‖ ≤ (Fintype.card α : ℝ) * ‖A‖ := by
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have h1 := A.l2_opNorm_mulVec (EuclideanSpace.single i (1 : ℂ))
  have hsing : ‖(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ α)‖ = 1 := by simp
  rw [hsing, mul_one] at h1
  have h2 : A i i = ((EuclideanSpace.equiv α ℂ).symm
      (A *ᵥ (EuclideanSpace.single i (1 : ℂ)).ofLp)) i := by
    simp only [PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [EuclideanSpace.single, hk]) (by simp)]
    simp [EuclideanSpace.single]
  rw [Matrix.diag_apply, h2]
  exact (PiLp.norm_apply_le _ i).trans h1

theorem partialTraceLeft_one_kronecker_mul [DecidableEq α]
    (M : Matrix β β ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    Matrix.partialTraceLeft (((1 : Matrix α α ℂ) ⊗ₖ M) * X) = M * Matrix.partialTraceLeft X := by
  ext i j
  simp only [Matrix.partialTraceLeft_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.mul_sum]
  have hinner (a : α) : ∑ x : α, ∑ y : β, (if a = x then M i y * X (x, y) (a, j) else 0) =
      ∑ y : β, M i y * X (a, y) (a, j) := by
    rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp)]; simp
  simp_rw [hinner]
  exact Finset.sum_comm

theorem partialTraceLeft_mul_one_kronecker [DecidableEq α]
    (X : Matrix (α × β) (α × β) ℂ) (M : Matrix β β ℂ) :
    Matrix.partialTraceLeft (X * ((1 : Matrix α α ℂ) ⊗ₖ M)) = Matrix.partialTraceLeft X * M := by
  ext i j
  simp only [Matrix.partialTraceLeft_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_mul]
  have hinner (a : α) : ∑ x : α, ∑ y : β, (if x = a then X (a, i) (x, y) * M y j else 0) =
      ∑ y : β, X (a, i) (a, y) * M y j := by
    rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [hx]) (by simp)]; simp
  simp_rw [hinner]
  exact Finset.sum_comm

theorem partialTraceRight_kronecker_one_mul [DecidableEq β]
    (M : Matrix α α ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    Matrix.partialTraceRight ((M ⊗ₖ (1 : Matrix β β ℂ)) * X) = M * Matrix.partialTraceRight X := by
  ext i j
  simp only [Matrix.partialTraceRight_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  exact Finset.sum_comm

theorem partialTraceRight_mul_kronecker_one [DecidableEq β]
    (X : Matrix (α × β) (α × β) ℂ) (M : Matrix α α ℂ) :
    Matrix.partialTraceRight (X * (M ⊗ₖ (1 : Matrix β β ℂ))) = Matrix.partialTraceRight X * M := by
  ext i j
  simp only [Matrix.partialTraceRight_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul]
  exact Finset.sum_comm

theorem trace_partialTraceRight_mul [DecidableEq β]
    (X : Matrix (α × β) (α × β) ℂ) (M : Matrix α α ℂ) :
    (Matrix.partialTraceRight X * M).trace = (X * (M ⊗ₖ (1 : Matrix β β ℂ))).trace := by
  rw [← partialTraceRight_mul_kronecker_one, Matrix.trace_partialTraceRight]

/-- Derivative at `0` of the four-factor strip trace
`w ↦ Tr(A^{w - 1} B^{1 - w} C^w D^{1 - w})`. -/
theorem hasDerivAt_trace_posDefPow_strip [DecidableEq α] (A B C D : Matrix α α ℂ) :
    HasDerivAt
      (fun w : ℂ ↦ (posDefPow A (w - 1) * posDefPow B (1 - w) *
        posDefPow C w * posDefPow D (1 - w)).trace)
      (((CFC.log A * posDefPow A (-1)) * posDefPow B 1 * posDefPow D 1).trace +
        (posDefPow A (-1) * (-(CFC.log B * posDefPow B 1)) * posDefPow D 1).trace +
        (posDefPow A (-1) * posDefPow B 1 * CFC.log C * posDefPow D 1).trace +
        (posDefPow A (-1) * posDefPow B 1 * (-(CFC.log D * posDefPow D 1))).trace) 0 := by
  let trCLM : Matrix α α ℂ →L[ℂ] ℂ := (Matrix.traceLinearMap α ℂ ℂ).toContinuousLinearMap
  have hA := (hasDerivAt_exp_smul_const (𝕂 := ℂ) (CFC.log A) 0).const_mul (posDefPow A (-1))
  have hB := (hasDerivAt_exp_smul_const (𝕂 := ℂ) (-CFC.log B) 0).const_mul (posDefPow B 1)
  have hC := hasDerivAt_exp_smul_const (𝕂 := ℂ) (CFC.log C) 0
  have hD := (hasDerivAt_exp_smul_const (𝕂 := ℂ) (-CFC.log D) 0).const_mul (posDefPow D 1)
  have h := trCLM.hasFDerivAt.comp_hasDerivAt 0 (((hA.mul hB).mul hC).mul hD)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · have h1 : posDefPow A (w - 1) = posDefPow A (-1) * NormedSpace.exp (w • CFC.log A) := by
      rw [show w - 1 = (-1 : ℂ) + w by ring, posDefPow_add]; rfl
    have h2 (M : Matrix α α ℂ) :
        posDefPow M (1 - w) = posDefPow M 1 * NormedSpace.exp (w • -CFC.log M) := by
      rw [show (1 : ℂ) - w = 1 + (-w) by ring, posDefPow_add]
      congr 1; simp only [posDefPow, neg_smul, smul_neg]
    simp only [trCLM, LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply,
      Function.comp_apply, Pi.mul_apply, h1, h2]; rfl
  · simp only [trCLM, LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply,
      Pi.mul_apply, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one,
      Matrix.add_mul, Matrix.trace_add, Matrix.mul_neg,
      (commute_log_posDefPow A (-1)).eq, (commute_log_posDefPow B 1).eq,
      (commute_log_posDefPow D 1).eq]

private noncomputable def submatrixStarAlgHom [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Matrix β β ℂ →⋆ₐ[ℂ] Matrix α α ℂ where
  toFun A := A.submatrix e e
  map_one' := by ext i j; simp [Matrix.one_apply]
  map_mul' A B := (Matrix.submatrix_mul_equiv A B e e e).symm
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    ext i j; simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  map_star' A := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix]

/-- Reindexing a matrix by a bijection preserves its L2 operator norm. -/
theorem norm_submatrix_equiv [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℂ) :
    ‖M.submatrix e e‖ = ‖M‖ :=
  NonUnitalStarAlgHom.norm_map (submatrixStarAlgHom e)
    (fun A B h ↦ by
      change A.submatrix e e = B.submatrix e e at h
      ext i j
      simpa using congrFun (congrFun h (e.symm i)) (e.symm j)) M

/-- Reindexing a Hermitian matrix commutes with `posDefPow`. -/
theorem posDefPow_submatrix_equiv [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    {M : Matrix β β ℂ} (hM : M.IsHermitian) (z : ℂ) :
    (posDefPow M z).submatrix e e = posDefPow (M.submatrix e e) z := by
  let _ : NormedAlgebra ℚ (Matrix β β ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let φ := submatrixStarAlgHom e
  have hcontφ : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  have hlog : (CFC.log M).submatrix e e = CFC.log (M.submatrix e e) := by
    rw [CFC.log, CFC.log]
    exact StarAlgHomClass.map_cfc φ Real.log M (M.finite_real_spectrum.continuousOn Real.log)
      hcontφ hM (hM.submatrix e)
  change φ (NormedSpace.exp (z • CFC.log M)) = NormedSpace.exp (z • CFC.log (M.submatrix e e))
  rw [NormedSpace.map_exp φ hcontφ, map_smul]
  change NormedSpace.exp (z • (CFC.log M).submatrix e e) = _
  rw [hlog]

private theorem le_of_le_sqrt_mul_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ≤ Real.sqrt a * Real.sqrt b) : a ≤ b := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · exact hb
  · have hsq : Real.sqrt a ≤ Real.sqrt b :=
      le_of_mul_le_mul_left (by simpa [Real.mul_self_sqrt ha] using h) (Real.sqrt_pos.mpr hpos)
    simpa [Real.sq_sqrt ha, Real.sq_sqrt hb] using pow_le_pow_left₀ (Real.sqrt_nonneg a) hsq 2

/-- Left Hilbert-Schmidt contraction bound from Kim, Section 3, Eq. (198)–(201):
`‖ω_B^{-1/2} Tr_α(ω^{1 - i t} L)‖_F² ≤ ‖L‖²`. -/
theorem frobeniusNormSq_partialTraceLeft_posDefPow_le [DecidableEq α] [DecidableEq β] [Nonempty α]
    {ω : Matrix (α × β) (α × β) ℂ} (hω : ω.PosDef) (hω1 : ω.trace = 1)
    (L : Matrix (α × β) (α × β) ℂ) (t : ℝ) :
    Matrix.frobeniusNormSq (posDefPow (Matrix.partialTraceLeft ω) (-1 / 2) *
      Matrix.partialTraceLeft (posDefPow ω (1 - (t : ℂ) * Complex.I) * L)) ≤ ‖L‖ ^ 2 := by
  set z : ℂ := (t : ℂ) * Complex.I
  set ω_B := Matrix.partialTraceLeft ω
  have hω_B : ω_B.PosDef := hω.partialTraceLeft
  set P := posDefPow ω_B (-1 / 2) * Matrix.partialTraceLeft (posDefPow ω (1 - z) * L)
  set S := posDefPow ω (1 / 2)
  set D := posDefPow ω (1 / 2 - z) * L
  set W := S * ((1 : Matrix α α ℂ) ⊗ₖ (posDefPow ω_B (-1 / 2) * P))
  have hS_herm : S.IsHermitian := by
    have h := posDefPow_real_isHermitian ω (1 / 2)
    rwa [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at h
  have hB_herm : (posDefPow ω_B (-1 / 2)).IsHermitian := by
    have h := posDefPow_real_isHermitian ω_B (-1 / 2)
    rwa [show ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) by norm_num] at h
  have hSD : S * D = posDefPow ω (1 - z) * L := by
    rw [← Matrix.mul_assoc, ← posDefPow_add, show (1 / 2 : ℂ) + (1 / 2 - z) = 1 - z by ring]
  have hB_cancel : posDefPow ω_B (-1 / 2) * ω_B * posDefPow ω_B (-1 / 2) = 1 := by
    nth_rw 2 [← posDefPow_one hω_B]
    rw [← posDefPow_add, ← posDefPow_add, show (-1 / 2 : ℂ) + 1 + -1 / 2 = 0 by ring,
      posDefPow_zero]
  have hW_frob : Matrix.frobeniusNormSq W = Matrix.frobeniusNormSq P := by
    rw [Matrix.frobeniusNormSq_eq_re_trace_mul_conjTranspose, Matrix.trace_mul_comm,
      Matrix.frobeniusNormSq_eq_re_trace_mul_conjTranspose, Matrix.trace_mul_comm P]
    congr 1
    calc (Wᴴ * W).trace
        = (((1 : Matrix α α ℂ) ⊗ₖ (Pᴴ * posDefPow ω_B (-1 / 2))) * (S * S) *
            ((1 : Matrix α α ℂ) ⊗ₖ (posDefPow ω_B (-1 / 2) * P))).trace := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
            Matrix.conjTranspose_one, hS_herm.eq, hB_herm.eq, Matrix.mul_assoc]
      _ = (Pᴴ * (posDefPow ω_B (-1 / 2) * ω_B * posDefPow ω_B (-1 / 2)) * P).trace := by
          rw [posDefPow_half_mul_half hω, ← Matrix.trace_partialTraceLeft,
            partialTraceLeft_mul_one_kronecker, partialTraceLeft_one_kronecker_mul]
          simp only [ω_B, Matrix.mul_assoc]
      _ = (Pᴴ * P).trace := by rw [hB_cancel, Matrix.mul_one]
  have hP_inner : Matrix.frobeniusNormSq P = (Wᴴ * D).trace.re := by
    rw [Matrix.frobeniusNormSq_eq_re_trace_mul_conjTranspose, Matrix.trace_mul_comm]
    congr 1
    have htr : (Pᴴ * P).trace =
        (Matrix.partialTraceLeft (S * D) * (Pᴴ * posDefPow ω_B (-1 / 2))).trace := by
      calc (Pᴴ * P).trace
          = (Pᴴ * (posDefPow ω_B (-1 / 2) * Matrix.partialTraceLeft (S * D))).trace := by
            rw [hSD]
        _ = (Matrix.partialTraceLeft (S * D) * (Pᴴ * posDefPow ω_B (-1 / 2))).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [htr, Matrix.trace_partialTraceLeft_mul, Matrix.trace_mul_comm]
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, hS_herm.eq, hB_herm.eq, Matrix.mul_assoc]
  have hP_le_D : Matrix.frobeniusNormSq P ≤ Matrix.frobeniusNormSq D :=
    le_of_le_sqrt_mul_sqrt (Matrix.frobeniusNormSq_nonneg P) (Matrix.frobeniusNormSq_nonneg D) <|
      calc Matrix.frobeniusNormSq P = (Wᴴ * D).trace.re := hP_inner
        _ ≤ ‖(Wᴴ * D).trace‖ := Complex.re_le_norm _
        _ ≤ Real.sqrt (Matrix.frobeniusNormSq W) * Real.sqrt (Matrix.frobeniusNormSq D) :=
            norm_trace_conjTranspose_mul_le W D
        _ = Real.sqrt (Matrix.frobeniusNormSq P) * Real.sqrt (Matrix.frobeniusNormSq D) := by
            rw [hW_frob]
  have hD_le : Matrix.frobeniusNormSq D ≤ ‖L‖ ^ 2 := by
    rw [Matrix.frobeniusNormSq_eq_re_trace_mul_conjTranspose, Matrix.trace_mul_comm,
      Matrix.conjTranspose_mul, posDefPow_conjTranspose]
    have hexp : (1 / 2 - star z) + (1 / 2 - z) = 1 := by
      simp only [z, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; ring
    have htr : (Lᴴ * posDefPow ω (star (1 / 2 - z)) * (posDefPow ω (1 / 2 - z) * L)).trace =
        (ω * (L * Lᴴ)).trace := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (posDefPow ω (star (1 / 2 - z))),
        ← posDefPow_add, star_sub, show star (1 / 2 : ℂ) = 1 / 2 by simp, hexp,
        posDefPow_one hω, Matrix.trace_mul_comm Lᴴ, Matrix.mul_assoc]
    rw [htr]
    have hbd := hω.posSemidef.norm_trace_mul_le (L * Lᴴ)
    rw [hω1, Complex.one_re, one_mul] at hbd
    calc (ω * (L * Lᴴ)).trace.re ≤ ‖(ω * (L * Lᴴ)).trace‖ := Complex.re_le_norm _
      _ ≤ ‖L * Lᴴ‖ := hbd
      _ ≤ ‖L‖ * ‖Lᴴ‖ := norm_mul_le _ _
      _ = ‖L‖ ^ 2 := by rw [← Matrix.star_eq_conjTranspose, norm_star, sq]
  exact hP_le_D.trans hD_le

/-- Right Hilbert-Schmidt contraction bound from Kim, Section 3, Eq. (201)–(204):
`‖Tr_β(R ω^{1 - i t}) ω_A^{-1/2}‖_F² ≤ ‖R‖²`. -/
theorem frobeniusNormSq_partialTraceRight_posDefPow_le [DecidableEq α] [DecidableEq β] [Nonempty β]
    {ω : Matrix (α × β) (α × β) ℂ} (hω : ω.PosDef) (hω1 : ω.trace = 1)
    (R : Matrix (α × β) (α × β) ℂ) (t : ℝ) :
    Matrix.frobeniusNormSq (Matrix.partialTraceRight (R * posDefPow ω (1 - (t : ℂ) * Complex.I)) *
      posDefPow (Matrix.partialTraceRight ω) (-1 / 2)) ≤ ‖R‖ ^ 2 := by
  set z : ℂ := (t : ℂ) * Complex.I
  set ω_A := Matrix.partialTraceRight ω
  have hω_A : ω_A.PosDef := hω.partialTraceRight
  set Q := Matrix.partialTraceRight (R * posDefPow ω (1 - z)) * posDefPow ω_A (-1 / 2)
  set S := posDefPow ω (1 / 2)
  set D := R * posDefPow ω (1 / 2 - z)
  set W := ((Q * posDefPow ω_A (-1 / 2)) ⊗ₖ (1 : Matrix β β ℂ)) * S
  have hS_herm : S.IsHermitian := by
    have h := posDefPow_real_isHermitian ω (1 / 2)
    rwa [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at h
  have hA_herm : (posDefPow ω_A (-1 / 2)).IsHermitian := by
    have h := posDefPow_real_isHermitian ω_A (-1 / 2)
    rwa [show ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) by norm_num] at h
  have hDS : D * S = R * posDefPow ω (1 - z) := by
    rw [Matrix.mul_assoc, ← posDefPow_add, show (1 / 2 - z) + (1 / 2 : ℂ) = 1 - z by ring]
  have hA_cancel : posDefPow ω_A (-1 / 2) * ω_A * posDefPow ω_A (-1 / 2) = 1 := by
    nth_rw 2 [← posDefPow_one hω_A]
    rw [← posDefPow_add, ← posDefPow_add, show (-1 / 2 : ℂ) + 1 + -1 / 2 = 0 by ring,
      posDefPow_zero]
  have hW_frob : Matrix.frobeniusNormSq W = Matrix.frobeniusNormSq Q := by
    rw [Matrix.frobeniusNormSq_eq_re_trace_mul_conjTranspose,
      Matrix.frobeniusNormSq_eq_re_trace_mul_conjTranspose]
    congr 1
    calc (W * Wᴴ).trace
        = (((Q * posDefPow ω_A (-1 / 2)) ⊗ₖ (1 : Matrix β β ℂ)) * (S * S) *
            ((posDefPow ω_A (-1 / 2) * Qᴴ) ⊗ₖ (1 : Matrix β β ℂ))).trace := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
            Matrix.conjTranspose_one, hS_herm.eq, hA_herm.eq, Matrix.mul_assoc]
      _ = (Q * (posDefPow ω_A (-1 / 2) * ω_A * posDefPow ω_A (-1 / 2)) * Qᴴ).trace := by
          rw [posDefPow_half_mul_half hω, ← Matrix.trace_partialTraceRight,
            partialTraceRight_mul_kronecker_one, partialTraceRight_kronecker_one_mul]
          simp only [ω_A, Matrix.mul_assoc]
      _ = (Q * Qᴴ).trace := by rw [hA_cancel, Matrix.mul_one]
  have hQ_inner : Matrix.frobeniusNormSq Q = (Wᴴ * D).trace.re := by
    rw [Matrix.frobeniusNormSq_eq_re_trace_mul_conjTranspose]
    congr 1
    have htr : (Q * Qᴴ).trace =
        (Matrix.partialTraceRight (D * S) * (posDefPow ω_A (-1 / 2) * Qᴴ)).trace := by
      rw [hDS]; simp only [Q, Matrix.mul_assoc]
    rw [htr, trace_partialTraceRight_mul, Matrix.mul_assoc D, Matrix.trace_mul_comm D]
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, hS_herm.eq, hA_herm.eq, Matrix.mul_assoc]
  have hQ_le_D : Matrix.frobeniusNormSq Q ≤ Matrix.frobeniusNormSq D :=
    le_of_le_sqrt_mul_sqrt (Matrix.frobeniusNormSq_nonneg Q) (Matrix.frobeniusNormSq_nonneg D) <|
      calc Matrix.frobeniusNormSq Q = (Wᴴ * D).trace.re := hQ_inner
        _ ≤ ‖(Wᴴ * D).trace‖ := Complex.re_le_norm _
        _ ≤ Real.sqrt (Matrix.frobeniusNormSq W) * Real.sqrt (Matrix.frobeniusNormSq D) :=
            norm_trace_conjTranspose_mul_le W D
        _ = Real.sqrt (Matrix.frobeniusNormSq Q) * Real.sqrt (Matrix.frobeniusNormSq D) := by
            rw [hW_frob]
  have hD_le : Matrix.frobeniusNormSq D ≤ ‖R‖ ^ 2 := by
    rw [Matrix.frobeniusNormSq_eq_re_trace_mul_conjTranspose, Matrix.conjTranspose_mul,
      posDefPow_conjTranspose]
    have hexp : (1 / 2 - z) + (1 / 2 - star z) = 1 := by
      simp only [z, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; ring
    have htr : (R * posDefPow ω (1 / 2 - z) * (posDefPow ω (star (1 / 2 - z)) * Rᴴ)).trace =
        (ω * (Rᴴ * R)).trace := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (posDefPow ω (1 / 2 - z)),
        ← posDefPow_add, star_sub, show star (1 / 2 : ℂ) = 1 / 2 by simp, hexp,
        posDefPow_one hω, Matrix.trace_mul_comm R, Matrix.mul_assoc]
    rw [htr]
    have hbd := hω.posSemidef.norm_trace_mul_le (Rᴴ * R)
    rw [hω1, Complex.one_re, one_mul] at hbd
    calc (ω * (Rᴴ * R)).trace.re ≤ ‖(ω * (Rᴴ * R)).trace‖ := Complex.re_le_norm _
      _ ≤ ‖Rᴴ * R‖ := hbd
      _ ≤ ‖Rᴴ‖ * ‖R‖ := norm_mul_le _ _
      _ = ‖R‖ ^ 2 := by rw [← Matrix.star_eq_conjTranspose, norm_star, sq]
  exact hQ_le_D.trans hD_le

end TraceHelpers

/-! ### Tripartition coordinate factorization -/

section Tripartition

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, DecidableEq (X v)]

private def tripartEquiv {A B C : Finset V} (hpart : IsTripartition A B C) :
    Config X ≃ RegionConfig X A × RegionConfig X B × RegionConfig X C where
  toFun σ := (fun v ↦ σ v.val, fun v ↦ σ v.val, fun v ↦ σ v.val)
  invFun p v :=
    if hA : v ∈ A then p.1 ⟨v, hA⟩
    else if hB : v ∈ B then p.2.1 ⟨v, hB⟩
    else p.2.2 ⟨v, by
      have hv : v ∈ A ∪ B ∪ C := hpart.union_eq_univ.symm ▸ Finset.mem_univ v
      simp only [Finset.mem_union] at hv
      tauto⟩
  left_inv σ := by funext v; dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    refine Prod.ext (funext fun v ↦ ?_) (Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_))
    · simp [v.property]
    · have hnotA : v.val ∉ A := fun h ↦ Finset.disjoint_left.mp hpart.disjoint_AB h v.property
      simp [hnotA, v.property]
    · have hnotA : v.val ∉ A := fun h ↦ Finset.disjoint_left.mp hpart.disjoint_AC h v.property
      have hnotB : v.val ∉ B := fun h ↦ Finset.disjoint_left.mp hpart.disjoint_BC h v.property
      simp [hnotA, hnotB]

/-- Embed a matrix on `B` into `A ∪ B` as `1_A ⊗ M`. -/
def liftRight {A B : Finset V} (hAB : Disjoint A B)
    (M : Matrix (RegionConfig X B) (RegionConfig X B) ℂ) :
    Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ :=
  ((1 : Matrix (RegionConfig X A) (RegionConfig X A) ℂ) ⊗ₖ M).submatrix
    (regionUnionEquiv (β := X) hAB) (regionUnionEquiv (β := X) hAB)

/-- Embed a matrix on `B` into `B ∪ C` as `M ⊗ 1_C`. -/
def liftLeft {B C : Finset V} (hBC : Disjoint B C)
    (M : Matrix (RegionConfig X B) (RegionConfig X B) ℂ) :
    Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ :=
  (M ⊗ₖ (1 : Matrix (RegionConfig X C) (RegionConfig X C) ℂ)).submatrix
    (regionUnionEquiv (β := X) hBC) (regionUnionEquiv (β := X) hBC)

theorem place_B_eq_place_AB {A B : Finset V} (hAB : Disjoint A B)
    (M : Matrix (RegionConfig X B) (RegionConfig X B) ℂ) :
    place B M = place (A ∪ B) (liftRight hAB M) := by
  ext σ τ
  rw [place_apply, place_apply]
  simp only [liftRight, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    regionUnionEquiv, Equiv.coe_fn_mk]
  by_cases hB : ∀ v ∉ B, σ v = τ v
  · rw [ite_eq_left hB]
    have hAB' : ∀ v ∉ A ∪ B, σ v = τ v :=
      fun v hv ↦ hB v fun hvB ↦ hv (Finset.mem_union_right A hvB)
    have hA' : (fun v : A ↦ σ v.val) = fun v : A ↦ τ v.val :=
      funext fun v ↦ hB v.val fun hvB ↦ Finset.disjoint_left.mp hAB v.property hvB
    rw [ite_eq_left hAB', ite_eq_left hA', one_mul]
  · rw [ite_eq_right hB]
    by_cases hAB' : ∀ v ∉ A ∪ B, σ v = τ v
    · rw [ite_eq_left hAB']
      have hAne : (fun v : A ↦ σ v.val) ≠ fun v : A ↦ τ v.val := by
        intro hA'; apply hB; intro v hvB
        by_cases hvA : v ∈ A
        · exact congrFun hA' ⟨v, hvA⟩
        · exact hAB' v (by simp [hvA, hvB])
      rw [ite_eq_right hAne, zero_mul]
    · rw [ite_eq_right hAB']

theorem place_B_eq_place_BC {B C : Finset V} (hBC : Disjoint B C)
    (M : Matrix (RegionConfig X B) (RegionConfig X B) ℂ) :
    place B M = place (B ∪ C) (liftLeft hBC M) := by
  ext σ τ
  rw [place_apply, place_apply]
  simp only [liftLeft, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    regionUnionEquiv, Equiv.coe_fn_mk]
  by_cases hB : ∀ v ∉ B, σ v = τ v
  · rw [ite_eq_left hB]
    have hBC' : ∀ v ∉ B ∪ C, σ v = τ v := fun v hv ↦ hB v fun hvB ↦ hv (Finset.mem_union_left C hvB)
    have hC' : (fun v : C ↦ σ v.val) = fun v : C ↦ τ v.val :=
      funext fun v ↦ hB v.val fun hvB ↦ Finset.disjoint_right.mp hBC v.property hvB
    rw [ite_eq_left hBC', ite_eq_left hC', mul_one]
  · rw [ite_eq_right hB]
    by_cases hBC' : ∀ v ∉ B ∪ C, σ v = τ v
    · rw [ite_eq_left hBC']
      have hCne : (fun v : C ↦ σ v.val) ≠ fun v : C ↦ τ v.val := by
        intro hC'; apply hB; intro v hvB
        by_cases hvC : v ∈ C
        · exact congrFun hC' ⟨v, hvC⟩
        · exact hBC' v (by simp [hvB, hvC])
      rw [ite_eq_right hCne, mul_zero]
    · rw [ite_eq_right hBC']

omit [Fintype V] in
theorem submatrix_liftRight {A B : Finset V} (hAB : Disjoint A B)
    (M : Matrix (RegionConfig X B) (RegionConfig X B) ℂ) :
    (liftRight hAB M).submatrix (regionUnionEquiv (β := X) hAB).symm
        (regionUnionEquiv (β := X) hAB).symm =
      (1 : Matrix (RegionConfig X A) (RegionConfig X A) ℂ) ⊗ₖ M := by
  ext p q; simp [liftRight]

omit [Fintype V] in
theorem submatrix_liftLeft {B C : Finset V} (hBC : Disjoint B C)
    (M : Matrix (RegionConfig X B) (RegionConfig X B) ℂ) :
    (liftLeft hBC M).submatrix (regionUnionEquiv (β := X) hBC).symm
        (regionUnionEquiv (β := X) hBC).symm =
      M ⊗ₖ (1 : Matrix (RegionConfig X C) (RegionConfig X C) ℂ) := by
  ext p q; simp [liftLeft]

private theorem place_AB_tripartEquiv_symm {A B C : Finset V} (hpart : IsTripartition A B C)
    (M : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (a a' : RegionConfig X A) (b b' : RegionConfig X B) (c c' : RegionConfig X C) :
    place (A ∪ B) M ((tripartEquiv hpart).symm (a, b, c))
        ((tripartEquiv hpart).symm (a', b', c')) =
      if c = c' then
        M ((regionUnionEquiv (β := X) hpart.disjoint_AB).symm (a, b))
          ((regionUnionEquiv (β := X) hpart.disjoint_AB).symm (a', b'))
      else 0 := by
  rw [place_apply]
  have hiff : (∀ v ∉ A ∪ B, (tripartEquiv hpart).symm (a, b, c) v =
      (tripartEquiv hpart).symm (a', b', c') v) ↔ c = c' := by
    constructor
    · intro h; funext v
      have hnotA : v.val ∉ A := fun hv ↦ Finset.disjoint_left.mp hpart.disjoint_AC hv v.property
      have hnotB : v.val ∉ B := fun hv ↦ Finset.disjoint_left.mp hpart.disjoint_BC hv v.property
      have h1 := h v.val (by simp [hnotA, hnotB])
      simpa [tripartEquiv, hnotA, hnotB] using h1
    · rintro rfl v hv
      simp only [Finset.mem_union, not_or] at hv
      simp [tripartEquiv, hv.1, hv.2]
  refine if_congr hiff ?_ rfl
  congr 1 <;> funext v <;>
    (by_cases hvA : v.val ∈ A
     · simp [tripartEquiv, regionUnionEquiv, hvA]
     · have hvB : v.val ∈ B := (Finset.mem_union.mp v.property).resolve_left hvA
       simp [tripartEquiv, regionUnionEquiv, hvA, hvB])

private theorem place_BC_tripartEquiv_symm {A B C : Finset V} (hpart : IsTripartition A B C)
    (M : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
    (a a' : RegionConfig X A) (b b' : RegionConfig X B) (c c' : RegionConfig X C) :
    place (B ∪ C) M ((tripartEquiv hpart).symm (a, b, c))
        ((tripartEquiv hpart).symm (a', b', c')) =
      if a = a' then
        M ((regionUnionEquiv (β := X) hpart.disjoint_BC).symm (b, c))
          ((regionUnionEquiv (β := X) hpart.disjoint_BC).symm (b', c'))
      else 0 := by
  rw [place_apply]
  have hiff : (∀ v ∉ B ∪ C, (tripartEquiv hpart).symm (a, b, c) v =
      (tripartEquiv hpart).symm (a', b', c') v) ↔ a = a' := by
    constructor
    · intro h; funext v
      have hnotB : v.val ∉ B := fun hv ↦ Finset.disjoint_left.mp hpart.disjoint_AB v.property hv
      have hnotC : v.val ∉ C := fun hv ↦ Finset.disjoint_left.mp hpart.disjoint_AC v.property hv
      have h1 := h v.val (by simp [hnotB, hnotC])
      simpa [tripartEquiv, v.property] using h1
    · rintro rfl v hv
      simp only [Finset.mem_union, not_or] at hv
      have hvA : v ∈ A := by
        have hu : v ∈ A ∪ B ∪ C := hpart.union_eq_univ.symm ▸ Finset.mem_univ v
        simp only [Finset.mem_union] at hu; tauto
      simp [tripartEquiv, hvA]
  refine if_congr hiff ?_ rfl
  congr 1 <;> funext v <;>
    (have hnotA : v.val ∉ A := by
      rcases Finset.mem_union.mp v.property with hvB | hvC
      · exact fun hvA ↦ Finset.disjoint_left.mp hpart.disjoint_AB hvA hvB
      · exact fun hvA ↦ Finset.disjoint_left.mp hpart.disjoint_AC hvA hvC
     by_cases hvB : v.val ∈ B <;> simp [tripartEquiv, regionUnionEquiv, hnotA, hvB])

/-- Core tripartition trace factorization:
`Tr(place (A ∪ B) X_AB * place (B ∪ C) Y_BC) = Tr_B(Tr_A(X_AB) * Tr_C(Y_BC))`. -/
theorem trace_place_AB_mul_place_BC [∀ v, Fintype (X v)] {A B C : Finset V}
    (hpart : IsTripartition A B C)
    (X_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (Y_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ) :
    (place (A ∪ B) X_AB * place (B ∪ C) Y_BC).trace =
      (Matrix.partialTraceLeft (X_AB.submatrix (regionUnionEquiv (β := X) hpart.disjoint_AB).symm
          (regionUnionEquiv (β := X) hpart.disjoint_AB).symm) *
        Matrix.partialTraceRight (Y_BC.submatrix (regionUnionEquiv (β := X) hpart.disjoint_BC).symm
          (regionUnionEquiv (β := X) hpart.disjoint_BC).symm)).trace := by
  set X' := X_AB.submatrix (regionUnionEquiv (β := X) hpart.disjoint_AB).symm
    (regionUnionEquiv (β := X) hpart.disjoint_AB).symm
  set Y' := Y_BC.submatrix (regionUnionEquiv (β := X) hpart.disjoint_BC).symm
    (regionUnionEquiv (β := X) hpart.disjoint_BC).symm
  rw [← Matrix.trace_submatrix_equiv (tripartEquiv hpart).symm,
    ← Matrix.submatrix_mul_equiv _ _ _ (tripartEquiv hpart).symm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Fintype.sum_prod_type]
  have hinner (a : RegionConfig X A) (b : RegionConfig X B) (c : RegionConfig X C) :
      ∑ a' : RegionConfig X A, ∑ b' : RegionConfig X B, ∑ c' : RegionConfig X C,
        place (A ∪ B) X_AB ((tripartEquiv hpart).symm (a, b, c))
          ((tripartEquiv hpart).symm (a', b', c')) *
        place (B ∪ C) Y_BC ((tripartEquiv hpart).symm (a', b', c'))
          ((tripartEquiv hpart).symm (a, b, c)) =
      ∑ b' : RegionConfig X B, X' (a, b) (a, b') * Y' (b', c) (b, c) := by
    rw [Finset.sum_eq_single a (fun a' _ ha' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by rw [place_BC_tripartEquiv_symm, ite_eq_right ha', mul_zero])
      (by simp)]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Finset.sum_eq_single c (fun c' _ hc' ↦ by
      rw [place_AB_tripartEquiv_symm, ite_eq_right (Ne.symm hc'), zero_mul]) (by simp)]
    rw [place_AB_tripartEquiv_symm, place_BC_tripartEquiv_symm, ite_eq_left rfl, ite_eq_left rfl]
    rfl
  simp_rw [hinner]
  simp only [Matrix.partialTraceLeft_apply, Matrix.partialTraceRight_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  calc ∑ a : RegionConfig X A, ∑ c : RegionConfig X C, ∑ b' : RegionConfig X B,
        X' (a, b) (a, b') * Y' (b', c) (b, c)
      = ∑ a : RegionConfig X A, ∑ b' : RegionConfig X B, ∑ c : RegionConfig X C,
        X' (a, b) (a, b') * Y' (b', c) (b, c) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ b' : RegionConfig X B, ∑ a : RegionConfig X A, ∑ c : RegionConfig X C,
        X' (a, b) (a, b') * Y' (b', c) (b, c) := Finset.sum_comm
    _ = ∑ b' : RegionConfig X B, ∑ c : RegionConfig X C, ∑ a : RegionConfig X A,
        X' (a, b) (a, b') * Y' (b', c) (b, c) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

end Tripartition

end ManyBody.GlobalMarkov
