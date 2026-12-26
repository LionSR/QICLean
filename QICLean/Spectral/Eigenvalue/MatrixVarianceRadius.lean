/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Order.DensityMatrix
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import QICLean.Analysis.Optimization.SemidefiniteProgram
import QICLean.Analysis.TraceNorm.JordanSupport
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Right matrix variance and best scalar approximation

For a complex square matrix, the maximal right variance over density matrices equals
the squared distance in operator norm to the scalar matrices. A maximizing density
matrix gives the unique optimal scalar as its expectation. The squared error at
any other scalar exceeds the optimum by at least the squared displacement.

This is the mixed-state right-sided part of the variance-radius identity in
[Audenaert, Theorem 9 (arXiv:0907.3913)](https://arxiv.org/abs/0907.3913).
The proof uses the variation toward a second density matrix and does not
require normality or a pre-existing minimax theorem. It does not assert pure-state
attainment of the variance optimum.
-/

@[expose] public section

namespace Matrix

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- The expected squared output norm of a matrix in a density state. -/
noncomputable def rightEnergy (A ρ : Mat) : ℝ :=
  (Aᴴ * A * ρ).trace.re

/-- Right variance: the expected squared output norm minus the squared modulus of
the expectation. -/
noncomputable def rightVariance (A ρ : Mat) : ℝ :=
  rightEnergy A ρ - ‖(A * ρ).trace‖ ^ 2

private lemma trace_adjoint_mul_density {ρ : Mat} (hρ : ρ ∈ densityMatrices d) (A : Mat) :
    (Aᴴ * ρ).trace = star (A * ρ).trace := by
  rw [← trace_conjTranspose, conjTranspose_mul, hρ.1.isHermitian.eq, trace_mul_comm]

private lemma trace_sub_scalar_mul_density (A : Mat) {ρ : Mat}
    (hρ : ρ ∈ densityMatrices d) (c : ℂ) :
    ((A - c • 1) * ρ).trace = (A * ρ).trace - c := by
  rw [sub_mul, Matrix.smul_mul, one_mul, trace_sub, trace_smul, hρ.2, smul_eq_mul, mul_one]

/-- Recentered right energy is variance plus the squared displacement from the
state expectation. -/
theorem rightEnergy_sub_scalar_eq_rightVariance_add (A : Mat) {ρ : Mat}
    (hρ : ρ ∈ densityMatrices d) (c : ℂ) :
    rightEnergy (A - c • 1) ρ = rightVariance A ρ + ‖(A * ρ).trace - c‖ ^ 2 := by
  unfold rightVariance rightEnergy
  simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, sub_mul, mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul, trace_sub, trace_smul,
    trace_adjoint_mul_density hρ A, hρ.2, smul_eq_mul]
  simp only [Complex.star_def, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Right variance does not change under addition or subtraction of a scalar matrix. -/
theorem rightVariance_sub_scalar (A : Mat) {ρ : Mat} (hρ : ρ ∈ densityMatrices d) (c : ℂ) :
    rightVariance (A - c • 1) ρ = rightVariance A ρ := by
  rw [rightVariance, rightEnergy_sub_scalar_eq_rightVariance_add A hρ,
    trace_sub_scalar_mul_density A hρ, add_sub_cancel_right]

/-- The operator norm of a positive semidefinite matrix on a nonempty finite space
equals its largest eigenvalue. -/
theorem PosSemidef.l2_opNorm_eq_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.PosSemidef) : ‖H‖ = maxEigenvalue hH.isHermitian := by
  obtain ⟨i, hi⟩ := maxEigenvalue_achieved hH.isHermitian
  have hn : 0 ≤ maxEigenvalue hH.isHermitian := hi ▸ hH.eigenvalues_nonneg i
  conv_lhs => rw [hH.isHermitian.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hn).mpr fun j => ?_) ?_
  · simpa only [Function.comp_apply, RCLike.norm_ofReal,
      abs_of_nonneg (hH.eigenvalues_nonneg j)] using le_maxEigenvalue hH.isHermitian j
  · have hb := norm_le_pi_norm ((RCLike.ofReal (K := ℂ)) ∘ hH.isHermitian.eigenvalues) i
    rw [Function.comp_apply, RCLike.norm_ofReal, abs_of_nonneg (hH.eigenvalues_nonneg i), hi] at hb
    exact hb

/-- Every density state's right energy is bounded by the squared operator norm. -/
theorem rightEnergy_le_sq_l2_opNorm [Nonempty (Fin d)] (A : Mat) {ρ : Mat}
    (hρ : ρ ∈ densityMatrices d) : rightEnergy A ρ ≤ ‖A‖ ^ 2 := by
  have hA := posSemidef_conjTranspose_mul_self A
  have hgap := (maxEigenvalue_smul_one_sub_posSemidef hA.isHermitian).re_trace_mul_nonneg hρ.1
  rw [← hA.l2_opNorm_eq_maxEigenvalue, ← star_eq_conjTranspose, CStarRing.norm_star_mul_self,
    ← pow_two] at hgap
  simpa only [sub_mul, Matrix.smul_mul, one_mul, trace_sub, trace_smul, smul_eq_mul,
    hρ.2, mul_one, Complex.sub_re, Complex.ofReal_re, star_eq_conjTranspose, sub_nonneg,
    rightEnergy] using hgap

/-- The squared operator norm is attained as right energy by a rank-one density
state. This is attainment for energy, not variance. -/
theorem exists_pureState_rightEnergy_eq_sq_l2_opNorm [Nonempty (Fin d)] (A : Mat) :
    ∃ v : Fin d → ℂ, IsUnitVector v ∧ pureStateProj v ∈ densityMatrices d ∧
      rightEnergy A (pureStateProj v) = ‖A‖ ^ 2 := by
  have hA := posSemidef_conjTranspose_mul_self A
  obtain ⟨i, hi⟩ := maxEigenvalue_achieved hA.isHermitian
  let v : Fin d → ℂ := ⇑(hA.isHermitian.eigenvectorBasis i)
  have hv : IsUnitVector v := eigenvectorUnitary_isUnitVector hA.isHermitian i
  have he : (Aᴴ * A) *ᵥ v = (hA.isHermitian.eigenvalues i : ℂ) • v := by
    simpa [v, Complex.coe_smul] using hA.isHermitian.mulVec_eigenvectorBasis i
  change (fun j => star (v j)) ⬝ᵥ v = 1 at hv
  refine ⟨v, hv,
    pureStateProj_mem_densityMatrices hv,
    ?_⟩
  rw [rightEnergy, pureStateProj, mul_vecMulVec, trace_vecMulVec, he, dotProduct_comm,
    dotProduct_smul, hv, smul_eq_mul, mul_one, Complex.ofReal_re, hi,
    ← hA.l2_opNorm_eq_maxEigenvalue, ← star_eq_conjTranspose, CStarRing.norm_star_mul_self, pow_two]

private lemma density_mix {ρ σ : Mat} (hρ : ρ ∈ densityMatrices d) (hσ : σ ∈ densityMatrices d)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : (1 - t) • ρ + t • σ ∈ densityMatrices d :=
  densityMatrices_isConvex hρ hσ (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)

private lemma trace_mul_density_mix (A ρ σ : Mat) (t : ℝ) :
    (A * ((1 - t) • ρ + t • σ)).trace =
      (1 - t : ℝ) • (A * ρ).trace + t • (A * σ).trace := by
  rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul]

private lemma rightEnergy_density_mix (A ρ σ : Mat) (t : ℝ) :
    rightEnergy A ((1 - t) • ρ + t • σ) =
      (1 - t) * rightEnergy A ρ + t * rightEnergy A σ := by
  simp only [rightEnergy, trace_mul_density_mix, Complex.add_re, Complex.smul_re, smul_eq_mul]

private lemma rightVariance_density_mix_centered (A : Mat) {ρ σ : Mat}
    (hρ : ρ ∈ densityMatrices d) (hσ : σ ∈ densityMatrices d) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let c := (A * ρ).trace
    rightVariance A ((1 - t) • ρ + t • σ) =
      rightVariance A ρ + t * (rightEnergy (A - c • 1) σ - rightVariance A ρ) -
        t ^ 2 * ‖((A - c • 1) * σ).trace‖ ^ 2 := by
  let c := (A * ρ).trace
  let B : Mat := A - c • 1
  let τ : Mat := (1 - t) • ρ + t • σ
  have hτ : τ ∈ densityMatrices d := density_mix hρ hσ ht ht'
  have hρ' : rightEnergy B ρ = rightVariance A ρ := by
    simp [B, c, rightEnergy_sub_scalar_eq_rightVariance_add A hρ]
  have hzero : (B * ρ).trace = 0 := by simp [B, c, trace_sub_scalar_mul_density A hρ]
  have htrace : (B * τ).trace = t • (B * σ).trace := by
    change (B * ((1 - t) • ρ + t • σ)).trace = t • (B * σ).trace
    rw [trace_mul_density_mix, hzero, smul_zero, zero_add]
  have hs := rightEnergy_sub_scalar_eq_rightVariance_add A hτ c
  rw [← trace_sub_scalar_mul_density A hτ c] at hs
  change rightEnergy B τ = rightVariance A τ + ‖(B * τ).trace‖ ^ 2 at hs
  rw [show rightEnergy B τ = (1 - t) * rightEnergy B ρ + t * rightEnergy B σ from
      rightEnergy_density_mix B ρ σ t, hρ', htrace, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht, mul_pow] at hs
  change rightVariance A τ = rightVariance A ρ + t * (rightEnergy B σ - rightVariance A ρ) -
    t ^ 2 * ‖(B * σ).trace‖ ^ 2
  linarith

/-- If a density matrix maximizes right variance, its expectation centers the
matrix so that no density can have greater right energy than the attained variance. -/
theorem rightEnergy_centered_le_rightVariance_of_maximizer (A : Mat) {ρ : Mat}
    (hρ : ρ ∈ densityMatrices d)
    (hmax : ∀ σ ∈ densityMatrices d, rightVariance A σ ≤ rightVariance A ρ)
    {σ : Mat} (hσ : σ ∈ densityMatrices d) :
    rightEnergy (A - (A * ρ).trace • 1) σ ≤ rightVariance A ρ := by
  by_contra! h
  let B : Mat := A - (A * ρ).trace • 1
  let a := rightEnergy B σ - rightVariance A ρ
  let b := ‖(B * σ).trace‖ ^ 2
  have ha : 0 < a := sub_pos.mpr h
  have hb : 0 ≤ b := sq_nonneg _
  let t := a / (2 * (a + b))
  have hden : 0 < 2 * (a + b) := by positivity
  have ht : 0 < t := div_pos ha hden
  have ht' : t ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hrelation : t * (2 * (a + b)) = a := div_mul_cancel₀ _ hden.ne'
  have htb : t * b < a := by
    linarith only [hrelation, mul_pos ht ha, mul_nonneg ht.le hb]
  have hlt : 0 < t * (a - t * b) := mul_pos ht (sub_pos.mpr htb)
  have hq := hmax ((1 - t) • ρ + t • σ) (density_mix hρ hσ ht.le ht')
  rw [rightVariance_density_mix_centered A hρ hσ ht.le ht'] at hq
  change rightVariance A ρ + t * a - t ^ 2 * b ≤ rightVariance A ρ at hq
  nlinarith only [hlt, hq]

/-- Existence of a density matrix maximizing the right variance. -/
theorem exists_rightVariance_maximizer (hd : 0 < d) (A : Mat) :
    ∃ ρ ∈ densityMatrices d, ∀ σ ∈ densityMatrices d, rightVariance A σ ≤ rightVariance A ρ := by
  have hc : Continuous (rightVariance A) := by
    unfold rightVariance rightEnergy
    fun_prop
  obtain ⟨ρ, hρ, hmax⟩ :=
    densityMatrices_isCompact.exists_isMaxOn (densityMatrices_nonempty hd) hc.continuousOn
  exact ⟨ρ, hρ, fun σ hσ => hmax hσ⟩

/-- The empty matrix has trace zero, so a density matrix has positive dimension. -/
private theorem nonempty_fin_of_mem_densityMatrices {ρ : Mat} (hρ : ρ ∈ densityMatrices d) :
    Nonempty (Fin d) := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact zero_ne_one ((Matrix.trace_eq_zero_of_isEmpty ρ).symm.trans hρ.2)

/-- The expectation at a maximizing density matrix gives the best scalar. Its
squared approximation error is the maximal variance, and the squared error at
any competing scalar increases by at least the squared displacement. -/
theorem rightVariance_scalar_certificate (A : Mat) {ρ : Mat}
    (hρ : ρ ∈ densityMatrices d)
    (hmax : ∀ σ ∈ densityMatrices d, rightVariance A σ ≤ rightVariance A ρ) :
    ‖A - (A * ρ).trace • 1‖ ^ 2 = rightVariance A ρ ∧
      ∀ z : ℂ, rightVariance A ρ + ‖(A * ρ).trace - z‖ ^ 2 ≤ ‖A - z • 1‖ ^ 2 := by
  have := nonempty_fin_of_mem_densityMatrices hρ
  let B : Mat := A - (A * ρ).trace • 1
  have hρ' : rightEnergy B ρ = rightVariance A ρ := by
    simp [B, rightEnergy_sub_scalar_eq_rightVariance_add A hρ]
  obtain ⟨v, _, hPv, hv⟩ := exists_pureState_rightEnergy_eq_sq_l2_opNorm B
  exact ⟨le_antisymm (hv ▸ rightEnergy_centered_le_rightVariance_of_maximizer A hρ hmax hPv)
      (hρ' ▸ rightEnergy_le_sq_l2_opNorm B hρ),
    fun z => (rightEnergy_sub_scalar_eq_rightVariance_add A hρ z).symm.le.trans
      (rightEnergy_le_sq_l2_opNorm (A - z • 1) hρ)⟩

/-- A density state maximizes right variance exactly when it attains the squared
operator norm after shifting by its own expectation. -/
theorem rightVariance_maximizer_iff (A : Mat) {ρ : Mat}
    (hρ : ρ ∈ densityMatrices d) :
    (∀ σ ∈ densityMatrices d, rightVariance A σ ≤ rightVariance A ρ) ↔
      ‖A - (A * ρ).trace • 1‖ ^ 2 = rightVariance A ρ := by
  refine ⟨fun hmax => (rightVariance_scalar_certificate A hρ hmax).1, ?_⟩
  intro hc σ hσ
  have := nonempty_fin_of_mem_densityMatrices hρ
  have hb := rightEnergy_le_sq_l2_opNorm (A - (A * ρ).trace • 1) hσ
  rw [rightEnergy_sub_scalar_eq_rightVariance_add A hσ, hc] at hb
  linarith [sq_nonneg ‖(A * σ).trace - (A * ρ).trace‖]

/-- A maximizing density has its range in the norming eigenspace of the centered
Gram matrix. Conversely, this range condition for its own center implies maximality. -/
theorem rightVariance_maximizer_iff_centered_gram_mul (A : Mat) {ρ : Mat}
    (hρ : ρ ∈ densityMatrices d) :
    (∀ σ ∈ densityMatrices d, rightVariance A σ ≤ rightVariance A ρ) ↔
      let B := A - (A * ρ).trace • 1
      (Bᴴ * B) * ρ = ((‖B‖ ^ 2 : ℝ) : ℂ) • ρ := by
  have := nonempty_fin_of_mem_densityMatrices hρ
  let B : Mat := A - (A * ρ).trace • 1
  let G : Mat := ((‖B‖ ^ 2 : ℝ) : ℂ) • 1 - Bᴴ * B
  have hB := posSemidef_conjTranspose_mul_self B
  have hn : maxEigenvalue hB.isHermitian = ‖B‖ ^ 2 := by
    rw [← hB.l2_opNorm_eq_maxEigenvalue, ← star_eq_conjTranspose,
      CStarRing.norm_star_mul_self, pow_two]
  have hG : G.PosSemidef := by
    rw [show G = ((‖B‖ ^ 2 : ℝ) : ℂ) • 1 - Bᴴ * B from rfl, ← hn]
    exact maxEigenvalue_smul_one_sub_posSemidef hB.isHermitian
  have htrace : (G * ρ).trace.re = ‖B‖ ^ 2 - rightVariance A ρ := by
    have hc : rightEnergy B ρ = rightVariance A ρ := by
      simp [B, rightEnergy_sub_scalar_eq_rightVariance_add A hρ]
    simp only [G, sub_mul, Matrix.smul_mul, one_mul, trace_sub, trace_smul, smul_eq_mul,
      hρ.2, mul_one, Complex.sub_re, Complex.ofReal_re]
    change ‖B‖ ^ 2 - rightEnergy B ρ = ‖B‖ ^ 2 - rightVariance A ρ
    rw [hc]
  have hmul : G * ρ = ((‖B‖ ^ 2 : ℝ) : ℂ) • ρ - (Bᴴ * B) * ρ := by
    rw [show G = ((‖B‖ ^ 2 : ℝ) : ℂ) • 1 - Bᴴ * B from rfl, sub_mul,
      Matrix.smul_mul, one_mul]
  rw [rightVariance_maximizer_iff A hρ]
  constructor
  · intro heq
    have hre : (G * ρ).trace.re = 0 := by
      rw [htrace, show ‖B‖ ^ 2 = rightVariance A ρ from heq, sub_self]
    have him := (Complex.nonneg_iff.mp (hG.trace_mul_nonneg hρ.1)).2
    have hz := hG.mul_eq_zero_of_trace_mul_eq_zero hρ.1 (Complex.ext hre him.symm)
    rw [hmul] at hz
    exact (sub_eq_zero.mp hz).symm
  · intro hz
    change (Bᴴ * B) * ρ = ((‖B‖ ^ 2 : ℝ) : ℂ) • ρ at hz
    have hzero : G * ρ = 0 := by rw [hmul, hz, sub_self]
    rw [hzero, trace_zero, Complex.zero_re] at htrace
    exact sub_eq_zero.mp htrace.symm

/-- Every complex matrix in positive dimension has a unique closest scalar
matrix in operator norm, including nonnormal matrices. -/
theorem existsUnique_min_rightVariance_scalar (hd : 0 < d) (A : Mat) :
    ∃! c : ℂ, ∀ z : ℂ, ‖A - c • 1‖ ≤ ‖A - z • 1‖ := by
  obtain ⟨ρ, hρ, hmax⟩ := exists_rightVariance_maximizer hd A
  obtain ⟨heq, hs⟩ := rightVariance_scalar_certificate A hρ hmax
  refine ⟨(A * ρ).trace, fun z => ?_, fun z hz => ?_⟩
  · have hb := hs z
    rw [← heq] at hb
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [sq_nonneg ‖(A * ρ).trace - z‖])
  · have hb := hs z
    rw [← heq] at hb
    have hu := pow_le_pow_left₀ (norm_nonneg _) (hz (A * ρ).trace) 2
    have hzero : ‖(A * ρ).trace - z‖ = 0 := by nlinarith only [hb, hu]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

end Matrix
