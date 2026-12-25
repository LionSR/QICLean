/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import QICLean.ManyBody.Thermal.GeneralizedCovariance
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import QICLean.Analysis.Exponential.KroneckerExponential
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.TraceInequality.TraceHolderSchatten
import QICLean.Entropy.Relative.RelativeEntropyDataProcessing

/-!
# Bounds and convexity of the generalized covariance

For a state `ρ` and `τ ∈ [0, 1]` the form `(X, Y) ↦ Tr(ρ^τ Xᴴ ρ^{1-τ} Y)` is positive semidefinite,
and the generalized covariance is this form on the complement of the identity. Hence
`|cov_ρ^τ(A, B)| ≤ ‖A‖ ‖B‖`. For Hermitian `A` the function `τ ↦ cov_ρ^τ(A, A)` is convex, but
`τ ↦ |cov_ρ^τ(A, B)|` is not convex in general.

## Main results

* `ManyBody.norm_generalizedCovariance_le`: the bound by the operator norms.
* `ManyBody.generalizedCovariance_kronecker`: the covariance vanishes in a product state.
* `ManyBody.trace_mul_mul_mul_of_rank_one`: it vanishes in a pure state for `0 < τ < 1`.
* `ManyBody.convexOn_re_generalizedCovariance_self`: convexity for equal Hermitian observables.
* `ManyBody.exists_not_convexOn_norm_generalizedCovariance`: a state of a two-level system in which
  the absolute value is not convex.

## References

* M. Kliesch, C. Gogolin, M. J. Kastoryano, A. Riera, J. Eisert, *Locality of temperature*,
  arXiv:1309.0816, the section on the generalized covariance.

**Local fix (the covariance bound):** the source derives the bound from `‖A - Tr(ρ A)‖ = ‖A‖`, which
fails in general; the bound is proved here from the positive semidefinite form. The source also
claims convexity of `τ ↦ cov_ρ^τ(A, A)` without assuming `A` Hermitian. See
`docs/paper-gaps/kgkre14_generalized_covariance.tex`.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
open ManyBody.GlobalMarkov

namespace ManyBody

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### The bound by the norms -/

/-- `|Tr(ρ^τ A ρ^{1-τ} B)| ≤ ‖A‖ ‖B‖` for a state `ρ` and `τ ∈ [0, 1]`. -/
theorem norm_trace_posDefPow_mul_le {ρ : Matrix α α ℂ} (hρ : ρ.PosDef) (hρ1 : ρ.trace = 1)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (A B : Matrix α α ℂ) :
    ‖(posDefPow ρ τ * A * posDefPow ρ (1 - τ : ℝ) * B).trace‖ ≤ ‖A‖ * ‖B‖ := by
  have hK : (CFC.log ρ).IsHermitian := IsSelfAdjoint.log
  have h := Matrix.norm_trace_list_prod_mul_exp_smul_le ![A, B] (fun _ ↦ CFC.log ρ) (fun _ ↦ hK)
    ![1 - τ, τ] (by simp [Fin.forall_fin_two, hτ.1, hτ.2]) (by simp)
  have he : NormedSpace.exp (CFC.log ρ) = ρ := CFC.exp_log ρ hρ.isStrictlyPositive
  simp only [he, hρ1, Complex.one_re, Real.one_rpow, Finset.prod_const_one, mul_one,
    List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ] at h
  refine le_of_eq_of_le (congrArg norm ?_) h
  rw [posDefPow, posDefPow, Complex.coe_smul, Complex.coe_smul, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **The generalized covariance is bounded by the norms** (arXiv:1309.0816, eq. `cov_bound`): for a
state `ρ` and `τ ∈ [0, 1]`, `|cov_ρ^τ(A, B)| ≤ ‖A‖ ‖B‖`. -/
theorem norm_generalizedCovariance_le {ρ : Matrix α α ℂ} (hρ : ρ.PosDef) (hρ1 : ρ.trace = 1)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (A B : Matrix α α ℂ) :
    ‖generalizedCovariance ρ τ A B‖ ≤ ‖A‖ * ‖B‖ := by
  -- With `P = ρ^{τ/2}` and `Q = ρ^{(1-τ)/2}` the form is the Frobenius product of `Q X P`, `Q Y P`.
  set P := posDefPow ρ (τ / 2 : ℝ)
  set Q := posDefPow ρ ((1 - τ) / 2 : ℝ)
  have hP : Pᴴ = P := posDefPow_real_isHermitian ρ _
  have hQ : Qᴴ = Q := posDefPow_real_isHermitian ρ _
  have hPP : P * P = posDefPow ρ τ := by
    rw [← posDefPow_add, ← Complex.ofReal_add, add_halves]
  have hQQ : Q * Q = posDefPow ρ (1 - τ : ℝ) := by
    rw [← posDefPow_add, ← Complex.ofReal_add, add_halves]
  have hform : ∀ X Y : Matrix α α ℂ, ((Q * X * P)ᴴ * (Q * Y * P)).trace =
      (posDefPow ρ τ * Xᴴ * posDefPow ρ (1 - τ : ℝ) * Y).trace := fun X Y ↦ by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP, hQ, ← hPP, ← hQQ]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm P (P * _)]
    simp only [Matrix.mul_assoc]
  have hmul : posDefPow ρ τ * posDefPow ρ (1 - τ : ℝ) = ρ := by
    rw [← posDefPow_add, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one,
      posDefPow_one hρ]
  have hmul' : posDefPow ρ (1 - τ : ℝ) * posDefPow ρ τ = ρ := by
    rw [← posDefPow_add, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one,
      posDefPow_one hρ]
  have hone_left : ∀ Y : Matrix α α ℂ,
      ((Q * 1 * P)ᴴ * (Q * Y * P)).trace = (ρ * Y).trace := fun Y ↦ by
    rw [hform, Matrix.conjTranspose_one, Matrix.mul_one, hmul]
  have hone_right : ∀ X : Matrix α α ℂ,
      ((Q * X * P)ᴴ * (Q * 1 * P)).trace = (ρ * Xᴴ).trace := fun X ↦ by
    rw [hform, Matrix.mul_one, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hmul',
      Matrix.trace_mul_comm]
  -- Remove from `A` its component along the identity.
  set c := (ρ * Aᴴ).trace
  have hc : star c = (ρ * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hρ.isHermitian.eq, Matrix.trace_mul_comm]
  have hsub : Q * (Aᴴ - c • 1) * P = Q * Aᴴ * P - c • (Q * 1 * P) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hcov : ((Q * (Aᴴ - c • 1) * P)ᴴ * (Q * B * P)).trace = generalizedCovariance ρ τ A B := by
    rw [hsub, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.sub_mul,
      Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, hone_left, hform,
      Matrix.conjTranspose_conjTranspose, hc, smul_eq_mul, generalizedCovariance]
  have hsq : ∀ X : Matrix α α ℂ, Matrix.frobeniusNormSq (Q * X * P) =
      ((Q * X * P)ᴴ * (Q * X * P)).trace.re := fun X ↦ by
    rw [Matrix.frobeniusNormSq_eq_re_trace_mul_conjTranspose, Matrix.trace_mul_comm]
  have hle : ∀ X : Matrix α α ℂ, Matrix.frobeniusNormSq (Q * X * P) ≤ ‖X‖ ^ 2 := fun X ↦ by
    rw [hsq, hform]
    refine (Complex.re_le_norm _).trans
      ((norm_trace_posDefPow_mul_le hρ hρ1 hτ Xᴴ X).trans_eq ?_)
    rw [Matrix.l2_opNorm_conjTranspose, sq]
  have hproj : Matrix.frobeniusNormSq (Q * (Aᴴ - c • 1) * P) ≤ ‖A‖ ^ 2 := by
    have h1 : ((Q * (Aᴴ - c • 1) * P)ᴴ * (Q * (Aᴴ - c • 1) * P)).trace =
        ((Q * Aᴴ * P)ᴴ * (Q * Aᴴ * P)).trace - star c * c := by
      rw [hsub, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sub, Matrix.trace_smul, hone_left, hone_right, smul_eq_mul]
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_one, hρ1, ← hc]
      ring
    have h2 := hle Aᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at h2
    rw [hsq] at h2 ⊢
    rw [h1, Complex.sub_re, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    linarith [Complex.normSq_nonneg c]
  rw [← hcov]
  exact (norm_trace_conjTranspose_mul_le _ _).trans (mul_le_mul (Real.sqrt_le_iff.2
    ⟨norm_nonneg _, hproj⟩) (Real.sqrt_le_iff.2 ⟨norm_nonneg _, hle B⟩) (Real.sqrt_nonneg _)
      (norm_nonneg _))

/-! ### Product states and pure states -/

/-- **The generalized covariance vanishes in a product state** for observables of the two factors
(arXiv:1309.0816, after eq. `def_cov`). -/
theorem generalizedCovariance_kronecker {γ : Type*} [Fintype γ] [DecidableEq γ]
    {ρ : Matrix α α ℂ} {σ : Matrix γ γ ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) (hρ1 : ρ.trace = 1)
    (hσ1 : σ.trace = 1) (τ : ℝ) (A : Matrix α α ℂ) (B : Matrix γ γ ℂ) :
    generalizedCovariance (ρ ⊗ₖ σ) τ (A ⊗ₖ 1) (1 ⊗ₖ B) = 0 := by
  have hpow : ∀ z : ℂ, posDefPow (ρ ⊗ₖ σ) z = posDefPow ρ z ⊗ₖ posDefPow σ z := fun z ↦ by
    rw [posDefPow, Matrix.log_kronecker hρ hσ, smul_add, ← Matrix.smul_kronecker,
      ← Matrix.kronecker_smul, Matrix.exp_kronecker_sum, posDefPow, posDefPow]
  have h : ∀ {M : Matrix α α ℂ}, M.PosDef → posDefPow M (1 - τ : ℝ) * posDefPow M τ = M :=
    fun hM ↦ by rw [← posDefPow_add, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one,
      posDefPow_one hM]
  have h' : ∀ {M : Matrix γ γ ℂ}, M.PosDef → posDefPow M τ * posDefPow M (1 - τ : ℝ) = M :=
    fun hM ↦ by rw [← posDefPow_add, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one,
      posDefPow_one hM]
  rw [generalizedCovariance, hpow, hpow]
  simp only [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, h' hσ, hρ1, hσ1,
    mul_one, one_mul]
  rw [Matrix.trace_mul_comm (_ * A), ← Matrix.mul_assoc, h hρ, sub_self]

omit [DecidableEq α] in
/-- **The generalized covariance vanishes in a pure state** for `0 < τ < 1`
(arXiv:1309.0816, after eq. `def_cov`). For the projection `ρ` on a vector all powers with positive
exponent are `ρ`, and `Tr(ρ A ρ B) = Tr(ρ A) Tr(ρ B)`. -/
theorem trace_mul_mul_mul_of_rank_one (u v : α → ℂ) (A B : Matrix α α ℂ) :
    (Matrix.vecMulVec u v * A * Matrix.vecMulVec u v * B).trace =
      (Matrix.vecMulVec u v * A).trace * (Matrix.vecMulVec u v * B).trace := by
  rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
    Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul, dotProduct_comm u]

/-! ### Convexity in the exponent -/

/-- The powers of a positive diagonal matrix. -/
theorem posDefPow_diagonal {p : α → ℝ} (hp : ∀ i, 0 < p i) (t : ℝ) :
    posDefPow (Matrix.diagonal fun i ↦ (p i : ℂ)) t =
      Matrix.diagonal fun i ↦ ((p i ^ t : ℝ) : ℂ) := by
  have hcont : ContinuousOn Real.log (Set.range p) := Real.continuousOn_log.mono fun x hx ↦ by
    obtain ⟨i, rfl⟩ := hx
    exact (hp i).ne'
  rw [posDefPow, CFC.log, Matrix.cfc_diagonal p Real.log hcont, Complex.coe_smul,
    ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, Pi.smul_apply, Complex.real_smul, ← Complex.ofReal_mul,
    ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Real.rpow_def_of_pos (hp i), mul_comm]

/-- The covariance in a diagonal state. -/
theorem generalizedCovariance_diagonal {p : α → ℝ} (hp : ∀ i, 0 < p i) (τ : ℝ)
    (A B : Matrix α α ℂ) :
    generalizedCovariance (Matrix.diagonal fun i ↦ (p i : ℂ)) τ A B =
      ∑ i, ∑ j, ((p i ^ τ * p j ^ (1 - τ) : ℝ) : ℂ) * (A i j * B j i) -
        (∑ i, p i * A i i) * ∑ i, p i * B i i := by
  have ht : ∀ M : Matrix α α ℂ,
      ((Matrix.diagonal fun i ↦ (p i : ℂ)) * M).trace = ∑ i, p i * M i i := fun M ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  rw [generalizedCovariance, posDefPow_diagonal hp, posDefPow_diagonal hp, ht, ht]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (N := B), Matrix.mul_diagonal,
    Matrix.diagonal_mul, Complex.ofReal_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem convexOn_univ_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) : ConvexOn ℝ Set.univ fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (𝕜 := ℝ) (0 : ℝ) convex_univ
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

/-- **The generalized variance is convex in the exponent** for a Hermitian observable
(arXiv:1309.0816, the section on the generalized covariance). -/
theorem convexOn_re_generalizedCovariance_self {ρ : Matrix α α ℂ} (hρ : ρ.PosDef)
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    ConvexOn ℝ Set.univ fun τ : ℝ ↦ (generalizedCovariance ρ τ A A).re := by
  -- In an eigenbasis of `ρ` the first term is a sum of exponentials with weights `|A i j|²`.
  set U := hρ.isHermitian.eigenvectorUnitary
  set p := hρ.isHermitian.eigenvalues
  set D : Matrix α α ℂ := Matrix.diagonal fun i ↦ (p i : ℂ)
  have hp : ∀ i, 0 < p i := hρ.eigenvalues_pos
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (by
    ext i; simp [Complex.conj_ofReal])
  have hU : star (U : Matrix α α ℂ) * U = 1 := Unitary.coe_star_mul_self _
  have hρD : ρ = U * D * star (U : Matrix α α ℂ) := hρ.isHermitian.spectral_theorem
  have hpow : ∀ z : ℂ, posDefPow ρ z = U * posDefPow D z * star (U : Matrix α α ℂ) := fun z ↦ by
    have hlog : CFC.log ρ = U * CFC.log D * star (U : Matrix α α ℂ) := by
      rw [hρD, CFC.log, CFC.log, Matrix.cfc_conj_unitary hD]
    have hinv : (U : Matrix α α ℂ)⁻¹ = star (U : Matrix α α ℂ) := Matrix.inv_eq_left_inv hU
    rw [posDefPow, posDefPow, hlog, ← hinv, ← Matrix.exp_conj _ _ Unitary.isUnit_coe,
      Matrix.mul_smul, Matrix.smul_mul]
  set A' : Matrix α α ℂ := star (U : Matrix α α ℂ) * A * U
  have hA' : A'.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul _ hA
  have hcov : ∀ τ : ℝ, generalizedCovariance ρ τ A A = generalizedCovariance D τ A' A' := by
    intro τ
    have h1 : (ρ * A).trace = (D * A').trace := by
      rw [hρD, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [A', Matrix.mul_assoc]
    rw [generalizedCovariance, generalizedCovariance, h1, hpow, hpow]
    congr 1
    simp only [A', Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hval : ∀ τ : ℝ, (generalizedCovariance ρ τ A A).re =
      ∑ i, ∑ j, ‖A' i j‖ ^ 2 * (p i ^ τ * p j ^ (1 - τ)) -
        ((∑ i, p i * A' i i) * ∑ i, p i * A' i i).re := fun τ ↦ by
    rw [hcov, generalizedCovariance_diagonal hp, Complex.sub_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hA'.apply j i, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm]
  simp only [hval]
  refine ConvexOn.sub ?_ (concaveOn_const _ convex_univ)
  refine convexOn_univ_sum _ _ fun i ↦ convexOn_univ_sum _ _ fun j ↦ ?_
  have he : (fun τ : ℝ ↦ p i ^ τ * p j ^ (1 - τ)) = fun τ : ℝ ↦
      Real.exp ((Real.log (p i) - Real.log (p j)) * τ + Real.log (p j)) := by
    funext τ
    rw [Real.rpow_def_of_pos (hp i), Real.rpow_def_of_pos (hp j), ← Real.exp_add]
    ring_nf
  have hc : ConvexOn ℝ Set.univ fun τ : ℝ ↦ p i ^ τ * p j ^ (1 - τ) := by
    rw [he]
    have h := convexOn_exp.comp_affineMap
      ((Real.log (p i) - Real.log (p j)) • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (Real.log (p j)))
    simpa [Function.comp_def] using h
  exact hc.smul (sq_nonneg ‖A' i j‖)

/-- **The absolute value of the generalized covariance is not convex in the exponent.** The source
leaves this open (arXiv:1309.0816, the section on the generalized covariance). In the state
`diag(4/5, 1/5)` with `A = 5 σ_z + σ_x` and `B = 5 σ_z - σ_x` the value is `15` at `τ = 0` and
`τ = 1` and `76/5` at `τ = 1/2`. -/
theorem exists_not_convexOn_norm_generalizedCovariance :
    ∃ ρ A B : Matrix (Fin 2) (Fin 2) ℂ, ρ.PosDef ∧ ρ.trace = 1 ∧ A.IsHermitian ∧ B.IsHermitian ∧
      ¬ ConvexOn ℝ (Set.Icc 0 1) fun τ : ℝ ↦ ‖generalizedCovariance ρ τ A B‖ := by
  let p : Fin 2 → ℝ := ![4 / 5, 1 / 5]
  have hp : ∀ i, 0 < p i := by simp [Fin.forall_fin_two, p]
  refine ⟨Matrix.diagonal fun i ↦ (p i : ℂ), !![5, 1; 1, -5], !![5, -1; -1, -5], ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.PosDef.diagonal fun i ↦ by exact_mod_cast hp i
  · norm_num [Matrix.trace, Fin.sum_univ_two, p]
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  intro h
  have hhalf : (4 / 5 : ℝ) ^ (1 / 2 : ℝ) * (1 / 5 : ℝ) ^ (1 / 2 : ℝ) = 2 / 5 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow,
      show (4 / 5 * (1 / 5) : ℝ) = (2 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hval : ∀ τ : ℝ, generalizedCovariance (Matrix.diagonal fun i ↦ (p i : ℂ)) τ
      !![5, 1; 1, -5] !![5, -1; -1, -5] =
        ((16 - ((4 / 5) ^ τ * (1 / 5) ^ (1 - τ) + (1 / 5) ^ τ * (4 / 5) ^ (1 - τ)) : ℝ) : ℂ) := by
    intro τ
    have h1 : (4 / 5 : ℝ) ^ τ * (4 / 5 : ℝ) ^ (1 - τ) = 4 / 5 := by
      rw [← Real.rpow_add (by norm_num), add_sub_cancel, Real.rpow_one]
    have h2 : (1 / 5 : ℝ) ^ τ * (1 / 5 : ℝ) ^ (1 - τ) = 1 / 5 := by
      rw [← Real.rpow_add (by norm_num), add_sub_cancel, Real.rpow_one]
    rw [generalizedCovariance_diagonal hp]
    simp only [Fin.sum_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, h1, h2]
    push_cast
    ring
  obtain ⟨-, h⟩ := h
  have hm := h (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    (one_half_pos (α := ℝ)).le (one_half_pos (α := ℝ)).le (add_halves 1)
  simp only [hval, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs] at hm
  norm_num [hhalf, mul_comm ((1 / 5 : ℝ) ^ (1 / 2 : ℝ))] at hm

end ManyBody
