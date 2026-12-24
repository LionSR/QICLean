/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.HermitianUnitaryPath
public import QICLean.Analysis.FunctionalCalculus.CfcComplex
public import QICLean.Analysis.Norm.ApproximateProjector
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The variance of a matrix in a vector, and approximate eigenvectors

The variance `‖(A - ⟨ψ, A ψ⟩) ψ‖²` of a matrix `A` in a unit vector `ψ` is small exactly when `ψ` is
an approximate eigenvector of `A`. This file collects the elementary facts by which this property
passes to products, to the factors of a product of two unitaries, and to functions of a Hermitian
matrix. All errors are explicit.

## Main definitions

* `Matrix.vectorVariance` — the variance of a matrix in a vector.

## Main results

* `Matrix.vectorVariance_le` — the variance is the least value of `‖(A - a) ψ‖²`.
* `Matrix.norm_ofFn_prod_apply_sub_le` — approximate eigenvectors of the factors of a product.
* `Matrix.vectorVariance_eq_of_mem_unitaryGroup` — the variance of a unitary is `1 - |⟨ψ, W ψ⟩|²`.
* `Matrix.vectorVariance_left_le_of_mul` — the variance of a factor of a product of unitaries.
* `Matrix.vectorVariance_cfcC_le` — the variance of a Lipschitz function of a Hermitian matrix.
* `Matrix.norm_hermitianUnitaryPath_apply_sub_le` — approximate eigenvectors of `e^{itA}`.
* `Complex.exists_int_abs_sub_le_of_norm_exp_sub_one_le` — a real number `x` with `e^{2πix}` close
  to `1` is close to an integer.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, eq. `def: var` and Lemmas
  `lma:variance of product`, `lem:Var W1W2`, `lma:varf`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix.Norms.L2Operator

/-- **Numbers whose phase is close to one are close to an integer.** The chord `|e^{2πix} - 1|` is
at least four times the distance from `x` to the nearest integer. -/
theorem Complex.exists_int_abs_sub_le_of_norm_exp_sub_one_le {x ε : ℝ}
    (h : ‖Complex.exp (2 * Real.pi * x * Complex.I) - 1‖ ≤ ε) : ∃ m : ℤ, |x - m| ≤ ε / 4 := by
  refine ⟨round x, ?_⟩
  set y : ℝ := x - round x with hy
  have hy2 : |y| ≤ 1 / 2 := abs_sub_round x
  have hexp : Complex.exp (2 * Real.pi * x * Complex.I) =
      Complex.exp (Complex.I * ((2 * Real.pi * y : ℝ) : ℂ)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨round x, by rw [hy]; push_cast; ring⟩
  rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * y / 2 = Real.pi * y by ring, norm_mul, Real.norm_two, Real.norm_eq_abs] at h
  have hsin : 2 * |y| ≤ |Real.sin (Real.pi * y)| := by
    have h1 := Real.mul_abs_le_abs_sin (x := Real.pi * y) (by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos])
    rwa [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at h1
  linarith

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "T" => toEuclideanCLM (n := n) (𝕜 := ℂ)

/-- **The variance of a matrix in a vector**, `‖(A - ⟨ψ, A ψ⟩) ψ‖²`; it is meant for unit vectors.
Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, eq. `def: var`. -/
noncomputable def vectorVariance (ψ : EuclideanSpace ℂ n) (A : Matrix n n ℂ) : ℝ :=
  ‖T A ψ - ⟪ψ, T A ψ⟫_ℂ • ψ‖ ^ 2

theorem vectorVariance_nonneg (ψ : EuclideanSpace ℂ n) (A : Matrix n n ℂ) :
    0 ≤ vectorVariance ψ A :=
  sq_nonneg _

/-- A bound on the variance is a bound on the distance of `A ψ` from the multiple of `ψ`. -/
theorem norm_apply_sub_le_of_vectorVariance_le {ψ : EuclideanSpace ℂ n} {A : Matrix n n ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : vectorVariance ψ A ≤ ε ^ 2) : ‖T A ψ - ⟪ψ, T A ψ⟫_ℂ • ψ‖ ≤ ε :=
  (sq_le_sq₀ (norm_nonneg _) hε).mp h

variable {ψ : EuclideanSpace ℂ n}

/-- The square of the distance from `A ψ` to a multiple of the unit vector `ψ`. -/
theorem norm_apply_sub_smul_sq (hψ : ‖ψ‖ = 1) (A : Matrix n n ℂ) (a : ℂ) :
    ‖T A ψ - a • ψ‖ ^ 2 = vectorVariance ψ A + ‖⟪ψ, T A ψ⟫_ℂ - a‖ ^ 2 := by
  set c := ⟪ψ, T A ψ⟫_ℂ with hc
  have horth : ⟪T A ψ - c • ψ, (c - a) • ψ⟫_ℂ = 0 := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hψ,
      ← inner_conj_symm, ← hc]
    simp
  have h := norm_add_sq (𝕜 := ℂ) (T A ψ - c • ψ) ((c - a) • ψ)
  rw [horth, map_zero, mul_zero, add_zero, norm_smul, hψ, mul_one, sub_smul,
    sub_add_sub_cancel] at h
  exact h

/-- **Variational characterization of the variance.** Bachmann, Bols, De Roeck and Fraas,
arXiv:1810.07351, the formula before Lemma `lma:varf`: the variance is the infimum of
`‖(A - a) ψ‖²`, attained at `a = ⟨ψ, A ψ⟩`. -/
theorem vectorVariance_le (hψ : ‖ψ‖ = 1) (A : Matrix n n ℂ) (a : ℂ) :
    vectorVariance ψ A ≤ ‖T A ψ - a • ψ‖ ^ 2 := by
  rw [norm_apply_sub_smul_sq hψ]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The expectation of `A` is as close to `a` as `A ψ` is to `a ψ`. -/
theorem norm_inner_sub_le (hψ : ‖ψ‖ = 1) (A : Matrix n n ℂ) (a : ℂ) :
    ‖⟪ψ, T A ψ⟫_ℂ - a‖ ≤ ‖T A ψ - a • ψ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_apply_sub_smul_sq hψ]
  exact le_add_of_nonneg_left (vectorVariance_nonneg _ _)

/-! ### Products -/

/-- **Products of matrices with a common approximate eigenvector.** If `A_i ψ` is within `δ` of
`a_i ψ`, and the norms of the `A_i` and the numbers `|a_i|` are at most `M ≥ 1`, then
`A_1 ⋯ A_k ψ` is within `k M^{k-1} δ` of `a_1 ⋯ a_k ψ`. Bachmann, Bols, De Roeck and Fraas,
arXiv:1810.07351, Lemma `lma:variance of product`, with the error made explicit. -/
theorem norm_ofFn_prod_apply_sub_le {M δ : ℝ} (hM : 1 ≤ M) {k : ℕ}
    (A : Fin k → Matrix n n ℂ) (a : Fin k → ℂ) (hA : ∀ i, ‖A i‖ ≤ M) (ha : ∀ i, ‖a i‖ ≤ M)
    (h : ∀ i, ‖T (A i) ψ - a i • ψ‖ ≤ δ) :
    ‖T (List.ofFn A).prod ψ - (∏ i, a i) • ψ‖ ≤ k * M ^ (k - 1) * δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hδ : 0 ≤ δ := (norm_nonneg _).trans (h 0)
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    have ih := ih (fun i ↦ A i.succ) (fun i ↦ a i.succ) (fun i ↦ hA _) (fun i ↦ ha _) fun i ↦ h _
    set P := (List.ofFn fun i ↦ A i.succ).prod with hP
    set p := ∏ i : Fin k, a i.succ with hp
    have hpM : ‖p‖ ≤ M ^ k := by
      rw [hp, norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ha i.succ).trans_eq (by simp)
    have hsplit : T (List.ofFn A).prod ψ - (∏ i, a i) • ψ =
        T (A 0) (T P ψ - p • ψ) + p • (T (A 0) ψ - a 0 • ψ) := by
      rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, map_mul, ← hP, ← hp, map_sub,
        map_smul, smul_sub, smul_smul, mul_comm (a 0) p, mul_apply_eq_comp]
      abel
    have h1 : ‖T (A 0) (T P ψ - p • ψ)‖ ≤ M * (k * M ^ (k - 1) * δ) :=
      ((T (A 0)).le_opNorm _).trans (mul_le_mul (hA 0) ih (norm_nonneg _) hM0)
    have h2 : ‖p • (T (A 0) ψ - a 0 • ψ)‖ ≤ M ^ k * δ := by
      rw [norm_smul]
      exact mul_le_mul hpM (h 0) (norm_nonneg _) (by positivity)
    have h3 : M * (k * M ^ (k - 1) * δ) = k * M ^ k * δ := by
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; ring
    rw [hsplit, Nat.add_sub_cancel]
    push_cast
    linarith [norm_add_le (T (A 0) (T P ψ - p • ψ)) (p • (T (A 0) ψ - a 0 • ψ))]

/-! ### Unitary matrices -/

/-- A unitary matrix preserves the norm of a vector. -/
theorem norm_apply_of_mem_unitaryGroup {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ)
    (x : EuclideanSpace ℂ n) : ‖T W x‖ = ‖x‖ := by
  have h : (T W).adjoint (T W x) = x := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← mul_apply_eq_comp, ← map_mul,
      (mem_unitaryGroup_iff'.mp hW), map_one, one_apply_eq_self]
  have h1 : ‖T W x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_left, h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

/-- **The variance of a unitary matrix** in a unit vector is `1 - |⟨ψ, W ψ⟩|²`. Bachmann, Bols,
De Roeck and Fraas, arXiv:1810.07351, eq. `UnitaryVar`. -/
theorem vectorVariance_eq_of_mem_unitaryGroup (hψ : ‖ψ‖ = 1) {W : Matrix n n ℂ}
    (hW : W ∈ unitaryGroup n ℂ) : vectorVariance ψ W = 1 - ‖⟪ψ, T W ψ⟫_ℂ‖ ^ 2 := by
  have h := norm_apply_sub_smul_sq hψ W 0
  rw [zero_smul, sub_zero, sub_zero, norm_apply_of_mem_unitaryGroup hW, hψ, one_pow] at h
  linarith

/-- **The factors of a product of unitary matrices.** If the expectation of `W₁ W₂` in `ψ`
factorizes up to `ζ`, then the variance of `W₁` exceeds that of `W₁ W₂` by at most `2 ζ`. Bachmann,
Bols, De Roeck and Fraas, arXiv:1810.07351, Lemma `lem:Var W1W2`; there `ζ` is the clustering
error. -/
theorem vectorVariance_left_le_of_mul (hψ : ‖ψ‖ = 1) {W₁ W₂ : Matrix n n ℂ}
    (hW₁ : W₁ ∈ unitaryGroup n ℂ) (hW₂ : W₂ ∈ unitaryGroup n ℂ) {ζ : ℝ}
    (h : ‖⟪ψ, T (W₁ * W₂) ψ⟫_ℂ - ⟪ψ, T W₁ ψ⟫_ℂ * ⟪ψ, T W₂ ψ⟫_ℂ‖ ≤ ζ) :
    vectorVariance ψ W₁ ≤ vectorVariance ψ (W₁ * W₂) + 2 * ζ := by
  have hle {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) : ‖⟪ψ, T W ψ⟫_ℂ‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) ψ (T W ψ)
    rwa [norm_apply_of_mem_unitaryGroup hW, hψ, one_mul] at this
  rw [vectorVariance_eq_of_mem_unitaryGroup hψ hW₁,
    vectorVariance_eq_of_mem_unitaryGroup hψ (mul_mem hW₁ hW₂)]
  have h1 := norm_sub_norm_le ⟪ψ, T (W₁ * W₂) ψ⟫_ℂ (⟪ψ, T W₁ ψ⟫_ℂ * ⟪ψ, T W₂ ψ⟫_ℂ)
  rw [norm_mul] at h1
  have h2 := hle hW₁
  have h3 := hle hW₂
  have h4 := hle (mul_mem hW₁ hW₂)
  have h5 : ‖⟪ψ, T W₁ ψ⟫_ℂ‖ * ‖⟪ψ, T W₂ ψ⟫_ℂ‖ ≤ ‖⟪ψ, T W₁ ψ⟫_ℂ‖ :=
    mul_le_of_le_one_right (norm_nonneg _) h3
  have h6 : 0 ≤ ζ := (norm_nonneg _).trans h
  nlinarith [norm_nonneg ⟪ψ, T W₁ ψ⟫_ℂ, norm_nonneg ⟪ψ, T (W₁ * W₂) ψ⟫_ℂ]

/-! ### Functions of a Hermitian matrix -/

/-- Two matrices diagonal in one orthonormal basis are compared through their eigenvalues. -/
private theorem norm_apply_le_of_eigenvectors {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ n)) {M N : Matrix n n ℂ} {g h : ι → ℂ} {K : ℝ}
    (hK : 0 ≤ K) (hM : ∀ i, T M (b i) = g i • b i) (hN : ∀ i, T N (b i) = h i • b i)
    (hgh : ∀ i, ‖g i‖ ≤ K * ‖h i‖) (x : EuclideanSpace ℂ n) : ‖T M x‖ ≤ K * ‖T N x‖ := by
  classical
  have hcoord {M : Matrix n n ℂ} {g : ι → ℂ} (hM : ∀ i, T M (b i) = g i • b i) (i : ι) :
      ⟪b i, T M x⟫_ℂ = g i * ⟪b i, x⟫_ℂ := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, hM, inner_sum, inner_smul_right, b.inner_eq_ite, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, b.repr_apply_apply]
    exact mul_comm _ _
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, ← b.sum_sq_norm_inner_right (T M x), ← b.sum_sq_norm_inner_right (T N x),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hcoord hM, hcoord hN, norm_mul, norm_mul, ← mul_pow, ← mul_assoc]
  gcongr
  exact hgh i

/-- The matrix `A - l` acts on the eigenbasis of `A` by the numbers `λ - l`. -/
private theorem sub_smul_one_apply_eigenvectorBasis {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (l : ℝ) (i : n) : T (A - (l : ℂ) • 1) (hA.eigenvectorBasis i) =
      ((hA.eigenvalues i - l : ℝ) : ℂ) • hA.eigenvectorBasis i := by
  have h : T A (hA.eigenvectorBasis i) = (hA.eigenvalues i : ℂ) • hA.eigenvectorBasis i :=
    WithLp.ofLp_injective 2 (hA.mulVec_eigenvectorBasis i)
  rw [map_sub, map_smul, map_one, _root_.sub_apply, h, Complex.ofReal_sub, sub_smul]
  rfl

/-- The vector `(B - c) x`. -/
private theorem sub_smul_one_apply (B : Matrix n n ℂ) (c : ℂ) (x : EuclideanSpace ℂ n) :
    T (B - c • 1) x = T B x - c • x := by
  rw [map_sub, map_smul, map_one]
  rfl

/-- **The variance of a function of a Hermitian matrix.** For `f : ℝ → ℂ` with Lipschitz constant
`K`, the variance of `f(A)` is at most `K²` times that of `A`. Bachmann, Bols, De Roeck and Fraas,
arXiv:1810.07351, Lemma `lma:varf`, where `f` is continuously differentiable and `K` bounds its
derivative. -/
theorem vectorVariance_cfcC_le (hψ : ‖ψ‖ = 1) {A : Matrix n n ℂ} (hA : A.IsHermitian) {f : ℝ → ℂ}
    {K : NNReal} (hf : LipschitzWith K f) :
    vectorVariance ψ (cfcC A f) ≤ (K : ℝ) ^ 2 * vectorVariance ψ A := by
  set l : ℝ := (⟪ψ, T A ψ⟫_ℂ).re with hl
  have hreal : ((l : ℝ) : ℂ) = ⟪ψ, T A ψ⟫_ℂ :=
    (isSymmetric_toEuclideanLin_iff.mpr hA).coe_re_inner_self_apply ψ
  have hfb (i : n) : T (cfcC A f - f l • 1) (hA.eigenvectorBasis i) =
      (f (hA.eigenvalues i) - f l) • hA.eigenvectorBasis i := by
    have hr (g : ℝ → ℝ) : T (cfc g A) (hA.eigenvectorBasis i) =
        (g (hA.eigenvalues i) : ℂ) • hA.eigenvectorBasis i :=
      WithLp.ofLp_injective 2 (hA.cfc_mulVec_eigenvectorBasis g i)
    rw [sub_smul_one_apply, cfcC, map_add, map_smul, _root_.add_apply, _root_.smul_apply, hr, hr,
      smul_smul, ← add_smul, ← sub_smul]
    congr 2
    rw [mul_comm]
    exact Complex.re_add_im _
  have h := norm_apply_le_of_eigenvectors hA.eigenvectorBasis K.coe_nonneg hfb
    (sub_smul_one_apply_eigenvectorBasis hA l) (fun i ↦ by
      rw [Complex.norm_real, ← dist_eq_norm, ← dist_eq_norm]
      exact hf.dist_le_mul _ _) ψ
  rw [sub_smul_one_apply, sub_smul_one_apply, hreal] at h
  calc vectorVariance ψ (cfcC A f) ≤ ‖T (cfcC A f) ψ - f l • ψ‖ ^ 2 := vectorVariance_le hψ _ _
    _ ≤ (K * ‖T A ψ - ⟪ψ, T A ψ⟫_ℂ • ψ‖) ^ 2 := by gcongr
    _ = _ := mul_pow _ _ _

/-- **Approximate eigenvectors of the unitary group of a Hermitian matrix.** The distance of
`e^{itA} x` from `e^{itl} x` is at most `|t|` times that of `A x` from `l x`. This is Lemma
`lma:varf` of Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, for the exponential function,
with the eigenvalue. -/
theorem norm_hermitianUnitaryPath_apply_sub_le {A : Matrix n n ℂ} (hA : A.IsHermitian) (l t : ℝ)
    (x : EuclideanSpace ℂ n) :
    ‖T (hermitianUnitaryPath A t) x - Complex.exp (t * l * Complex.I) • x‖ ≤
      |t| * ‖T A x - (l : ℂ) • x‖ := by
  have hM (i : n) : T (hermitianUnitaryPath A t - Complex.exp (t * l * Complex.I) • 1)
      (hA.eigenvectorBasis i) = (Complex.exp (t * hA.eigenvalues i * Complex.I) -
        Complex.exp (t * l * Complex.I)) • hA.eigenvectorBasis i := by
    have h : T (hermitianUnitaryPath A t) (hA.eigenvectorBasis i) =
        Complex.exp (t * hA.eigenvalues i * Complex.I) • hA.eigenvectorBasis i :=
      WithLp.ofLp_injective 2
        (SpectralFilter.hermitianUnitaryPath_mulVec (hA.mulVec_eigenvectorBasis i) t)
    rw [sub_smul_one_apply, h, sub_smul]
  have h := norm_apply_le_of_eigenvectors hA.eigenvectorBasis (abs_nonneg t) hM
    (sub_smul_one_apply_eigenvectorBasis hA l) (fun i ↦ by
      have h1 : Complex.exp (t * hA.eigenvalues i * Complex.I) - Complex.exp (t * l * Complex.I) =
          Complex.exp ((t * l : ℝ) * Complex.I) *
            (Complex.exp (Complex.I * ((t * (hA.eigenvalues i - l) : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]
        push_cast
        congr 2
        ring
      rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        ← Real.norm_eq_abs t, ← norm_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le) x
  rwa [sub_smul_one_apply, sub_smul_one_apply] at h

end Matrix
