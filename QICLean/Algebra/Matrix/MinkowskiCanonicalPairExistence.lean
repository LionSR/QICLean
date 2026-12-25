/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.MinkowskiForm
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Four-dimensional real Minkowski canonical-pair existence

This module proves `Matrix.exists_minkowskiCanonicalPair`, establishing the four-dimensional real
canonical-pair theorem for Minkowski-selfadjoint matrices (`Cᵀ M = M C`,
`M = diag(1, -1, -1, -1)`): every such matrix is simultaneously similar and `M`-congruent to one
of the four canonical patterns of Gohberg--Lancaster--Rodman Theorem 5.3 in signature `(1, 3)` and
Verstraete--Dehaene--De Moor Theorem 3.

## Main results

* `Matrix.exists_minkowskiCanonicalPair_of_nonreal` — canonical-pair reduction when `C` has a
  non-real complex eigenvalue
* `Matrix.exists_minkowskiCanonicalPair_of_timelike_eigenvector` — diagonal canonical-pair
  reduction when `C` has a timelike real eigenvector
* `Matrix.exists_minkowskiCanonicalPair_of_nilpotent_order3` — size-3 Jordan-block reduction when
  `(C - a • 1)` has a chain of length 3
* `Matrix.exists_minkowskiCanonicalPair_of_nilpotent_order2` — size-2 Jordan-block reduction when
  `(C - a • 1)` has a nondegenerate chain of length 2
* `Matrix.exists_minkowskiCanonicalPair` — existence of an invertible `X` and
  `data : MinkowskiCanonicalData` satisfying `C = X⁻¹ * data.jordan * X` and
  `X * minkowskiMetric * Xᵀ = data.metric`

## References

* Gohberg, Lancaster, Rodman, *Matrices and Indefinite Scalar Products* (1983), Part I, Ch. 5,
  Theorem 5.3 (signature `(1, 3)` specialization).
* Verstraete, Dehaene, De Moor, *Local filtering operations on two qubits*,
  arXiv:quant-ph/0011111v1, Theorem 3.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

private theorem isMinkowskiSelfAdjoint_sub_smul_one {C : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : IsMinkowskiSelfAdjoint C) (a : ℝ) : IsMinkowskiSelfAdjoint (C - a • 1) := by
  change (C - a • 1).transpose * minkowskiMetric = minkowskiMetric * (C - a • 1)
  rw [transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    show C.transpose * minkowskiMetric = minkowskiMetric * C from hC]

/-- The step common to all four patterns. Let the span of `v` be invariant under `C`, with
invertible Gram matrix and containing a timelike vector `u`. Then its `M`-orthogonal complement is
invariant and negative definite, so it has an `M`-orthonormal basis of eigenvectors of `C`. The two
conditions on the span are stated through its orthogonal complement. -/
private theorem exists_eigenbasis_orth {C : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : IsMinkowskiSelfAdjoint C) {k m : ℕ} (hm : 4 - k = m) (v : Fin k → Fin 4 → ℝ)
    (hG : (Matrix.of fun i j : Fin k ↦ minkowskiForm (v i) (v j)).det ≠ 0)
    (hinv : ∀ w, (∀ i, minkowskiForm (v i) w = 0) → ∀ i, minkowskiForm (C *ᵥ v i) w = 0)
    (u : Fin 4 → ℝ) (hu : 0 < minkowskiForm u u)
    (huv : ∀ w, (∀ i, minkowskiForm (v i) w = 0) → minkowskiForm u w = 0) :
    ∃ (e : Fin m → Fin 4 → ℝ) (d : Fin m → ℝ),
      (∀ i j, minkowskiForm (v i) (e j) = 0) ∧ (∀ i j, minkowskiForm (e j) (v i) = 0) ∧
      (∀ i, C *ᵥ e i = d i • e i) ∧
      (∀ i j, minkowskiForm (e i) (e j) = if i = j then -1 else 0) := by
  obtain ⟨e, d, he, hCe, horth⟩ := exists_neg_orthonormal_eigenbasis hC (W := minkowskiOrth v)
    (fun x hx i ↦ by rw [← minkowskiForm_selfAdjoint hC]; exact hinv x hx i)
    (fun x hx hne ↦ minkowskiForm_neg_of_orth_timelike hu (huv x hx) hne)
    ((finrank_minkowskiOrth_of_gram_isUnit v
      ((isUnit_iff_isUnit_det _).mpr hG.isUnit)).trans hm)
  exact ⟨e, d, fun i j ↦ he j i, fun i j ↦ by rw [minkowskiForm_symm, he j i], hCe, horth⟩

attribute [local simp] minkowskiForm_add_left minkowskiForm_add_right minkowskiForm_sub_left
  minkowskiForm_sub_right minkowskiForm_smul_left minkowskiForm_smul_right

/-- The real and imaginary parts of an eigenvector with non-real eigenvalue `μ`, multiplied by a
suitable complex number, form a hyperbolic pair. -/
private theorem exists_hyperbolic_pair_of_nonreal {C : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : IsMinkowskiSelfAdjoint C) {μ : ℂ} (hμim : μ.im ≠ 0)
    (hμ : Module.End.HasEigenvalue (C.map (algebraMap ℝ ℂ)).mulVecLin μ) :
    ∃ u₁ u₂ : Fin 4 → ℝ, C *ᵥ u₁ = μ.re • u₁ - μ.im • u₂ ∧ C *ᵥ u₂ = μ.im • u₁ + μ.re • u₂ ∧
      minkowskiForm u₁ u₁ = 0 ∧ minkowskiForm u₂ u₂ = 0 ∧ minkowskiForm u₁ u₂ = 1 := by
  obtain ⟨w, hw_mem, hw_ne⟩ := hμ.exists_hasEigenvector
  have hw : (C.map (algebraMap ℝ ℂ)) *ᵥ w = μ • w := by
    simpa [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] using hw_mem
  let u : Fin 4 → ℝ := fun i ↦ (w i).re
  let v : Fin 4 → ℝ := fun i ↦ (w i).im
  have hCu : C *ᵥ u = μ.re • u - μ.im • v := by
    ext i
    simpa [mulVec, dotProduct, u, v, Complex.re_sum, Complex.mul_re] using
      congrArg Complex.re (congrFun hw i)
  have hCv : C *ᵥ v = μ.im • u + μ.re • v := by
    ext i
    simpa [mulVec, dotProduct, u, v, Complex.im_sum, Complex.mul_im, add_comm] using
      congrArg Complex.im (congrFun hw i)
  have hsum : minkowskiForm u u + minkowskiForm v v = 0 := by
    have h := minkowskiForm_selfAdjoint hC u v
    simp only [hCu, hCv, minkowskiForm_sub_left, minkowskiForm_add_right, minkowskiForm_smul_left,
      minkowskiForm_smul_right] at h
    exact (mul_eq_zero.mp (by linear_combination -h : μ.im * _ = 0)).resolve_left hμim
  have hli : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    -- Applying `C` gives `b u = a v` as well, so `a² + b²` annihilates `u` and `v`.
    have hba : b • u - a • v = 0 := by
      refine (smul_eq_zero.mp ?_).resolve_left hμim
      calc μ.im • (b • u - a • v) = C *ᵥ (a • u + b • v) - μ.re • (a • u + b • v) := by
            rw [mulVec_add, mulVec_smul, mulVec_smul, hCu, hCv]; module
        _ = 0 := by rw [hab, mulVec_zero, smul_zero, sub_zero]
    have hu : (a ^ 2 + b ^ 2) • u = 0 := by
      calc _ = a • (a • u + b • v) + b • (b • u - a • v) := by module
        _ = 0 := by rw [hab, hba, smul_zero, smul_zero, add_zero]
    have hv : (a ^ 2 + b ^ 2) • v = 0 := by
      calc _ = b • (a • u + b • v) - a • (b • u - a • v) := by module
        _ = 0 := by rw [hab, hba, smul_zero, smul_zero, sub_zero]
    have h0 : a ^ 2 + b ^ 2 = 0 := by
      by_contra h
      exact hw_ne (funext fun i ↦ Complex.ext (congrFun ((smul_eq_zero.mp hu).resolve_left h) i)
        (congrFun ((smul_eq_zero.mp hv).resolve_left h) i))
    exact ⟨by nlinarith only [h0, sq_nonneg a, sq_nonneg b],
      by nlinarith only [h0, sq_nonneg a, sq_nonneg b]⟩
  let z : ℂ := ⟨minkowskiForm u u, minkowskiForm u v⟩
  have hz : z ≠ 0 := fun h ↦ by
    have h1 : minkowskiForm u u = 0 := congrArg Complex.re h
    exact not_exists_two_dim_isotropic hli h1 (congrArg Complex.im h)
      (by linarith only [hsum, h1])
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (Complex.I / z) two_pos
  have hcz : c ^ 2 * z = Complex.I := by rw [hc, div_mul_cancel₀ _ hz]
  have hre : (c.re * c.re - c.im * c.im) * minkowskiForm u u -
      (c.re * c.im + c.im * c.re) * minkowskiForm u v = 0 := by
    simpa [sq, z] using congrArg Complex.re hcz
  have him : (c.re * c.re - c.im * c.im) * minkowskiForm u v +
      (c.re * c.im + c.im * c.re) * minkowskiForm u u = 1 := by
    simpa [sq, z] using congrArg Complex.im hcz
  refine ⟨c.re • u - c.im • v, c.re • v + c.im • u, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mulVec_sub, mulVec_smul, mulVec_smul, hCu, hCv]; module
  · rw [mulVec_add, mulVec_smul, mulVec_smul, hCu, hCv]; module
  · simp only [minkowskiForm_sub_left, minkowskiForm_sub_right, minkowskiForm_smul_left,
      minkowskiForm_smul_right, minkowskiForm_symm v u]
    linear_combination hre + c.im ^ 2 * hsum
  · simp only [minkowskiForm_add_left, minkowskiForm_add_right, minkowskiForm_smul_left,
      minkowskiForm_smul_right, minkowskiForm_symm v u]
    linear_combination -hre + c.re ^ 2 * hsum
  · simp only [minkowskiForm_sub_left, minkowskiForm_add_right, minkowskiForm_smul_left,
      minkowskiForm_smul_right, minkowskiForm_symm v u]
    linear_combination him - c.re * c.im * hsum

/-- Canonical-pair reduction when the complexification of `C` admits a non-real eigenvalue `μ`:
real and imaginary eigenvector components span a signature-`(1, 1)` invariant plane, and its
negative-definite `M`-orthogonal complement yields two real `M`-orthonormal eigenvectors. -/
theorem exists_minkowskiCanonicalPair_of_nonreal {C : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : IsMinkowskiSelfAdjoint C) {μ : ℂ} (hμim : μ.im ≠ 0)
    (hμ : Module.End.HasEigenvalue (C.map (algebraMap ℝ ℂ)).mulVecLin μ) :
    ∃ (data : MinkowskiCanonicalData) (X : Matrix (Fin 4) (Fin 4) ℝ),
      IsUnit X ∧ C = X⁻¹ * data.jordan * X ∧
      X * minkowskiMetric * X.transpose = data.metric := by
  obtain ⟨u₁, u₂, hC1, hC2, h11, h22, h12⟩ := exists_hyperbolic_pair_of_nonreal hC hμim hμ
  have h21 := (minkowskiForm_symm u₂ u₁).trans h12
  obtain ⟨e, d, hve, hev, hCe, horth⟩ := exists_eigenbasis_orth hC (m := 2) rfl ![u₁, u₂]
    (by simp [det_fin_two, h11, h22, h12, h21])
    (fun w hw ↦ by simp_all [Fin.forall_fin_two]) (u₁ + u₂) (by simp [h11, h22, h12, h21])
    (fun w hw ↦ by simp_all [Fin.forall_fin_two])
  simp only [Fin.forall_fin_two, cons_val_zero, cons_val_one] at hve hev
  refine ⟨.conjugatePair μ.re μ.im (d 0) (d 1) hμim,
    exists_canonical_pair_of_column_basis _ ![u₁, u₂, e 0, e 1] (fun j ↦ ?_) (fun i j ↦ ?_)⟩
  · fin_cases j <;> simp [MinkowskiCanonicalData.jordan, blockDiag211, realConjugatePairBlock,
      Fin.sum_univ_four, hC1, hC2, hCe, sub_eq_add_neg]
  · fin_cases i <;> fin_cases j <;> simp [MinkowskiCanonicalData.metric, blockDiag211, sipMatrix,
      finReversePerm, h11, h22, h12, h21, hve, hev, horth]

/-- Diagonal canonical-pair reduction when `C` admits a timelike real eigenvector `v`:
normalizing `v` and diagonalizing `C` on its negative-definite `M`-orthogonal complement yields
the four-real-block canonical pair. -/
theorem exists_minkowskiCanonicalPair_of_timelike_eigenvector {C : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : IsMinkowskiSelfAdjoint C) {a : ℝ} {v : Fin 4 → ℝ}
    (hv : C *ᵥ v = a • v) (htl : 0 < minkowskiForm v v) :
    ∃ (data : MinkowskiCanonicalData) (X : Matrix (Fin 4) (Fin 4) ℝ),
      IsUnit X ∧ C = X⁻¹ * data.jordan * X ∧
      X * minkowskiMetric * X.transpose = data.metric := by
  let c : ℝ := (Real.sqrt (minkowskiForm v v))⁻¹
  let u₀ : Fin 4 → ℝ := c • v
  have h00 : minkowskiForm u₀ u₀ = 1 := by
    simp only [u₀, minkowskiForm_smul_left, minkowskiForm_smul_right, c]
    have hsq := Real.sq_sqrt htl.le
    have hne := (Real.sqrt_pos.mpr htl).ne'
    field_simp [hne]; linarith
  have hCu₀ : C *ᵥ u₀ = a • u₀ := by rw [mulVec_smul, hv, smul_comm]
  obtain ⟨e, d, hve, hev, hCe, horth⟩ := exists_eigenbasis_orth hC (m := 3) rfl ![u₀]
    (by simp [h00]) (fun w hw ↦ by simp_all) u₀ (by simp [h00]) (fun w hw ↦ hw 0)
  simp only [Fin.forall_fin_one, cons_val_fin_one] at hve hev
  refine ⟨.fourReal a (d 0) (d 1) (d 2),
    exists_canonical_pair_of_column_basis _ ![u₀, e 0, e 1, e 2] (fun j ↦ ?_) (fun i j ↦ ?_)⟩
  · fin_cases j <;> simp [MinkowskiCanonicalData.jordan, Fin.sum_univ_four, hCu₀, hCe]
  · fin_cases i <;> fin_cases j <;> simp [MinkowskiCanonicalData.metric, minkowskiMetric, h00,
      hve, hev, horth]

private theorem minkowskiForm_neg_of_orth_isotropic {y z : Fin 4 → ℝ}
    (hzz : minkowskiForm z z = 0) (hyz : minkowskiForm y z = 0)
    (hyz_li : ∀ α β : ℝ, α • y + β • z = 0 → α = 0 ∧ β = 0) :
    minkowskiForm y y < 0 := by
  by_contra! h
  refine not_exists_two_dim_nonneg hyz_li fun α β ↦ ?_
  have : minkowskiForm (α • y + β • z) (α • y + β • z) = α ^ 2 * minkowskiForm y y := by
    simp only [minkowskiForm_add_left, minkowskiForm_add_right, minkowskiForm_smul_left,
      minkowskiForm_smul_right, minkowskiForm_symm z y, hyz, hzz]
    ring
  rw [this]
  positivity

private theorem exists_sq_mul_eq_one {α : ℝ} (hα : 0 < α) : ∃ s : ℝ, s ^ 2 * α = 1 :=
  ⟨(Real.sqrt α)⁻¹, by rw [inv_pow, Real.sq_sqrt hα.le, inv_mul_cancel₀ hα.ne']⟩

/-- Size-3 real Jordan-block canonical-pair reduction when `C - a • 1` has a generalized
eigenvector chain of length 3. -/
theorem exists_minkowskiCanonicalPair_of_nilpotent_order3 {C : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : IsMinkowskiSelfAdjoint C) {a : ℝ} {x : Fin 4 → ℝ}
    (hx3 : ((C - a • 1) ^ 3) *ᵥ x = 0) (hx2 : ((C - a • 1) ^ 2) *ᵥ x ≠ 0) :
    ∃ (data : MinkowskiCanonicalData) (X : Matrix (Fin 4) (Fin 4) ℝ),
      IsUnit X ∧ C = X⁻¹ * data.jordan * X ∧
      X * minkowskiMetric * X.transpose = data.metric := by
  let N : Matrix (Fin 4) (Fin 4) ℝ := C - a • 1
  have hN : IsMinkowskiSelfAdjoint N := isMinkowskiSelfAdjoint_sub_smul_one hC a
  have hCN (v : Fin 4 → ℝ) : C *ᵥ v = N *ᵥ v + a • v := by
    simp [N, sub_mulVec, smul_mulVec]
  obtain ⟨y, hy⟩ : ∃ y, N *ᵥ x = y := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, N *ᵥ y = z := ⟨_, rfl⟩
  have hz_ne : z ≠ 0 := by rwa [← hz, ← hy, mulVec_mulVec, ← sq]
  have hNz : N *ᵥ z = 0 := by
    rwa [← hz, ← hy, mulVec_mulVec, mulVec_mulVec, ← pow_three']
  have hzz : minkowskiForm z z = 0 := by
    rw [← hz, minkowskiForm_selfAdjoint hN, hz, hNz, minkowskiForm_zero_right]
  have hyz : minkowskiForm y z = 0 := by
    rw [← hy, minkowskiForm_selfAdjoint hN, hNz, minkowskiForm_zero_right]
  have hxz : minkowskiForm x z = minkowskiForm y y := by
    rw [← hz, ← minkowskiForm_selfAdjoint hN, hy]
  have hyy : minkowskiForm y y < 0 := by
    refine minkowskiForm_neg_of_orth_isotropic hzz hyz fun α β h ↦ ?_
    have hα : α = 0 := by
      have h' := congrArg (N *ᵥ ·) h
      simp only [mulVec_add, mulVec_smul, hz, hNz, smul_zero, add_zero, mulVec_zero] at h'
      exact (smul_eq_zero.mp h').resolve_right hz_ne
    rw [hα, zero_smul, zero_add] at h
    exact ⟨hα, (smul_eq_zero.mp h).resolve_right hz_ne⟩
  -- Correct the chain by multiples of `N` so that it becomes orthogonal, and normalize it.
  obtain ⟨s, hs⟩ := exists_sq_mul_eq_one (neg_pos.mpr hyy)
  obtain ⟨c, hc⟩ : ∃ c, minkowskiForm x y + 2 * c * minkowskiForm y y = 0 :=
    ⟨-minkowskiForm x y / (2 * minkowskiForm y y), by field_simp [hyy.ne]; ring⟩
  obtain ⟨c', hc'⟩ : ∃ c', minkowskiForm x x + 2 * c * minkowskiForm x y +
      c ^ 2 * minkowskiForm y y + 2 * c' * minkowskiForm y y = 0 :=
    ⟨-(minkowskiForm x x + 2 * c * minkowskiForm x y + c ^ 2 * minkowskiForm y y) /
      (2 * minkowskiForm y y), by field_simp [hyy.ne]; ring⟩
  have hyx := minkowskiForm_symm y x
  have hzx := (minkowskiForm_symm z x).trans hxz
  have hzy := (minkowskiForm_symm z y).trans hyz
  obtain ⟨v₀, hv0⟩ : ∃ v, s • z = v := ⟨_, rfl⟩
  obtain ⟨v₁, hv1⟩ : ∃ v, s • (y + c • z) = v := ⟨_, rfl⟩
  obtain ⟨v₂, hv2⟩ : ∃ v, s • (x + c • y + c' • z) = v := ⟨_, rfl⟩
  have hC0 : C *ᵥ v₀ = a • v₀ := by
    rw [hCN, ← hv0, mulVec_smul, hNz, smul_zero, zero_add]
  have hC1 : C *ᵥ v₁ = v₀ + a • v₁ := by
    simp only [hCN, ← hv0, ← hv1, mulVec_smul, mulVec_add, hz, hNz, smul_zero, add_zero]
  have hC2 : C *ᵥ v₂ = v₁ + a • v₂ := by
    simp only [hCN, ← hv1, ← hv2, mulVec_smul, mulVec_add, hy, hz, hNz, smul_zero, add_zero]
  have h00 : minkowskiForm v₀ v₀ = 0 := by simp [← hv0, hzz]
  have h01 : minkowskiForm v₀ v₁ = 0 := by simp [← hv0, ← hv1, hzz, hzy]
  have h02 : minkowskiForm v₀ v₂ = -1 := by
    simp [← hv0, ← hv2, hzz, hzy, hzx]; linear_combination -hs
  have h11 : minkowskiForm v₁ v₁ = -1 := by
    simp [← hv1, hzz, hzy, hyz]; linear_combination -hs
  have h12 : minkowskiForm v₁ v₂ = 0 := by
    simp [← hv1, ← hv2, hzz, hzy, hyz, hzx, hyx]; linear_combination s ^ 2 * hc
  have h22 : minkowskiForm v₂ v₂ = 0 := by
    simp [← hv2, hzz, hzy, hyz, hzx, hxz, hyx]; linear_combination s ^ 2 * hc'
  have h10 := (minkowskiForm_symm v₁ v₀).trans h01
  have h20 := (minkowskiForm_symm v₂ v₀).trans h02
  have h21 := (minkowskiForm_symm v₂ v₁).trans h12
  clear hv0 hv1 hv2
  obtain ⟨e, d, hve, hev, hCe, horth⟩ := exists_eigenbasis_orth hC (m := 1) rfl ![v₀, v₁, v₂]
    (by simp [det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22])
    (fun w hw ↦ by simp_all [Fin.forall_fin_succ]) (v₀ - v₂) (by simp [h00, h02, h20, h22])
    (fun w hw ↦ by simp_all [Fin.forall_fin_succ])
  simp only [Fin.forall_fin_succ] at hve hev
  refine ⟨.realJordanThree a (d 0),
    exists_canonical_pair_of_column_basis _ ![v₀, v₁, v₂, e 0] (fun j ↦ ?_) (fun i j ↦ ?_)⟩
  · fin_cases j <;> simp [MinkowskiCanonicalData.jordan, blockDiag31, realJordanBlock,
      Fin.sum_univ_four, hC0, hC1, hC2, hCe]
  · fin_cases i <;> fin_cases j <;> simp_all [MinkowskiCanonicalData.metric, blockDiag31,
      signedSipMatrix, sipMatrix, finReversePerm]

/-- Size-2 real Jordan-block canonical-pair reduction when `C - a • 1` has a chain of length 2
with nondegenerate Minkowski pairing `minkowskiForm y ((C - a • 1) *ᵥ y) ≠ 0`. -/
theorem exists_minkowskiCanonicalPair_of_nilpotent_order2 {C : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : IsMinkowskiSelfAdjoint C) {a : ℝ} {y : Fin 4 → ℝ}
    (hy2 : ((C - a • 1) ^ 2) *ᵥ y = 0)
    (hbeta : minkowskiForm y ((C - a • 1) *ᵥ y) ≠ 0) :
    ∃ (data : MinkowskiCanonicalData) (X : Matrix (Fin 4) (Fin 4) ℝ),
      IsUnit X ∧ C = X⁻¹ * data.jordan * X ∧
      X * minkowskiMetric * X.transpose = data.metric := by
  let N : Matrix (Fin 4) (Fin 4) ℝ := C - a • 1
  have hN : IsMinkowskiSelfAdjoint N := isMinkowskiSelfAdjoint_sub_smul_one hC a
  have hCN (v : Fin 4 → ℝ) : C *ᵥ v = N *ᵥ v + a • v := by
    simp [N, sub_mulVec, smul_mulVec]
  obtain ⟨z, hz⟩ : ∃ z, N *ᵥ y = z := ⟨_, rfl⟩
  have hNz : N *ᵥ z = 0 := by rwa [← hz, mulVec_mulVec, ← sq]
  have hzz : minkowskiForm z z = 0 := by
    rw [← hz, minkowskiForm_selfAdjoint hN, hz, hNz, minkowskiForm_zero_right]
  change minkowskiForm y (N *ᵥ y) ≠ 0 at hbeta
  rw [hz] at hbeta
  have hzy := minkowskiForm_symm z y
  obtain ⟨ε, s, hs⟩ : ∃ (ε : GLRSign) (s : ℝ), s ^ 2 * minkowskiForm y z = ε.toReal := by
    rcases hbeta.lt_or_gt with h | h
    · obtain ⟨s, hs⟩ := exists_sq_mul_eq_one (neg_pos.mpr h)
      exact ⟨.negative, s, by rw [GLRSign.toReal_negative]; linear_combination -hs⟩
    · obtain ⟨s, hs⟩ := exists_sq_mul_eq_one h
      exact ⟨.positive, s, hs⟩
  obtain ⟨c, hc⟩ : ∃ c, minkowskiForm y y + 2 * c * minkowskiForm y z = 0 :=
    ⟨-minkowskiForm y y / (2 * minkowskiForm y z), by field_simp [hbeta]; ring⟩
  obtain ⟨v₀, hv0⟩ : ∃ v, s • z = v := ⟨_, rfl⟩
  obtain ⟨v₁, hv1⟩ : ∃ v, s • (y + c • z) = v := ⟨_, rfl⟩
  have hC0 : C *ᵥ v₀ = a • v₀ := by
    rw [hCN, ← hv0, mulVec_smul, hNz, smul_zero, zero_add]
  have hC1 : C *ᵥ v₁ = v₀ + a • v₁ := by
    simp only [hCN, ← hv0, ← hv1, mulVec_smul, mulVec_add, hz, hNz, smul_zero, add_zero]
  have h00 : minkowskiForm v₀ v₀ = 0 := by simp [← hv0, hzz]
  have h01 : minkowskiForm v₀ v₁ = ε.toReal := by
    simp [← hv0, ← hv1, hzz, hzy]; linear_combination hs
  have h11 : minkowskiForm v₁ v₁ = 0 := by
    simp [← hv1, hzz, hzy]; linear_combination s ^ 2 * hc
  have h10 := (minkowskiForm_symm v₁ v₀).trans h01
  have hε : ε.toReal * ε.toReal = 1 := by rw [← sq, ε.toReal_sq]
  clear hv0 hv1 hs
  obtain ⟨e, d, hve, hev, hCe, horth⟩ := exists_eigenbasis_orth hC (m := 2) rfl ![v₀, v₁]
    (by simp [det_fin_two, h00, h01, h10, h11, hε])
    (fun w hw ↦ by simp_all [Fin.forall_fin_two]) (v₀ + ε.toReal • v₁)
    (by simp [h00, h01, h10, h11, hε]) (fun w hw ↦ by simp_all [Fin.forall_fin_two])
  simp only [Fin.forall_fin_two, cons_val_zero, cons_val_one] at hve hev
  refine ⟨.realJordanTwo ε a (d 0) (d 1),
    exists_canonical_pair_of_column_basis _ ![v₀, v₁, e 0, e 1] (fun j ↦ ?_) (fun i j ↦ ?_)⟩
  · fin_cases j <;> simp [MinkowskiCanonicalData.jordan, blockDiag211, realJordanBlock,
      Fin.sum_univ_four, hC0, hC1, hCe]
  · fin_cases i <;> fin_cases j <;> simp [MinkowskiCanonicalData.metric, blockDiag211,
      signedSipMatrix, sipMatrix, finReversePerm, h00, h01, h10, h11, hve, hev, horth]

private theorem pow_four_eq_zero_of_mem_maxGenEigenspace {C : Matrix (Fin 4) (Fin 4) ℝ} {a : ℝ}
    {x : Fin 4 → ℝ} (hx : x ∈ Module.End.maxGenEigenspace C.mulVecLin a) :
    ((C - a • 1) ^ 4) *ᵥ x = 0 := by
  have hle : Module.End.maxGenEigenspace C.mulVecLin a =
      Module.End.genEigenspace C.mulVecLin a (Module.finrank ℝ (Fin 4 → ℝ)) :=
    Module.End.maxGenEigenspace_eq_genEigenspace_finrank C.mulVecLin a
  rw [hle, Module.finrank_fin_fun, Module.End.genEigenspace_nat, LinearMap.mem_ker] at hx
  have hpow : ∀ m : ℕ, ((C.mulVecLin - a • (1 : Module.End ℝ (Fin 4 → ℝ))) ^ m) x =
      ((C - a • 1) ^ m) *ᵥ x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, ih]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        Matrix.mulVecLin_apply, sub_mul, smul_mul_assoc, one_mul, sub_mulVec, smul_mulVec,
        mulVec_mulVec]
  rwa [hpow 4] at hx

private theorem minkowskiForm_pow_mulVec {N : Matrix (Fin 4) (Fin 4) ℝ}
    (hN : IsMinkowskiSelfAdjoint N) (x : Fin 4 → ℝ) (i j : ℕ) :
    minkowskiForm ((N ^ i) *ᵥ x) ((N ^ j) *ᵥ x) = minkowskiForm x ((N ^ (i + j)) *ᵥ x) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', ← mulVec_mulVec, minkowskiForm_selfAdjoint hN, mulVec_mulVec, ← pow_succ', ih,
      Nat.add_right_comm, Nat.add_assoc]

/-- **Four-dimensional real Minkowski canonical-pair theorem (GLR Theorem 5.3 in signature
`(1, 3)`).** Every `4 × 4` real Minkowski-selfadjoint matrix `C` (`Cᵀ M = M C`) admits an
invertible real matrix `X` and one of the four canonical data families `data` such that
`C = X⁻¹ * data.jordan * X` and `X * M * Xᵀ = data.metric`.

Source: Gohberg--Lancaster--Rodman (1983), Part I, Ch. 5, Theorem 5.3;
Verstraete--Dehaene--De Moor, arXiv:quant-ph/0011111v1, Theorem 3. -/
theorem exists_minkowskiCanonicalPair {C : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : IsMinkowskiSelfAdjoint C) :
    ∃ (data : MinkowskiCanonicalData) (X : Matrix (Fin 4) (Fin 4) ℝ),
      IsUnit X ∧ C = X⁻¹ * data.jordan * X ∧
      X * minkowskiMetric * X.transpose = data.metric := by
  by_cases hnonreal : ∃ μ : ℂ,
      Module.End.HasEigenvalue (C.map (algebraMap ℝ ℂ)).mulVecLin μ ∧ μ.im ≠ 0
  · obtain ⟨μ, hμ, hμim⟩ := hnonreal
    exact exists_minkowskiCanonicalPair_of_nonreal hC hμim hμ
  · push Not at hnonreal
    have htop := iSup_maxGenEigenspace_eq_top_of_forall_eigenvalue_im_eq_zero hnonreal
    simp only [Matrix.toLin'_apply'] at htop
    let e₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
    have he₀ : e₀ ∈ ⨆ a : ℝ, Module.End.maxGenEigenspace C.mulVecLin a := by rw [htop]; trivial
    rw [Submodule.mem_iSup_iff_exists_finsupp] at he₀
    obtain ⟨f, hf_mem, hf_sum⟩ := he₀
    have hsum_pos : ∑ a ∈ f.support, minkowskiForm (f a) (f a) = 1 := by
      have h1 : minkowskiForm e₀ e₀ = 1 := by simp [minkowskiForm_eq, e₀]
      rw [← h1, ← hf_sum, Finsupp.sum, minkowskiForm_sum_left]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [minkowskiForm_sum_right, Finset.sum_eq_single a]
      · intro b _ hba
        exact minkowskiForm_eq_zero_of_mem_maxGenEigenspace_ne hC (Ne.symm hba)
          (hf_mem a) (hf_mem b)
      · intro ha'; exact absurd ha ha'
    have hex_pos : ∃ a ∈ f.support, 0 < minkowskiForm (f a) (f a) := by
      by_contra hall
      push Not at hall
      have hle : ∑ a ∈ f.support, minkowskiForm (f a) (f a) ≤ 0 :=
        Finset.sum_nonpos hall
      linarith
    obtain ⟨a, _, hfa_pos⟩ := hex_pos
    -- `x` is a timelike generalized eigenvector; the powers of `N` on `x` determine the pattern.
    let x : Fin 4 → ℝ := f a
    let N : Matrix (Fin 4) (Fin 4) ℝ := C - a • 1
    have hpow := minkowskiForm_pow_mulVec (isMinkowskiSelfAdjoint_sub_smul_one hC a) x
    by_cases h1 : N *ᵥ x = 0
    · rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h1
      exact exists_minkowskiCanonicalPair_of_timelike_eigenvector hC h1 hfa_pos
    by_cases h2 : (N ^ 2) *ᵥ x = 0
    · -- `N x` is isotropic, hence not orthogonal to the timelike vector `x`.
      refine exists_minkowskiCanonicalPair_of_nilpotent_order2 hC h2 fun h0 ↦
        (minkowskiForm_neg_of_orth_timelike hfa_pos h0 h1).ne ?_
      have h := hpow 1 1
      rwa [pow_one, h2, minkowskiForm_zero_right] at h
    · refine exists_minkowskiCanonicalPair_of_nilpotent_order3 hC (by_contra fun h3 ↦ ?_) h2
      -- Otherwise `N² x` and `N³ x` span an isotropic plane.
      have h4 : (N ^ 4) *ᵥ x = 0 := pow_four_eq_zero_of_mem_maxGenEigenspace (hf_mem a)
      have hzero (i : ℕ) : (N ^ (i + 4)) *ᵥ x = 0 := by
        rw [pow_add, ← mulVec_mulVec, h4, mulVec_zero]
      refine not_exists_two_dim_isotropic (u := (N ^ 2) *ᵥ x) (v := (N ^ 3) *ᵥ x) (fun α β h ↦ ?_)
        (by rw [hpow, h4, minkowskiForm_zero_right])
        (by rw [hpow, hzero 1, minkowskiForm_zero_right])
        (by rw [hpow, hzero 2, minkowskiForm_zero_right])
      have hα : α = 0 := by
        have h' := congrArg (N *ᵥ ·) h
        simp only [mulVec_add, mulVec_smul, mulVec_mulVec, ← pow_succ', Nat.reduceAdd, h4,
          smul_zero, add_zero, mulVec_zero] at h'
        exact (smul_eq_zero.mp h').resolve_right h3
      rw [hα, zero_smul, zero_add] at h
      exact ⟨hα, (smul_eq_zero.mp h).resolve_right h3⟩

end Matrix
