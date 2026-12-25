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

/-- Canonical-pair reduction when the complexification of `C` admits a non-real eigenvalue `μ`:
real and imaginary eigenvector components span a signature-`(1, 1)` invariant plane, and its
negative-definite `M`-orthogonal complement yields two real `M`-orthonormal eigenvectors. -/
theorem exists_minkowskiCanonicalPair_of_nonreal {C : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : IsMinkowskiSelfAdjoint C) {μ : ℂ} (hμim : μ.im ≠ 0)
    (hμ : Module.End.HasEigenvalue (C.map (algebraMap ℝ ℂ)).mulVecLin μ) :
    ∃ (data : MinkowskiCanonicalData) (X : Matrix (Fin 4) (Fin 4) ℝ),
      IsUnit X ∧ C = X⁻¹ * data.jordan * X ∧
      X * minkowskiMetric * X.transpose = data.metric := by
  obtain ⟨w, hw_mem, hw_ne⟩ := hμ.exists_hasEigenvector
  have hw_eq : (C.map (algebraMap ℝ ℂ)) *ᵥ w = μ • w := by
    simpa [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] using hw_mem
  have hreal_part : ∀ (v : Fin 4 → ℂ),
      (C.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v →
      C *ᵥ (fun i ↦ (v i).re) = μ.re • (fun i ↦ (v i).re) - μ.im • (fun i ↦ (v i).im) ∧
      C *ᵥ (fun i ↦ (v i).im) = μ.im • (fun i ↦ (v i).re) + μ.re • (fun i ↦ (v i).im) := by
    intro v hv
    constructor <;> (ext i; have hi := congrFun hv i; simp only [mulVec, dotProduct, map_apply,
      Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply] at hi ⊢)
    · have := congrArg Complex.re hi
      simpa [Complex.re_sum, Complex.mul_re] using this
    · have := congrArg Complex.im hi
      simpa [Complex.im_sum, Complex.mul_im, add_comm] using this
  have hsum_zero : ∀ v : Fin 4 → ℂ, (C.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v →
      minkowskiForm (fun i ↦ (v i).re) (fun i ↦ (v i).re) +
        minkowskiForm (fun i ↦ (v i).im) (fun i ↦ (v i).im) = 0 := by
    intro v hv
    obtain ⟨hre, him⟩ := hreal_part v hv
    let u₁ : Fin 4 → ℝ := fun i ↦ (v i).re
    let u₂ : Fin 4 → ℝ := fun i ↦ (v i).im
    have h1 : minkowskiForm (C *ᵥ u₁) u₂ = minkowskiForm u₁ (C *ᵥ u₂) :=
      minkowskiForm_selfAdjoint hC u₁ u₂
    rw [hre, him, minkowskiForm_sub_left, minkowskiForm_add_right,
      minkowskiForm_smul_left, minkowskiForm_smul_left,
      minkowskiForm_smul_right, minkowskiForm_smul_right] at h1
    have h2 : μ.im * (minkowskiForm u₁ u₁ + minkowskiForm u₂ u₂) = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left hμim
  let u₀ : Fin 4 → ℝ := fun i ↦ (w i).re
  let v₀ : Fin 4 → ℝ := fun i ↦ (w i).im
  have hli0 : ∀ a b : ℝ, a • u₀ + b • v₀ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    obtain ⟨hre, him⟩ := hreal_part w hw_eq
    have hre' : C *ᵥ u₀ = μ.re • u₀ - μ.im • v₀ := hre
    have him' : C *ᵥ v₀ = μ.im • u₀ + μ.re • v₀ := him
    by_cases hb : b = 0
    · subst hb; simp only [zero_smul, add_zero] at hab
      by_cases ha : a = 0
      · exact ⟨ha, rfl⟩
      · have hu0 : u₀ = 0 := (smul_eq_zero.mp hab).resolve_left ha
        have hv0 : v₀ = 0 := by
          have := hre'; rw [hu0, mulVec_zero, smul_zero, zero_sub] at this
          have hneg : μ.im • v₀ = 0 := by
            ext i; have := congrFun this i
            simp only [Pi.zero_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
            linarith
          exact (smul_eq_zero.mp hneg).resolve_left hμim
        exact absurd (funext fun i ↦ Complex.ext (congrFun hu0 i) (congrFun hv0 i)) hw_ne
    · have hCeq : C *ᵥ (a • u₀ + b • v₀) = 0 := by rw [hab, mulVec_zero]
      rw [mulVec_add, mulVec_smul, mulVec_smul, hre', him'] at hCeq
      have hcomb : (a * μ.re + b * μ.im) • u₀ + (b * μ.re - a * μ.im) • v₀ = 0 := by
        ext i; have := congrFun hCeq i; simp at this ⊢; linarith
      have hkill : ((a ^ 2 + b ^ 2) * μ.im) • u₀ = 0 := by
        ext i
        have h1 := congrFun hab i; have h2 := congrFun hcomb i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
        linear_combination (a * μ.im - b * μ.re) * h1 + b * h2
      have hab_pos : (a ^ 2 + b ^ 2) * μ.im ≠ 0 :=
        mul_ne_zero (by positivity) hμim
      have hu0 : u₀ = 0 := (smul_eq_zero.mp hkill).resolve_left hab_pos
      rw [hu0, smul_zero, zero_add] at hab
      have hv0 : v₀ = 0 := (smul_eq_zero.mp hab).resolve_left hb
      exact absurd (funext fun i ↦ Complex.ext (congrFun hu0 i) (congrFun hv0 i)) hw_ne
  let z : ℂ := ⟨minkowskiForm u₀ u₀ - minkowskiForm v₀ v₀, 2 * minkowskiForm u₀ v₀⟩
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hre0 : minkowskiForm u₀ u₀ - minkowskiForm v₀ v₀ = 0 := congrArg Complex.re hz0
    have him0 : 2 * minkowskiForm u₀ v₀ = 0 := congrArg Complex.im hz0
    have hsum0 := hsum_zero w hw_eq
    exact not_exists_two_dim_isotropic hli0 (by linarith) (by linarith) (by linarith)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (2 * Complex.I / z) (by norm_num : 0 < 2)
  let w' : Fin 4 → ℂ := c • w
  have hw'_eq : (C.map (algebraMap ℝ ℂ)) *ᵥ w' = μ • w' := by
    simp only [w', mulVec_smul, hw_eq, smul_comm c μ]
  let u₁ : Fin 4 → ℝ := fun i ↦ (w' i).re
  let u₂ : Fin 4 → ℝ := fun i ↦ (w' i).im
  have hbilin : (⟨minkowskiForm u₁ u₁ - minkowskiForm u₂ u₂, 2 * minkowskiForm u₁ u₂⟩ : ℂ) =
      c ^ 2 * z := by
    have hu1 : ∀ i, u₁ i = c.re * u₀ i - c.im * v₀ i := fun i ↦ by
      simp [u₁, w', u₀, v₀, Complex.mul_re]
    have hu2 : ∀ i, u₂ i = c.re * v₀ i + c.im * u₀ i := fun i ↦ by
      simp [u₂, w', u₀, v₀, Complex.mul_im]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, sq, z, minkowskiForm_eq, hu1, hu2]; ring
    · simp only [Complex.mul_re, Complex.mul_im, sq, z, minkowskiForm_eq, hu1, hu2]; ring
  rw [hc, div_mul_cancel₀ _ hz_ne] at hbilin
  have hre_eq : minkowskiForm u₁ u₁ - minkowskiForm u₂ u₂ = 0 := by
    simpa using congrArg Complex.re hbilin
  have him_eq : 2 * minkowskiForm u₁ u₂ = 2 := by
    simpa using congrArg Complex.im hbilin
  have hsum' := hsum_zero w' hw'_eq
  have h11 : minkowskiForm u₁ u₁ = 0 := by linarith
  have h22 : minkowskiForm u₂ u₂ = 0 := by linarith
  have h12 : minkowskiForm u₁ u₂ = 1 := by linarith
  obtain ⟨hCu1, hCu2⟩ := hreal_part w' hw'_eq
  let W := minkowskiOrth ![u₁, u₂]
  have hW_inv : ∀ x ∈ W, C *ᵥ x ∈ W := fun x hx i ↦ by
    have hx0 : minkowskiForm u₁ x = 0 := hx 0
    have hx1 : minkowskiForm u₂ x = 0 := hx 1
    fin_cases i
    · change minkowskiForm u₁ (C *ᵥ x) = 0
      rw [← minkowskiForm_selfAdjoint hC, hCu1, minkowskiForm_sub_left,
        minkowskiForm_smul_left, minkowskiForm_smul_left, hx0, hx1]; ring
    · change minkowskiForm u₂ (C *ᵥ x) = 0
      rw [← minkowskiForm_selfAdjoint hC, hCu2, minkowskiForm_add_left,
        minkowskiForm_smul_left, minkowskiForm_smul_left, hx0, hx1]; ring
  have hW_neg : ∀ x ∈ W, x ≠ 0 → minkowskiForm x x < 0 := fun x hx hne ↦ by
    have htl : 0 < minkowskiForm (u₁ + u₂) (u₁ + u₂) := by
      rw [minkowskiForm_add_left, minkowskiForm_add_right, minkowskiForm_add_right,
        minkowskiForm_symm u₂ u₁, h11, h22, h12]; norm_num
    have horth : minkowskiForm (u₁ + u₂) x = 0 := by
      have hx0 : minkowskiForm u₁ x = 0 := hx 0
      have hx1 : minkowskiForm u₂ x = 0 := hx 1
      rw [minkowskiForm_add_left, hx0, hx1, add_zero]
    exact minkowskiForm_neg_of_orth_timelike htl horth hne
  have hW_dim : Module.finrank ℝ W = 2 := by
    have hG : IsUnit (Matrix.of fun i j : Fin 2 ↦ minkowskiForm (![u₁, u₂] i) (![u₁, u₂] j)) := by
      rw [isUnit_iff_isUnit_det, det_fin_two]
      simp only [of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, h11, h22,
        h12, minkowskiForm_symm u₂ u₁]
      norm_num
    exact finrank_minkowskiOrth_of_gram_isUnit ![u₁, u₂] hG
  obtain ⟨e, d, heW, hCe, heorth⟩ := exists_neg_orthonormal_eigenbasis hC hW_inv hW_neg hW_dim
  let data : MinkowskiCanonicalData := .conjugatePair μ.re μ.im (d 0) (d 1) hμim
  obtain ⟨X, hXu, hCX, hXM⟩ := exists_canonical_pair_of_column_basis data ![u₁, u₂, e 0, e 1]
    (fun j ↦ by
      fin_cases j
      · simpa [data, MinkowskiCanonicalData.jordan, blockDiag211, realConjugatePairBlock,
          Fin.sum_univ_four, u₁, u₂, sub_eq_add_neg] using hCu1
      · simpa [data, MinkowskiCanonicalData.jordan, blockDiag211, realConjugatePairBlock,
          Fin.sum_univ_four, u₁, u₂] using hCu2
      · simpa [data, MinkowskiCanonicalData.jordan, blockDiag211, realConjugatePairBlock,
          Fin.sum_univ_four] using hCe 0
      · simpa [data, MinkowskiCanonicalData.jordan, blockDiag211, realConjugatePairBlock,
          Fin.sum_univ_four] using hCe 1)
    (fun i j ↦ by
      have he00 : minkowskiForm u₁ (e 0) = 0 := heW 0 0
      have he01 : minkowskiForm u₂ (e 0) = 0 := heW 0 1
      have he10 : minkowskiForm u₁ (e 1) = 0 := heW 1 0
      have he11 : minkowskiForm u₂ (e 1) = 0 := heW 1 1
      fin_cases i <;> fin_cases j <;> simp [data, MinkowskiCanonicalData.metric,
        blockDiag211, sipMatrix, finReversePerm, h11, h22, h12, minkowskiForm_symm u₂ u₁,
        he00, he01, he10, he11, minkowskiForm_symm (e 0) u₁, minkowskiForm_symm (e 0) u₂,
        minkowskiForm_symm (e 1) u₁, minkowskiForm_symm (e 1) u₂, heorth])
  exact ⟨data, X, hXu, hCX, hXM⟩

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
  let W := minkowskiOrth ![u₀]
  have hW_inv : ∀ x ∈ W, C *ᵥ x ∈ W := fun x hx i ↦ by
    have hx0 : minkowskiForm u₀ x = 0 := hx 0
    fin_cases i
    change minkowskiForm u₀ (C *ᵥ x) = 0
    rw [← minkowskiForm_selfAdjoint hC, hCu₀, minkowskiForm_smul_left, hx0, mul_zero]
  have hW_neg : ∀ x ∈ W, x ≠ 0 → minkowskiForm x x < 0 := fun x hx hne ↦
    minkowskiForm_neg_of_orth_timelike (by linarith : 0 < minkowskiForm u₀ u₀) (hx 0) hne
  have hW_dim : Module.finrank ℝ W = 3 := by
    have hG : IsUnit (Matrix.of fun i j : Fin 1 ↦ minkowskiForm (![u₀] i) (![u₀] j)) := by
      rw [isUnit_iff_isUnit_det]; simp [h00]
    exact finrank_minkowskiOrth_of_gram_isUnit ![u₀] hG
  obtain ⟨e, d, heW, hCe, heorth⟩ := exists_neg_orthonormal_eigenbasis hC hW_inv hW_neg hW_dim
  let data : MinkowskiCanonicalData := .fourReal a (d 0) (d 1) (d 2)
  obtain ⟨X, hXu, hCX, hXM⟩ := exists_canonical_pair_of_column_basis data ![u₀, e 0, e 1, e 2]
    (fun j ↦ by
      fin_cases j
      · simpa [data, MinkowskiCanonicalData.jordan, Fin.sum_univ_four] using hCu₀
      · simpa [data, MinkowskiCanonicalData.jordan, Fin.sum_univ_four] using hCe 0
      · simpa [data, MinkowskiCanonicalData.jordan, Fin.sum_univ_four] using hCe 1
      · simpa [data, MinkowskiCanonicalData.jordan, Fin.sum_univ_four] using hCe 2)
    (fun i j ↦ by
      have he0 : minkowskiForm u₀ (e 0) = 0 := heW 0 0
      have he1 : minkowskiForm u₀ (e 1) = 0 := heW 1 0
      have he2 : minkowskiForm u₀ (e 2) = 0 := heW 2 0
      fin_cases i <;> fin_cases j <;> simp [data, MinkowskiCanonicalData.metric,
        minkowskiMetric, h00, he0, he1, he2, minkowskiForm_symm (e 0) u₀,
        minkowskiForm_symm (e 1) u₀, minkowskiForm_symm (e 2) u₀, heorth])
  exact ⟨data, X, hXu, hCX, hXM⟩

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

private theorem exists_minkowskiCanonicalPair_of_jordanThree_chain
    {C : Matrix (Fin 4) (Fin 4) ℝ} (hC : IsMinkowskiSelfAdjoint C)
    {a : ℝ} {v₀ v₁ v₂ : Fin 4 → ℝ}
    (hCv0 : C *ᵥ v₀ = a • v₀) (hCv1 : C *ᵥ v₁ = v₀ + a • v₁)
    (hCv2 : C *ᵥ v₂ = v₁ + a • v₂)
    (hg00 : minkowskiForm v₀ v₀ = 0) (hg01 : minkowskiForm v₀ v₁ = 0)
    (hg02 : minkowskiForm v₀ v₂ = -1) (hg11 : minkowskiForm v₁ v₁ = -1)
    (hg12 : minkowskiForm v₁ v₂ = 0) (hg22 : minkowskiForm v₂ v₂ = 0) :
    ∃ (data : MinkowskiCanonicalData) (X : Matrix (Fin 4) (Fin 4) ℝ),
      IsUnit X ∧ C = X⁻¹ * data.jordan * X ∧
      X * minkowskiMetric * X.transpose = data.metric := by
  let W := minkowskiOrth ![v₀, v₁, v₂]
  have hW_inv : ∀ w ∈ W, C *ᵥ w ∈ W := fun w hw i ↦ by
    have h0 : minkowskiForm v₀ w = 0 := hw 0
    have h1 : minkowskiForm v₁ w = 0 := hw 1
    have h2 : minkowskiForm v₂ w = 0 := hw 2
    fin_cases i
    · change minkowskiForm v₀ (C *ᵥ w) = 0
      rw [← minkowskiForm_selfAdjoint hC, hCv0, minkowskiForm_smul_left, h0, mul_zero]
    · change minkowskiForm v₁ (C *ᵥ w) = 0
      rw [← minkowskiForm_selfAdjoint hC, hCv1, minkowskiForm_add_left, minkowskiForm_smul_left,
        h0, h1]; ring
    · change minkowskiForm v₂ (C *ᵥ w) = 0
      rw [← minkowskiForm_selfAdjoint hC, hCv2, minkowskiForm_add_left, minkowskiForm_smul_left,
        h1, h2]; ring
  have hW_neg : ∀ w ∈ W, w ≠ 0 → minkowskiForm w w < 0 := fun w hw hne ↦ by
    have h0 : minkowskiForm v₀ w = 0 := hw 0
    have h2 : minkowskiForm v₂ w = 0 := hw 2
    have htl : 0 < minkowskiForm (v₀ - v₂) (v₀ - v₂) := by
      rw [minkowskiForm_sub_left v₀ v₂, minkowskiForm_sub_right v₀ v₀ v₂,
        minkowskiForm_sub_right v₂ v₀ v₂, minkowskiForm_symm v₂ v₀, hg00, hg02, hg22]; norm_num
    have horth : minkowskiForm (v₀ - v₂) w = 0 := by
      rw [minkowskiForm_sub_left v₀ v₂ w, h0, h2, sub_zero]
    exact minkowskiForm_neg_of_orth_timelike htl horth hne
  have hW_dim : Module.finrank ℝ W = 1 := by
    have hG : IsUnit (Matrix.of fun i j : Fin 3 ↦
        minkowskiForm (![v₀, v₁, v₂] i) (![v₀, v₁, v₂] j)) := by
      rw [isUnit_iff_isUnit_det, det_fin_three]
      simp only [of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hg00, hg01, hg02, hg11, hg12, hg22,
        minkowskiForm_symm v₁ v₀, minkowskiForm_symm v₂ v₀, minkowskiForm_symm v₂ v₁]
      norm_num
    exact finrank_minkowskiOrth_of_gram_isUnit ![v₀, v₁, v₂] hG
  obtain ⟨e, d, heW, hCe, heorth⟩ := exists_neg_orthonormal_eigenbasis hC hW_inv hW_neg hW_dim
  let data : MinkowskiCanonicalData := .realJordanThree a (d 0)
  obtain ⟨X, hXu, hCX, hXM⟩ := exists_canonical_pair_of_column_basis data ![v₀, v₁, v₂, e 0]
    (fun j ↦ by
      fin_cases j
      · simpa [data, MinkowskiCanonicalData.jordan, blockDiag31, realJordanBlock,
          Fin.sum_univ_four] using hCv0
      · simpa [data, MinkowskiCanonicalData.jordan, blockDiag31, realJordanBlock,
          Fin.sum_univ_four] using hCv1
      · simpa [data, MinkowskiCanonicalData.jordan, blockDiag31, realJordanBlock,
          Fin.sum_univ_four] using hCv2
      · simpa [data, MinkowskiCanonicalData.jordan, blockDiag31, realJordanBlock,
          Fin.sum_univ_four] using hCe 0)
    (fun i j ↦ by
      have he0 : minkowskiForm v₀ (e 0) = 0 := heW 0 0
      have he1 : minkowskiForm v₁ (e 0) = 0 := heW 0 1
      have he2 : minkowskiForm v₂ (e 0) = 0 := heW 0 2
      fin_cases i <;> fin_cases j <;> simp [data, MinkowskiCanonicalData.metric,
        blockDiag31, signedSipMatrix, sipMatrix, finReversePerm,
        hg00, hg01, hg02, hg11, hg12, hg22, minkowskiForm_symm v₁ v₀, minkowskiForm_symm v₂ v₀,
        minkowskiForm_symm v₂ v₁, he0, he1, he2, minkowskiForm_symm (e 0) v₀,
        minkowskiForm_symm (e 0) v₁, minkowskiForm_symm (e 0) v₂, heorth])
  exact ⟨data, X, hXu, hCX, hXM⟩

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
  let y : Fin 4 → ℝ := N *ᵥ x
  let z : Fin 4 → ℝ := N *ᵥ y
  have hz_eq : z = (N ^ 2) *ᵥ x := by simp [z, y, sq, mulVec_mulVec]
  have hz_ne : z ≠ 0 := by rwa [hz_eq]
  have hNz : N *ᵥ z = 0 := by simpa [z, y, pow_succ', mulVec_mulVec] using hx3
  have hzz : minkowskiForm z z = 0 := by
    rw [show z = N *ᵥ y from rfl, minkowskiForm_selfAdjoint hN, hNz, minkowskiForm_zero_right]
  have hyz : minkowskiForm y z = 0 := by
    rw [show y = N *ᵥ x from rfl, minkowskiForm_selfAdjoint hN, hNz, minkowskiForm_zero_right]
  have hxz : minkowskiForm x z = minkowskiForm y y := by
    rw [show z = N *ᵥ y from rfl, ← minkowskiForm_selfAdjoint hN]
  have hyz_li : ∀ α β : ℝ, α • y + β • z = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    have hNapp : N *ᵥ (α • y + β • z) = 0 := by rw [h, mulVec_zero]
    rw [mulVec_add, mulVec_smul, mulVec_smul, hNz, smul_zero, add_zero] at hNapp
    have hα : α = 0 := (smul_eq_zero.mp hNapp).resolve_right hz_ne
    rw [hα, zero_smul, zero_add] at h
    exact ⟨hα, (smul_eq_zero.mp h).resolve_right hz_ne⟩
  have hyy_neg := minkowskiForm_neg_of_orth_isotropic hzz hyz hyz_li
  let α : ℝ := -minkowskiForm y y
  have hα_pos : 0 < α := by linarith
  have hyy_eq : minkowskiForm y y = -α := by ring
  let c₁ : ℝ := minkowskiForm x y / (2 * α)
  let x₁ : Fin 4 → ℝ := x + c₁ • y
  have hx1z : minkowskiForm x₁ z = -α := by
    simp only [x₁, minkowskiForm_add_left, minkowskiForm_smul_left, hxz, hyz, hyy_eq]; ring
  have hx1_Nx1 : minkowskiForm x₁ (y + c₁ • z) = 0 := by
    rw [show x₁ = x + c₁ • y from rfl, minkowskiForm_add_left, minkowskiForm_add_right,
      minkowskiForm_add_right, minkowskiForm_smul_right, minkowskiForm_smul_left,
      minkowskiForm_smul_left, minkowskiForm_smul_right, hxz, hyz, hyy_eq]
    simp only [c₁]
    field_simp [hα_pos.ne']; ring
  let c₂ : ℝ := minkowskiForm x₁ x₁ / (2 * α)
  let x₂ : Fin 4 → ℝ := x₁ + c₂ • z
  have hx2x2 : minkowskiForm x₂ x₂ = 0 := by
    simp only [x₂, minkowskiForm_add_left, minkowskiForm_add_right, minkowskiForm_smul_left,
      minkowskiForm_smul_right, minkowskiForm_symm z x₁, hx1z, hzz, c₂]
    field_simp [hα_pos.ne']; ring
  have hx2z : minkowskiForm x₂ z = -α := by
    simp only [x₂, minkowskiForm_add_left, minkowskiForm_smul_left, hx1z, hzz]; ring
  have hx2_Nx2 : minkowskiForm x₂ (y + c₁ • z) = 0 := by
    rw [show x₂ = x₁ + c₂ • z from rfl, minkowskiForm_add_left, minkowskiForm_smul_left,
      hx1_Nx1, minkowskiForm_add_right, minkowskiForm_smul_right, minkowskiForm_symm z y,
      hyz, hzz]
    ring
  let s : ℝ := (Real.sqrt α)⁻¹
  have hs_sq : s ^ 2 * α = 1 := by
    have hsq := Real.sq_sqrt hα_pos.le
    have hne := (Real.sqrt_pos.mpr hα_pos).ne'
    simp only [s, inv_pow]; field_simp [hne]; linarith
  let v₂ : Fin 4 → ℝ := s • x₂
  let v₁ : Fin 4 → ℝ := N *ᵥ v₂
  let v₀ : Fin 4 → ℝ := N *ᵥ v₁
  have hv1_eq : v₁ = s • (y + c₁ • z) := by
    simp only [v₁, v₂, x₂, x₁, mulVec_smul, mulVec_add, hNz, smul_zero, add_zero, y, z]
  have hv0_eq : v₀ = s • z := by
    simp only [v₀, hv1_eq, mulVec_smul, mulVec_add, hNz, smul_zero, add_zero, z]
  have hNv0 : N *ᵥ v₀ = 0 := by rw [hv0_eq, mulVec_smul, hNz, smul_zero]
  have hCv0 : C *ᵥ v₀ = a • v₀ := by
    have : (C - a • 1) *ᵥ v₀ = 0 := hNv0
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at this; exact this
  have hCv1 : C *ᵥ v₁ = v₀ + a • v₁ := by
    have : (C - a • 1) *ᵥ v₁ = v₀ := rfl
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add] at this; exact this
  have hCv2 : C *ᵥ v₂ = v₁ + a • v₂ := by
    have : (C - a • 1) *ᵥ v₂ = v₁ := rfl
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add] at this; exact this
  have hg00 : minkowskiForm v₀ v₀ = 0 := by
    simp [hv0_eq, minkowskiForm_smul_left, minkowskiForm_smul_right, hzz]
  have hg01 : minkowskiForm v₀ v₁ = 0 := by
    simp [hv0_eq, hv1_eq, minkowskiForm_smul_left, minkowskiForm_smul_right,
      minkowskiForm_add_right, minkowskiForm_symm z y, hyz, hzz]
  have hg02 : minkowskiForm v₀ v₂ = -1 := by
    simp only [hv0_eq, v₂, minkowskiForm_smul_left, minkowskiForm_smul_right,
      minkowskiForm_symm z x₂, hx2z]
    linarith [hs_sq]
  have hg11 : minkowskiForm v₁ v₁ = -1 := by
    simp only [hv1_eq, minkowskiForm_smul_left, minkowskiForm_smul_right,
      minkowskiForm_add_left, minkowskiForm_add_right, minkowskiForm_symm z y, hyz, hzz]
    have : minkowskiForm y y = -α := by ring
    rw [this]; linarith [hs_sq]
  have hg12 : minkowskiForm v₁ v₂ = 0 := by
    simp only [hv1_eq, v₂, minkowskiForm_smul_right,
      minkowskiForm_symm _ x₂, hx2_Nx2, mul_zero]
  have hg22 : minkowskiForm v₂ v₂ = 0 := by
    simp [v₂, minkowskiForm_smul_left, minkowskiForm_smul_right, hx2x2]
  exact exists_minkowskiCanonicalPair_of_jordanThree_chain hC hCv0 hCv1 hCv2
    hg00 hg01 hg02 hg11 hg12 hg22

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
  let z : Fin 4 → ℝ := N *ᵥ y
  have hNz : N *ᵥ z = 0 := by simpa [z, sq, mulVec_mulVec] using hy2
  have hzz : minkowskiForm z z = 0 := by
    rw [show z = N *ᵥ y from rfl, minkowskiForm_selfAdjoint hN, hNz, minkowskiForm_zero_right]
  let β : ℝ := minkowskiForm y z
  have hβ_ne : β ≠ 0 := hbeta
  let y₁ : Fin 4 → ℝ := y - (minkowskiForm y y / (2 * β)) • z
  have hy1y1 : minkowskiForm y₁ y₁ = 0 := by
    simp only [y₁, minkowskiForm_sub_left, minkowskiForm_sub_right, minkowskiForm_smul_left,
      minkowskiForm_smul_right, minkowskiForm_symm z y, hzz]
    have hβ_eq : minkowskiForm y z = β := rfl
    rw [hβ_eq]
    field_simp [hβ_ne]; ring
  have hy1z : minkowskiForm y₁ z = β := by
    simp only [y₁, minkowskiForm_sub_left, minkowskiForm_smul_left, hzz, mul_zero, sub_zero]; rfl
  let ε : GLRSign := if 0 < β then .positive else .negative
  have hε_mul : ε.toReal * |β| = β := by
    by_cases hpos : 0 < β
    · simp [ε, hpos, abs_of_pos hpos]
    · have hneg : β < 0 := lt_of_le_of_ne (not_lt.mp hpos) hβ_ne
      simp [ε, hpos, abs_of_neg hneg]
  let s : ℝ := (Real.sqrt |β|)⁻¹
  have hs_sq : s ^ 2 * |β| = 1 := by
    have habs : 0 < |β| := abs_pos.mpr hβ_ne
    have hsq := Real.sq_sqrt habs.le
    have hne := (Real.sqrt_pos.mpr habs).ne'
    simp only [s, inv_pow]; field_simp [hne]; linarith
  let v₁ : Fin 4 → ℝ := s • y₁
  let v₀ : Fin 4 → ℝ := N *ᵥ v₁
  have hv0_eq : v₀ = s • z := by
    simp only [v₀, v₁, y₁, mulVec_smul, mulVec_sub, hNz, smul_zero, sub_zero, z]
  have hNv0 : N *ᵥ v₀ = 0 := by rw [hv0_eq, mulVec_smul, hNz, smul_zero]
  have hCv0 : C *ᵥ v₀ = a • v₀ := by
    have : (C - a • 1) *ᵥ v₀ = 0 := hNv0
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at this; exact this
  have hCv1 : C *ᵥ v₁ = v₀ + a • v₁ := by
    have : (C - a • 1) *ᵥ v₁ = v₀ := rfl
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add] at this; exact this
  have hg00 : minkowskiForm v₀ v₀ = 0 := by
    simp [hv0_eq, minkowskiForm_smul_left, minkowskiForm_smul_right, hzz]
  have hg11 : minkowskiForm v₁ v₁ = 0 := by
    simp [v₁, minkowskiForm_smul_left, minkowskiForm_smul_right, hy1y1]
  have hg01 : minkowskiForm v₀ v₁ = ε.toReal := by
    simp only [hv0_eq, v₁, minkowskiForm_smul_left, minkowskiForm_smul_right,
      minkowskiForm_symm z y₁, hy1z]
    calc s * (s * β) = s * (s * (ε.toReal * |β|)) := by rw [hε_mul]
      _ = (s ^ 2 * |β|) * ε.toReal := by ring
      _ = ε.toReal := by rw [hs_sq, one_mul]
  let W := minkowskiOrth ![v₀, v₁]
  have hW_inv : ∀ w ∈ W, C *ᵥ w ∈ W := fun w hw i ↦ by
    have h0 : minkowskiForm v₀ w = 0 := hw 0
    have h1 : minkowskiForm v₁ w = 0 := hw 1
    fin_cases i
    · change minkowskiForm v₀ (C *ᵥ w) = 0
      rw [← minkowskiForm_selfAdjoint hC, hCv0, minkowskiForm_smul_left, h0, mul_zero]
    · change minkowskiForm v₁ (C *ᵥ w) = 0
      rw [← minkowskiForm_selfAdjoint hC, hCv1, minkowskiForm_add_left, minkowskiForm_smul_left,
        h0, h1]; ring
  have hW_neg : ∀ w ∈ W, w ≠ 0 → minkowskiForm w w < 0 := fun w hw hne ↦ by
    have h0 : minkowskiForm v₀ w = 0 := hw 0
    have h1 : minkowskiForm v₁ w = 0 := hw 1
    have htl : 0 < minkowskiForm (v₀ + ε.toReal • v₁) (v₀ + ε.toReal • v₁) := by
      rw [minkowskiForm_add_left v₀ (ε.toReal • v₁),
        minkowskiForm_add_right v₀ v₀ (ε.toReal • v₁),
        minkowskiForm_add_right (ε.toReal • v₁) v₀ (ε.toReal • v₁),
        minkowskiForm_smul_right ε.toReal v₀ v₁,
        minkowskiForm_smul_left ε.toReal v₁ v₀,
        minkowskiForm_smul_left ε.toReal v₁ (ε.toReal • v₁),
        minkowskiForm_smul_right ε.toReal v₁ v₁,
        minkowskiForm_symm v₁ v₀, hg00, hg11, hg01]
      have hsq : ε.toReal ^ 2 = 1 := ε.toReal_sq
      linarith
    have horth : minkowskiForm (v₀ + ε.toReal • v₁) w = 0 := by
      rw [minkowskiForm_add_left v₀ (ε.toReal • v₁) w, minkowskiForm_smul_left, h0, h1]; ring
    exact minkowskiForm_neg_of_orth_timelike htl horth hne
  have hW_dim : Module.finrank ℝ W = 2 := by
    have hG : IsUnit (Matrix.of fun i j : Fin 2 ↦
        minkowskiForm (![v₀, v₁] i) (![v₀, v₁] j)) := by
      rw [isUnit_iff_isUnit_det, det_fin_two]
      simp only [of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        hg00, hg11, hg01, minkowskiForm_symm v₁ v₀, zero_mul, zero_sub]
      rw [show -(ε.toReal * ε.toReal) = -1 by linarith [ε.toReal_sq]]
      norm_num
    exact finrank_minkowskiOrth_of_gram_isUnit ![v₀, v₁] hG
  obtain ⟨e, d, heW, hCe, heorth⟩ := exists_neg_orthonormal_eigenbasis hC hW_inv hW_neg hW_dim
  let data : MinkowskiCanonicalData := .realJordanTwo ε a (d 0) (d 1)
  obtain ⟨X, hXu, hCX, hXM⟩ := exists_canonical_pair_of_column_basis data ![v₀, v₁, e 0, e 1]
    (fun j ↦ by
      fin_cases j
      · simpa [data, MinkowskiCanonicalData.jordan, blockDiag211, realJordanBlock,
          Fin.sum_univ_four] using hCv0
      · simpa [data, MinkowskiCanonicalData.jordan, blockDiag211, realJordanBlock,
          Fin.sum_univ_four] using hCv1
      · simpa [data, MinkowskiCanonicalData.jordan, blockDiag211, realJordanBlock,
          Fin.sum_univ_four] using hCe 0
      · simpa [data, MinkowskiCanonicalData.jordan, blockDiag211, realJordanBlock,
          Fin.sum_univ_four] using hCe 1)
    (fun i j ↦ by
      have he00 : minkowskiForm v₀ (e 0) = 0 := heW 0 0
      have he01 : minkowskiForm v₁ (e 0) = 0 := heW 0 1
      have he10 : minkowskiForm v₀ (e 1) = 0 := heW 1 0
      have he11 : minkowskiForm v₁ (e 1) = 0 := heW 1 1
      fin_cases i <;> fin_cases j <;> simp [data, MinkowskiCanonicalData.metric,
        blockDiag211, signedSipMatrix, sipMatrix, finReversePerm,
        hg00, hg11, hg01, minkowskiForm_symm v₁ v₀, he00, he01, he10, he11,
        minkowskiForm_symm (e 0) v₀, minkowskiForm_symm (e 0) v₁,
        minkowskiForm_symm (e 1) v₀, minkowskiForm_symm (e 1) v₁, heorth])
  exact ⟨data, X, hXu, hCX, hXM⟩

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
