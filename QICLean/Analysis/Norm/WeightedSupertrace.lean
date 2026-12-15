/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Norm.FrobeniusHilbert
import QICLean.Algebra.Matrix.MatrixTracePairing
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt

/-!
# Weighted superoperator trace bound

This file bounds the algebraic trace pairing of a linear map with a two-sided
matrix multiplier on the Hilbert space induced by a positive-definite weight.
The estimate is dimension-free apart from the exact weight factor
`(Matrix.trace ρ⁻¹).re`.

## Main result

* `Matrix.norm_trace_comp_two_sided_mul_le_weighted` bounds the operator trace of
  `F.comp (X ↦ Bᴴ * X * C)` by the weighted operator norm of `F` and the
  weighted norms of `B` and `C`.
-/

open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Matrix

attribute [local instance 1001]
  ContinuousLinearMap.toNormedAddCommGroup
  ContinuousLinearMap.toNormedSpace
  ContinuousLinearMap.toNormedRing
  ContinuousLinearMap.toNormedAlgebra

noncomputable section

private theorem frobenius_norm_eq_sqrt_sum_sq
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    ‖frobeniusEquivEuclidean m n A‖ = √(∑ i, ∑ j, ‖A i j‖ ^ (2 : ℕ)) := by
  rw [(frobeniusEquivEuclidean m n).norm_map, ← Real.sqrt_sq (norm_nonneg A),
    ← frobeniusNormSq, frobeniusNormSq_eq_sum_norm_sq]

private theorem frobenius_norm_inv_sqrt_sq
    {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    ‖frobeniusEquivEuclidean n n (CFC.sqrt ρ)⁻¹‖ ^ (2 : ℕ) = (Matrix.trace ρ⁻¹).re := by
  rw [(frobeniusEquivEuclidean n n).norm_map,
    ← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
    Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_cfc_sqrt,
    ← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg]

private theorem norm_trace_conjTranspose_mul_le_frobenius
    {m n : Type*} [Fintype m] [Fintype n] (P Q : Matrix m n ℂ) :
    ‖Matrix.trace (Pᴴ * Q)‖ ≤
      ‖frobeniusEquivEuclidean m n P‖ * ‖frobeniusEquivEuclidean m n Q‖ := by
  rw [← inner_frobeniusEquivEuclidean]
  exact norm_inner_le_norm _ _

private theorem frobeniusEquiv_norm_transpose
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    ‖frobeniusEquivEuclidean n m Aᵀ‖ = ‖frobeniusEquivEuclidean m n A‖ := by
  rw [(frobeniusEquivEuclidean n m).norm_map, (frobeniusEquivEuclidean m n).norm_map,
    frobenius_norm_transpose]

private noncomputable def weightedRightMulEquiv
    {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    Matrix n n ℂ ≃ₗ[ℂ] Matrix n n ℂ where
  toFun X := X * CFC.sqrt ρ
  invFun X := X * (CFC.sqrt ρ)⁻¹
  map_add' X Y := Matrix.add_mul X Y (CFC.sqrt ρ)
  map_smul' c X := by rw [Matrix.smul_mul]; rfl
  left_inv X := by
    change (X * CFC.sqrt ρ) * (CFC.sqrt ρ)⁻¹ = X
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hρ.isUnit_det_cfc_sqrt, Matrix.mul_one]
  right_inv X := by
    change (X * (CFC.sqrt ρ)⁻¹) * CFC.sqrt ρ = X
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hρ.isUnit_det_cfc_sqrt, Matrix.mul_one]

private def twoSidedTraceLeftFactor
    {D : ℕ} (P E : Matrix (Fin D) (Fin D) ℂ) (a d : Fin D) :
    Matrix (Fin D) (Fin D) ℂ :=
  fun i j ↦ P i a * E d j

private def twoSidedTraceRightFactor
    {D : ℕ} (P A : Matrix (Fin D) (Fin D) ℂ) (a d : Fin D) :
    Matrix (Fin D) (Fin D) ℂ :=
  fun i j ↦ A i a * star (P j d)

private theorem twoSided_apply_single_factorization
    {D : ℕ} (P A E : Matrix (Fin D) (Fin D) ℂ) (b c : Fin D) :
    (P * Aᴴ) * (Matrix.single b c 1 * (P * E)) =
      ∑ a, ∑ d, (star (A b a) * P c d) •
        twoSidedTraceLeftFactor P E a d := by
  classical
  ext i j
  have hcoord :
      (∑ d, (∑ a, P i a * star (A b a)) * (P c d * E d j)) =
        ∑ a, ∑ d, (star (A b a) * P c d) * (P i a * E d j) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    congr with a
    congr with d
    ring
  simpa [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ite_and, Finset.mul_sum,
    twoSidedTraceLeftFactor] using hcoord

private noncomputable def columnL2Norm
    {m n : Type*} [Fintype m] (A : Matrix m n ℂ) (j : n) : ℝ :=
  √(∑ i, ‖A i j‖ ^ (2 : ℕ))

private noncomputable def rowL2Norm
    {m n : Type*} [Fintype n] (A : Matrix m n ℂ) (i : m) : ℝ :=
  √(∑ j, ‖A i j‖ ^ (2 : ℕ))

private theorem frobenius_twoSidedTraceLeftFactor
    {D : ℕ} (P E : Matrix (Fin D) (Fin D) ℂ) (a d : Fin D) :
    ‖frobeniusEquivEuclidean (Fin D) (Fin D) (twoSidedTraceLeftFactor P E a d)‖ =
      columnL2Norm P a * rowL2Norm E d := by
  have hP : 0 ≤ ∑ i, ‖P i a‖ ^ (2 : ℕ) :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [frobenius_norm_eq_sqrt_sum_sq, columnL2Norm, rowL2Norm]
  have hmass :
      (∑ i, ∑ j, ‖twoSidedTraceLeftFactor P E a d i j‖ ^ (2 : ℕ)) =
        (∑ i, ‖P i a‖ ^ (2 : ℕ)) * ∑ j, ‖E d j‖ ^ (2 : ℕ) := by
    simp only [twoSidedTraceLeftFactor, norm_mul, mul_pow]
    simp_rw [← Finset.mul_sum]
    simp only [Finset.sum_mul]
  rw [hmass, Real.sqrt_mul hP]

private theorem frobenius_twoSidedTraceRightFactor
    {D : ℕ} (P A : Matrix (Fin D) (Fin D) ℂ) (a d : Fin D) :
    ‖frobeniusEquivEuclidean (Fin D) (Fin D) (twoSidedTraceRightFactor P A a d)‖ =
      columnL2Norm A a * columnL2Norm P d := by
  have hA : 0 ≤ ∑ i, ‖A i a‖ ^ (2 : ℕ) :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [frobenius_norm_eq_sqrt_sum_sq, columnL2Norm, columnL2Norm]
  have hmass :
      (∑ i, ∑ j, ‖twoSidedTraceRightFactor P A a d i j‖ ^ (2 : ℕ)) =
        (∑ i, ‖A i a‖ ^ (2 : ℕ)) * ∑ j, ‖P j d‖ ^ (2 : ℕ) := by
    simp only [twoSidedTraceRightFactor, norm_mul, norm_star, mul_pow]
    simp_rw [← Finset.mul_sum]
    simp only [Finset.sum_mul]
  rw [hmass, Real.sqrt_mul hA]

private theorem sum_mul_le_sqrt_sum_sq_mul_sqrt_sum_sq
    {ι : Type*} [Fintype ι] (f g : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∑ i, f i * g i ≤ √(∑ i, f i ^ (2 : ℕ)) * √(∑ i, g i ^ (2 : ℕ)) := by
  let S := ∑ i, f i * g i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hf i) (hg i)
  have hf2 : 0 ≤ ∑ i, f i ^ (2 : ℕ) :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg2 : 0 ≤ ∑ i, g i ^ (2 : ℕ) :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [← sq_le_sq₀ hS
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), mul_pow,
    Real.sq_sqrt hf2, Real.sq_sqrt hg2]
  simpa only [S, Finset.mem_univ, ↓reduceIte] using h

private theorem sum_columnL2Norm_mul_columnL2Norm_le
    {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    ∑ j, columnL2Norm A j * columnL2Norm B j ≤
      ‖frobeniusEquivEuclidean m n A‖ * ‖frobeniusEquivEuclidean m n B‖ := by
  have h := sum_mul_le_sqrt_sum_sq_mul_sqrt_sum_sq
    (fun j ↦ columnL2Norm A j) (fun j ↦ columnL2Norm B j)
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
  have hA : ∀ j, 0 ≤ ∑ i, ‖A i j‖ ^ (2 : ℕ) := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : ∀ j, 0 ≤ ∑ i, ‖B i j‖ ^ (2 : ℕ) := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hAsq : ∑ j, columnL2Norm A j ^ (2 : ℕ) =
      ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℕ) := by
    calc
      (∑ j, columnL2Norm A j ^ (2 : ℕ)) =
          ∑ j, ∑ i, ‖A i j‖ ^ (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        exact Real.sq_sqrt (hA j)
      _ = ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℕ) := Finset.sum_comm
  have hBsq : ∑ j, columnL2Norm B j ^ (2 : ℕ) =
      ∑ i, ∑ j, ‖B i j‖ ^ (2 : ℕ) := by
    calc
      (∑ j, columnL2Norm B j ^ (2 : ℕ)) =
          ∑ j, ∑ i, ‖B i j‖ ^ (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        exact Real.sq_sqrt (hB j)
      _ = ∑ i, ∑ j, ‖B i j‖ ^ (2 : ℕ) := Finset.sum_comm
  rw [hAsq, hBsq, ← frobenius_norm_eq_sqrt_sum_sq, ← frobenius_norm_eq_sqrt_sum_sq] at h
  exact h

private theorem sum_rowL2Norm_mul_columnL2Norm_le
    {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    ∑ i, rowL2Norm A i * columnL2Norm B i ≤
      ‖frobeniusEquivEuclidean n n A‖ * ‖frobeniusEquivEuclidean n n B‖ := by
  rw [← frobeniusEquiv_norm_transpose A]
  simpa only [rowL2Norm, columnL2Norm, Matrix.transpose_apply] using
    sum_columnL2Norm_mul_columnL2Norm_le Aᵀ B

private theorem trace_comp_twoSided_factorization
    {D : ℕ} (F : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (P A E : Matrix (Fin D) (Fin D) ℂ) :
    LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
        (F.comp ((LinearMap.mulLeft ℂ (P * Aᴴ)).comp
          (LinearMap.mulRight ℂ (P * E)))) =
      ∑ a, ∑ d, Matrix.trace
        ((twoSidedTraceRightFactor P A a d)ᴴ *
          F (twoSidedTraceLeftFactor P E a d)) := by
  classical
  rw [linearMap_trace_eq_sum_apply_single]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  simp_rw [twoSided_apply_single_factorization, map_sum, map_smul,
    Matrix.sum_apply, Matrix.smul_apply]
  simp only [smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, twoSidedTraceRightFactor, star_mul, star_star]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

private theorem weightedRightMulEquiv_conj_twoSidedMul
    {D : ℕ} (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (B C : Matrix (Fin D) (Fin D) ℂ) :
    let s := CFC.sqrt ρ
    let P := s⁻¹
    let A := B * s
    let E := C * s
    (weightedRightMulEquiv ρ hρ).conj
        ((LinearMap.mulLeft ℂ Bᴴ).comp (LinearMap.mulRight ℂ C)) =
      (LinearMap.mulLeft ℂ (P * Aᴴ)).comp (LinearMap.mulRight ℂ (P * E)) := by
  dsimp only
  apply LinearMap.ext
  intro X
  change (Bᴴ * (X * (CFC.sqrt ρ)⁻¹ * C)) * CFC.sqrt ρ =
    ((CFC.sqrt ρ)⁻¹ * (B * CFC.sqrt ρ)ᴴ) *
      (X * ((CFC.sqrt ρ)⁻¹ * (C * CFC.sqrt ρ)))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_cfc_sqrt,
    ← Matrix.mul_assoc (CFC.sqrt ρ)⁻¹ (CFC.sqrt ρ) Bᴴ,
    Matrix.nonsing_inv_mul _ hρ.isUnit_det_cfc_sqrt, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

private theorem norm_trace_comp_twoSided_le
    {D : ℕ} (F : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (P A E : Matrix (Fin D) (Fin D) ℂ) (K : ℝ)
    (hK : 0 ≤ K)
    (hF : ∀ X, ‖frobeniusEquivEuclidean (Fin D) (Fin D) (F X)‖ ≤
      K * ‖frobeniusEquivEuclidean (Fin D) (Fin D) X‖) :
    ‖LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
        (F.comp ((LinearMap.mulLeft ℂ (P * Aᴴ)).comp
          (LinearMap.mulRight ℂ (P * E))))‖ ≤
      K * (‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖ *
            ‖frobeniusEquivEuclidean (Fin D) (Fin D) A‖) *
        (‖frobeniusEquivEuclidean (Fin D) (Fin D) E‖ *
          ‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖) := by
  rw [trace_comp_twoSided_factorization]
  calc
    ‖∑ a, ∑ d, Matrix.trace
        ((twoSidedTraceRightFactor P A a d)ᴴ *
          F (twoSidedTraceLeftFactor P E a d))‖ ≤
        ∑ a, ∑ d, ‖Matrix.trace
          ((twoSidedTraceRightFactor P A a d)ᴴ *
            F (twoSidedTraceLeftFactor P E a d))‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ a, ∑ d, K *
        (columnL2Norm P a * columnL2Norm A a) *
          (rowL2Norm E d * columnL2Norm P d) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro d _
      calc
        ‖Matrix.trace ((twoSidedTraceRightFactor P A a d)ᴴ *
            F (twoSidedTraceLeftFactor P E a d))‖ ≤
            ‖frobeniusEquivEuclidean (Fin D) (Fin D)
                (twoSidedTraceRightFactor P A a d)‖ *
              ‖frobeniusEquivEuclidean (Fin D) (Fin D)
                (F (twoSidedTraceLeftFactor P E a d))‖ :=
          norm_trace_conjTranspose_mul_le_frobenius _ _
        _ ≤ ‖frobeniusEquivEuclidean (Fin D) (Fin D)
              (twoSidedTraceRightFactor P A a d)‖ *
            (K * ‖frobeniusEquivEuclidean (Fin D) (Fin D)
              (twoSidedTraceLeftFactor P E a d)‖) :=
          mul_le_mul_of_nonneg_left (hF _) (norm_nonneg _)
        _ = K * (columnL2Norm P a * columnL2Norm A a) *
            (rowL2Norm E d * columnL2Norm P d) := by
          rw [frobenius_twoSidedTraceRightFactor,
            frobenius_twoSidedTraceLeftFactor]
          ring
    _ = K * (∑ a, columnL2Norm P a * columnL2Norm A a) *
        ∑ d, rowL2Norm E d * columnL2Norm P d := by
      symm
      calc
        K * (∑ a, columnL2Norm P a * columnL2Norm A a) *
            (∑ d, rowL2Norm E d * columnL2Norm P d) =
            (∑ a, columnL2Norm P a * columnL2Norm A a) *
              (K * ∑ d, rowL2Norm E d * columnL2Norm P d) := by ring
        _ = ∑ a, (columnL2Norm P a * columnL2Norm A a) *
              (K * ∑ d, rowL2Norm E d * columnL2Norm P d) :=
          Finset.sum_mul _ _ _
        _ = ∑ a, ∑ d, K *
            (columnL2Norm P a * columnL2Norm A a) *
              (rowL2Norm E d * columnL2Norm P d) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          ring
    _ ≤ K * (‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖ *
          ‖frobeniusEquivEuclidean (Fin D) (Fin D) A‖) *
        (‖frobeniusEquivEuclidean (Fin D) (Fin D) E‖ *
          ‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖) := by
      have hleft := sum_columnL2Norm_mul_columnL2Norm_le P A
      have hright := sum_rowL2Norm_mul_columnL2Norm_le E P
      have hright_nonneg : 0 ≤ ∑ d, rowL2Norm E d * columnL2Norm P d :=
        Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      calc
        K * (∑ a, columnL2Norm P a * columnL2Norm A a) *
            (∑ d, rowL2Norm E d * columnL2Norm P d) ≤
            K * (‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖ *
              ‖frobeniusEquivEuclidean (Fin D) (Fin D) A‖) *
              (∑ d, rowL2Norm E d * columnL2Norm P d) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hleft hK) hright_nonneg
        _ ≤ K * (‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖ *
              ‖frobeniusEquivEuclidean (Fin D) (Fin D) A‖) *
            (‖frobeniusEquivEuclidean (Fin D) (Fin D) E‖ *
              ‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖) :=
          mul_le_mul_of_nonneg_left hright
            (mul_nonneg hK (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

end

/-- The algebraic trace pairing of a linear map with the two-sided multiplier
`X ↦ Bᴴ * X * C` is bounded by its operator norm for the `ρ`-weighted
Hilbert--Schmidt structure.  The weight loss is exactly
`(Matrix.trace ρ⁻¹).re`; in particular, no dimension-dependent factor occurs. -/
theorem norm_trace_comp_two_sided_mul_le_weighted
    {D : ℕ} (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (F : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (B C : Matrix (Fin D) (Fin D) ℂ) :
    weighted_matrix_norm_instances (Fin D) ρ hρ in
    ‖LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
        (F.comp ((LinearMap.mulLeft ℂ Bᴴ).comp (LinearMap.mulRight ℂ C)))‖ ≤
      (Matrix.trace ρ⁻¹).re *
        ‖(Module.End.toContinuousLinearMap (𝕜 := ℂ)
          (Matrix (Fin D) (Fin D) ℂ)) F‖ * ‖B‖ * ‖C‖ := by
  weighted_matrix_norm_instances (Fin D) ρ hρ
  let Φ := Module.End.toContinuousLinearMap (𝕜 := ℂ)
    (Matrix (Fin D) (Fin D) ℂ)
  let s := CFC.sqrt ρ
  let P := s⁻¹
  let A := B * s
  let E := C * s
  let e := weightedRightMulEquiv ρ hρ
  let G := e.conj F
  let K := ‖Φ F‖
  have hK : 0 ≤ K := norm_nonneg _
  have hnorm_eq : ∀ X : Matrix (Fin D) (Fin D) ℂ,
      ‖frobeniusEquivEuclidean (Fin D) (Fin D) (X * s)‖ = ‖X‖ :=
    fun X ↦ (rhoWeightedEquivEuclidean ρ hρ).norm_map X
  have hG : ∀ X, ‖frobeniusEquivEuclidean (Fin D) (Fin D) (G X)‖ ≤
      K * ‖frobeniusEquivEuclidean (Fin D) (Fin D) X‖ := by
    intro X
    have hop := (Φ F).le_opNorm (e.symm X)
    have hinv : (e.symm X) * s = X := by
      change (X * s⁻¹) * s = X
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hρ.isUnit_det_cfc_sqrt,
        Matrix.mul_one]
    calc
      ‖frobeniusEquivEuclidean (Fin D) (Fin D) (G X)‖ = ‖F (e.symm X)‖ :=
        hnorm_eq (F (e.symm X))
      _ ≤ K * ‖e.symm X‖ := hop
      _ = K * ‖frobeniusEquivEuclidean (Fin D) (Fin D) X‖ := by
        rw [← hnorm_eq (e.symm X), hinv]
  have htrace :
      LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
          (F.comp ((LinearMap.mulLeft ℂ Bᴴ).comp (LinearMap.mulRight ℂ C))) =
        LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
          (G.comp ((LinearMap.mulLeft ℂ (P * Aᴴ)).comp
            (LinearMap.mulRight ℂ (P * E)))) := by
    rw [← weightedRightMulEquiv_conj_twoSidedMul ρ hρ B C]
    have hcomp :
        G.comp (e.conj ((LinearMap.mulLeft ℂ Bᴴ).comp
          (LinearMap.mulRight ℂ C))) =
          e.conj (F.comp ((LinearMap.mulLeft ℂ Bᴴ).comp
            (LinearMap.mulRight ℂ C))) := by
      apply LinearMap.ext
      intro X
      change e (F (e.symm (e (((LinearMap.mulLeft ℂ Bᴴ).comp
        (LinearMap.mulRight ℂ C)) (e.symm X))))) =
          e (F (((LinearMap.mulLeft ℂ Bᴴ).comp
            (LinearMap.mulRight ℂ C)) (e.symm X)))
      rw [e.symm_apply_apply]
    rw [hcomp, LinearMap.trace_conj']
  rw [htrace]
  have hbound := norm_trace_comp_twoSided_le G P A E K hK hG
  calc
    ‖LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
        (G.comp ((LinearMap.mulLeft ℂ (P * Aᴴ)).comp
          (LinearMap.mulRight ℂ (P * E))))‖ ≤
        K * (‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖ *
              ‖frobeniusEquivEuclidean (Fin D) (Fin D) A‖) *
          (‖frobeniusEquivEuclidean (Fin D) (Fin D) E‖ *
            ‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖) := hbound
    _ = (Matrix.trace ρ⁻¹).re * K * ‖B‖ * ‖C‖ := by
      have hA : ‖frobeniusEquivEuclidean (Fin D) (Fin D) A‖ = ‖B‖ := hnorm_eq B
      have hE : ‖frobeniusEquivEuclidean (Fin D) (Fin D) E‖ = ‖C‖ := hnorm_eq C
      have hP : ‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖ ^ (2 : ℕ) =
          (Matrix.trace ρ⁻¹).re := frobenius_norm_inv_sqrt_sq ρ hρ
      rw [hA, hE]
      calc
        K * (‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖ * ‖B‖) *
            (‖C‖ * ‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖) =
            K * ‖B‖ * ‖C‖ *
              ‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖ ^ (2 : ℕ) := by ring
        _ = K * ‖B‖ * ‖C‖ * (Matrix.trace ρ⁻¹).re := by rw [hP]
        _ = (Matrix.trace ρ⁻¹).re * K * ‖B‖ * ‖C‖ := by ring

end Matrix
