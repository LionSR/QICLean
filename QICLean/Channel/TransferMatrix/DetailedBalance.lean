/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Jordan.ConditionNumber
public import QICLean.Channel.TransferMatrix.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import QICLean.Channel.TransferMatrix.SelfDual
import Aesop.Main

/-!
# Detailed balance and transfer matrices

This file proves Wolf's detailed-balance bounds on the infimum-defined
Jordan condition number, through square-root conjugation and unitary
diagonalization. It also verifies the sandwich representation and fixed point.

## Main results

* `transferMatrix_detailedBalance`: Eq. (8.110) becomes
  `Σ̂ T̂ᴴ = T̂ Σ̂` in the transfer-matrix representation.
* `transferMatrix_sigmaSandwich_eq_kronecker_and_posDef`: the matrix
  representation of `X ↦ sqrt(sigma) X sqrt(sigma)` is the positive-definite
  Kronecker product used by Wolf.
* `Matrix.PosDef.inv_sqrt_mul_mul_sqrt_isHermitian_of_detailedBalance`: conjugating
  by the positive square root in the detailed-balance identity gives a
  Hermitian matrix.
* `Matrix.PosDef.exists_sqrt_mul_unitary_diagonalization_of_detailedBalance`:
  Wolf's resulting diagonalizing similarity is `S¹/² U`, and its condition
  factor is `sqrt (‖S‖ ‖S⁻¹‖)`.

* `jordanConditionNumber_transferMatrix_le_of_detailedBalance`: the actual
  Jordan-condition infimum is at most `sqrt (‖Σ̂‖ ‖Σ̂⁻¹‖)`.
* `jordanConditionNumber_transferMatrix_le_of_sigmaSandwich`: for the
  square-root sandwich it is at most `sqrt (‖sigma‖ ‖sigma⁻¹‖)`.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 8,
  Proposition “Jordan condition number and detailed balance”][Wolf2012Quantum]
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {D : ℕ}

/-- Wolf Eq. (8.110) in the transfer-matrix representation:
`Σ ∘ T* = T ∘ Σ` implies `Σ̂ T̂† = T̂ Σ̂`.

The Hermiticity-preserving hypothesis is exactly the hypothesis used to
identify the transfer matrix of `T*` with `T̂†`.

Source: Wolf (2012), Chapter 8, Eq. (8.110) and lines 1288--1290 of
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`. -/
theorem transferMatrix_detailedBalance
    (T Sigma : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hT : ∀ X, T Xᴴ = (T X)ᴴ)
    (hdb : Sigma.comp (Matrix.traceAdjointMap T) = T.comp Sigma) :
    transferMatrix Sigma * (transferMatrix T)ᴴ =
      transferMatrix T * transferMatrix Sigma := by
  rw [transferMatrix_conjTranspose_eq_traceAdjointMap T hT,
    ← transferMatrix_comp, ← transferMatrix_comp, hdb]

/-- For positive-definite `sigma`, the transfer matrix of
`Sigma(X) = sqrt(sigma) X sqrt(sigma)` is
`conj(sqrt(sigma)) ⊗ sqrt(sigma)` and is positive definite.

This verifies the Kronecker/matrix-representation identity used in Wolf's
specialization rather than treating it as definitional.

Source: Wolf (2012), Chapter 8, proof of the proposition “Jordan condition
number and detailed balance”, lines 1291--1292 of
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`. -/
theorem transferMatrix_sigmaSandwich_eq_kronecker_and_posDef
    (sigma : Matrix (Fin D) (Fin D) ℂ) (hsigma : sigma.PosDef) :
    transferMatrix (singleKrausMap (CFC.sqrt sigma)) =
        (CFC.sqrt sigma).map (starRingEnd ℂ) ⊗ₖ CFC.sqrt sigma ∧
      (transferMatrix (singleKrausMap (CFC.sqrt sigma))).PosDef := by
  let R := CFC.sqrt sigma
  have hRpsd : R.PosSemidef := by
    simpa [R] using Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg sigma)
  have hRdet : IsUnit R.det := by
    simpa [R] using hsigma.isUnit_det_cfc_sqrt
  have hRpd : R.PosDef :=
    hRpsd.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det R).2 hRdet)
  have hRmap : R.map (starRingEnd ℂ) = R.transpose := by
    ext i j
    have hij := congr_fun (congr_fun (Matrix.conjTranspose_cfc_sqrt sigma) j) i
    simpa [R, Matrix.conjTranspose_apply] using hij
  have hrep := transferMatrix_unitaryConj R
  refine ⟨by simpa [R] using hrep, ?_⟩
  rw [hrep, hRmap]
  exact hRpd.transpose.kronecker hRpd

/-- Wolf's fixed-point observation in the `Sigma(X) = sqrt(sigma) X sqrt(sigma)`
specialization.  Detailed balance and `T*(1) = 1` imply `T(sigma) = sigma`.

Source: Wolf (2012), Chapter 8, proposition “Jordan condition number and
detailed balance”, lines 1283--1285 of
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`. -/
theorem fixedPoint_of_detailedBalance_sigmaSandwich
    (T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (sigma : Matrix (Fin D) (Fin D) ℂ) (hsigma : sigma.PosDef)
    (hTstar : Matrix.traceAdjointMap T 1 = 1)
    (hdb :
      (singleKrausMap (CFC.sqrt sigma)).comp (Matrix.traceAdjointMap T) =
        T.comp (singleKrausMap (CFC.sqrt sigma))) :
    T sigma = sigma := by
  have hsqrt : CFC.sqrt sigma * CFC.sqrt sigma = sigma :=
    CFC.sqrt_mul_sqrt_self sigma
  calc
    T sigma = T (CFC.sqrt sigma * CFC.sqrt sigma) := by rw [hsqrt]
    _ = T (singleKrausMap (CFC.sqrt sigma) 1) := by
      rw [singleKrausMap_apply, Matrix.mul_one, Matrix.conjTranspose_cfc_sqrt]
    _ = singleKrausMap (CFC.sqrt sigma) (Matrix.traceAdjointMap T 1) := by
      exact (LinearMap.congr_fun hdb 1).symm
    _ = singleKrausMap (CFC.sqrt sigma) 1 := by rw [hTstar]
    _ = CFC.sqrt sigma * CFC.sqrt sigma := by
      rw [singleKrausMap_apply, Matrix.mul_one, Matrix.conjTranspose_cfc_sqrt]
    _ = sigma := hsqrt

namespace Matrix

/-- The square-root similarity in Wolf's detailed-balance argument is
Hermitian.  If `S > 0` and `S A† = A S`, then
`S⁻¹/² A S¹/²` is Hermitian.

Source: Wolf (2012), Chapter 8, proof of the proposition “Jordan condition
number and detailed balance”, lines 1288--1291 of
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`. -/
theorem PosDef.inv_sqrt_mul_mul_sqrt_isHermitian_of_detailedBalance
    {n : Type*} [Fintype n] [DecidableEq n]
    {S A : Matrix n n ℂ} (hS : S.PosDef) (hdb : S * Aᴴ = A * S) :
    ((CFC.sqrt S)⁻¹ * A * CFC.sqrt S).IsHermitian := by
  let R := CFC.sqrt S
  have hRstar : Rᴴ = R := by
    simpa [R] using Matrix.conjTranspose_cfc_sqrt S
  have hRdet : IsUnit R.det := by
    simpa [R] using hS.isUnit_det_cfc_sqrt
  have hRinvstar : (R⁻¹)ᴴ = R⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hRstar]
  have hRinv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hRdet
  have hRmul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hRdet
  have hRR : R * R = S := by
    simpa [R] using CFC.sqrt_mul_sqrt_self S
  have hcore : R * Aᴴ * R⁻¹ = R⁻¹ * A * R := by
    calc
      R * Aᴴ * R⁻¹ = R⁻¹ * (R * R) * Aᴴ * R⁻¹ := by
        rw [← Matrix.mul_assoc, hRinv_mul, Matrix.one_mul]
      _ = R⁻¹ * S * Aᴴ * R⁻¹ := by rw [hRR]
      _ = R⁻¹ * (S * Aᴴ) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * (A * S) * R⁻¹ := by rw [hdb]
      _ = R⁻¹ * A * S * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * A * R := by
        rw [← hRR]
        simp only [Matrix.mul_assoc, hRmul_inv, Matrix.mul_one]
  change ((R⁻¹ * A * R)ᴴ = R⁻¹ * A * R)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRstar, hRinvstar]
  simpa only [Matrix.mul_assoc] using hcore

/-- Wolf's explicit diagonalizing similarity in the detailed-balance proof.
If `S > 0` and `S A† = A S`, there is a unitary `U` such that the change of
basis `S¹/² U` diagonalizes `A`.  Its inverse is `U† S⁻¹/²`, and its
condition factor is exactly `sqrt (‖S‖ ‖S⁻¹‖)`.

This is the chosen-basis statement used in Wolf's proof.  It does not define
or replace Wolf's Jordan condition number `κ_T`, which is an infimum over
Jordan changes of basis; the comparison with that infimum is proved below in
`PosDef.jordanConditionNumber_le_of_detailedBalance`.

Source: Wolf (2012), Chapter 8, proof of the proposition “Jordan condition
number and detailed balance”, lines 1288--1292 of
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`. -/
theorem PosDef.exists_sqrt_mul_unitary_diagonalization_of_detailedBalance
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {S A : Matrix n n ℂ} (hS : S.PosDef) (hdb : S * Aᴴ = A * S) :
    ∃ (U : unitary (Matrix n n ℂ)) (d : n → ℝ),
      A = (CFC.sqrt S * (U : Matrix n n ℂ)) *
          diagonal (fun i ↦ (d i : ℂ)) *
          ((star U : Matrix n n ℂ) * (CFC.sqrt S)⁻¹) ∧
      (CFC.sqrt S * (U : Matrix n n ℂ)) *
          ((star U : Matrix n n ℂ) * (CFC.sqrt S)⁻¹) = 1 ∧
      ((star U : Matrix n n ℂ) * (CFC.sqrt S)⁻¹) *
          (CFC.sqrt S * (U : Matrix n n ℂ)) = 1 ∧
      ‖CFC.sqrt S * (U : Matrix n n ℂ)‖ *
          ‖(star U : Matrix n n ℂ) * (CFC.sqrt S)⁻¹‖ =
        Real.sqrt (‖S‖ * ‖S⁻¹‖) := by
  let R := CFC.sqrt S
  let B := R⁻¹ * A * R
  have hB : B.IsHermitian := by
    simpa [B, R] using
      hS.inv_sqrt_mul_mul_sqrt_isHermitian_of_detailedBalance hdb
  let U := hB.eigenvectorUnitary
  let d := hB.eigenvalues
  have hRdet : IsUnit R.det := by
    simpa [R] using hS.isUnit_det_cfc_sqrt
  have hRinv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hRdet
  have hRmul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hRdet
  have hUstar_mul : (star U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hUmul_star : (U : Matrix n n ℂ) * (star U : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self U
  have hBspec :
      B = (U : Matrix n n ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
        (star U : Matrix n n ℂ) := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hB.spectral_theorem
  refine ⟨U, d, ?_, ?_, ?_, ?_⟩
  · calc
      A = (R * R⁻¹) * A * (R * R⁻¹) := by
        rw [hRmul_inv, Matrix.one_mul, Matrix.mul_one]
      _ = R * B * R⁻¹ := by
        change (R * R⁻¹) * A * (R * R⁻¹) =
          R * (R⁻¹ * A * R) * R⁻¹
        simp only [Matrix.mul_assoc]
      _ = R * ((U : Matrix n n ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
          (star U : Matrix n n ℂ)) * R⁻¹ := by rw [hBspec]
      _ = (R * (U : Matrix n n ℂ)) * diagonal (fun i ↦ (d i : ℂ)) *
          ((star U : Matrix n n ℂ) * R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt S * (U : Matrix n n ℂ)) *
          diagonal (fun i ↦ (d i : ℂ)) *
          ((star U : Matrix n n ℂ) * (CFC.sqrt S)⁻¹) := by rfl
  · calc
      (CFC.sqrt S * (U : Matrix n n ℂ)) *
          ((star U : Matrix n n ℂ) * (CFC.sqrt S)⁻¹) =
          R * ((U : Matrix n n ℂ) * (star U : Matrix n n ℂ)) * R⁻¹ := by
            simp only [R, Matrix.mul_assoc]
      _ = 1 := by rw [hUmul_star, Matrix.mul_one, hRmul_inv]
  · calc
      ((star U : Matrix n n ℂ) * (CFC.sqrt S)⁻¹) *
          (CFC.sqrt S * (U : Matrix n n ℂ)) =
          (star U : Matrix n n ℂ) * (R⁻¹ * R) * (U : Matrix n n ℂ) := by
            simp only [R, Matrix.mul_assoc]
      _ = 1 := by rw [hRinv_mul, Matrix.mul_one, hUstar_mul]
  · have hRinv_sqrt : R⁻¹ = CFC.sqrt S⁻¹ := by
      simpa [R, Matrix.nonsing_inv_eq_ringInverse] using
        (CFC.sqrt_ringInverse (a := S)).symm
    have hSinv_nonneg : 0 ≤ S⁻¹ := by
      rw [Matrix.nonsing_inv_eq_ringInverse]
      exact hS.isStrictlyPositive.ringInverse.nonneg
    have hnormQ :
        ‖star (U : Matrix n n ℂ) * R⁻¹‖ = ‖R⁻¹‖ := by
      rw [← Unitary.coe_star]
      exact CStarRing.norm_coe_unitary_mul (star U) R⁻¹
    change ‖R * (U : Matrix n n ℂ)‖ *
        ‖(star U : Matrix n n ℂ) * R⁻¹‖ = Real.sqrt (‖S‖ * ‖S⁻¹‖)
    rw [CStarRing.norm_mul_coe_unitary R U,
      hnormQ, hRinv_sqrt,
      CFC.norm_sqrt S hS.posSemidef.nonneg,
      CFC.norm_sqrt S⁻¹ hSinv_nonneg]
    exact (Real.sqrt_mul (norm_nonneg S) ‖S⁻¹‖).symm

/-- Wolf's detailed-balance bound on the actual Jordan-condition infimum,
without any attainment assumption. Source: Chapter 8, Proposition 8.5,
lines 1276--1292 of `Notes/WolfNoteTexSource/ch08_distance_measures.tex`. -/
theorem PosDef.jordanConditionNumber_le_of_detailedBalance
    {n : Type*} [Fintype n] [DecidableEq n]
    {S A : Matrix n n ℂ} (hS : S.PosDef) (hdb : S * Aᴴ = A * S) :
    jordanConditionNumber A ≤ Real.sqrt (‖S‖ * ‖S⁻¹‖) := by
  cases isEmpty_or_nonempty n with
  | inl h =>
    rw [jordanConditionNumber_of_isEmpty]
    exact Real.sqrt_nonneg _
  | inr h =>
    obtain ⟨U, d, hA, hPQ, hQP, hnorm⟩ :=
      hS.exists_sqrt_mul_unitary_diagonalization_of_detailedBalance hdb
    exact (jordanConditionNumber_le A _ _ _ hPQ hQP
      (isJordanMatrix_diagonal _) hA).trans_eq hnorm

end Matrix

/-- Wolf Proposition 8.5 under precisely Hermiticity preservation and
positive-definite detailed balance; complete positivity is not required.
Source: Chapter 8, lines 1276--1292. -/
theorem jordanConditionNumber_transferMatrix_le_of_detailedBalance
    (T Sigma : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hT : ∀ X, T Xᴴ = (T X)ᴴ) (hSigma : (transferMatrix Sigma).PosDef)
    (hdb : Sigma.comp (Matrix.traceAdjointMap T) = T.comp Sigma) :
    Matrix.jordanConditionNumber (transferMatrix T) ≤
      Real.sqrt (‖transferMatrix Sigma‖ * ‖(transferMatrix Sigma)⁻¹‖) :=
  hSigma.jordanConditionNumber_le_of_detailedBalance
    (transferMatrix_detailedBalance T Sigma hT hdb)

/-- The condition factor of the verified sandwich representation is bounded
by that of the positive-definite state. This uses the Kronecker identity,
not a definitional identification of the two matrices.
Source: Wolf Proposition 8.5, lines 1291--1292. -/
theorem conditionFactor_transferMatrix_sigmaSandwich_le
    (sigma : Matrix (Fin D) (Fin D) ℂ) (hsigma : sigma.PosDef) :
    ‖transferMatrix (singleKrausMap (CFC.sqrt sigma))‖ *
        ‖(transferMatrix (singleKrausMap (CFC.sqrt sigma)))⁻¹‖ ≤
      ‖sigma‖ * ‖sigma⁻¹‖ := by
  by_cases hD : D = 0
  · subst D
    have ht : transferMatrix (singleKrausMap (CFC.sqrt sigma)) = 0 := Subsingleton.elim _ _
    have hs : sigma = 0 := Subsingleton.elim _ _
    rw [ht, norm_zero, zero_mul, hs, norm_zero, zero_mul]
  have : NeZero D := ⟨hD⟩
  let R := CFC.sqrt sigma
  have hrep : transferMatrix (singleKrausMap R) = Rᵀ ⊗ₖ R := by
    rw [(transferMatrix_sigmaSandwich_eq_kronecker_and_posDef sigma hsigma).1]
    congr 1
    ext i j
    have h := congr_fun (congr_fun (Matrix.conjTranspose_cfc_sqrt sigma) j) i
    exact h
  have hR : ‖R‖ * ‖R‖ = ‖sigma‖ := by
    rw [show R = CFC.sqrt sigma from rfl, CFC.norm_sqrt sigma hsigma.posSemidef.nonneg]
    exact Real.mul_self_sqrt (norm_nonneg _)
  have hRi : ‖R⁻¹‖ * ‖R⁻¹‖ = ‖sigma⁻¹‖ := by
    have hi : R⁻¹ = CFC.sqrt sigma⁻¹ := by
      simpa [R, Matrix.nonsing_inv_eq_ringInverse] using
        (CFC.sqrt_ringInverse (a := sigma)).symm
    have hn : 0 ≤ sigma⁻¹ := by
      rw [Matrix.nonsing_inv_eq_ringInverse]
      exact hsigma.isStrictlyPositive.ringInverse.nonneg
    rw [hi, CFC.norm_sqrt sigma⁻¹ hn]
    exact Real.mul_self_sqrt (norm_nonneg _)
  change ‖transferMatrix (singleKrausMap R)‖ *
    ‖(transferMatrix (singleKrausMap R))⁻¹‖ ≤ _
  rw [hrep, Matrix.inv_kronecker, ← Matrix.transpose_nonsing_inv]
  refine le_of_eq ?_
  calc
    ‖Rᵀ ⊗ₖ R‖ * ‖(R⁻¹)ᵀ ⊗ₖ R⁻¹‖ =
        (‖Rᵀ‖ * ‖R‖) * (‖(R⁻¹)ᵀ‖ * ‖R⁻¹‖) := by
      rw [Matrix.l2_opNorm_kronecker, Matrix.l2_opNorm_kronecker]
    _ = ‖sigma‖ * ‖sigma⁻¹‖ := by rw [Matrix.l2_opNorm_transpose,
        Matrix.l2_opNorm_transpose, hR, hRi]

/-- The fixed-point specialization of Wolf Proposition 8.5:
`κ_T ≤ sqrt(κ(sigma))`. The fixed-point identity itself follows from
`fixedPoint_of_detailedBalance_sigmaSandwich` when `T*(1) = 1`.
Source: Chapter 8, lines 1283--1292. -/
theorem jordanConditionNumber_transferMatrix_le_of_sigmaSandwich
    (T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (sigma : Matrix (Fin D) (Fin D) ℂ) (hsigma : sigma.PosDef)
    (hT : ∀ X, T Xᴴ = (T X)ᴴ)
    (hdb : (singleKrausMap (CFC.sqrt sigma)).comp (Matrix.traceAdjointMap T) =
      T.comp (singleKrausMap (CFC.sqrt sigma))) :
    Matrix.jordanConditionNumber (transferMatrix T) ≤ Real.sqrt (‖sigma‖ * ‖sigma⁻¹‖) := by
  exact (jordanConditionNumber_transferMatrix_le_of_detailedBalance T _ hT
    (transferMatrix_sigmaSandwich_eq_kronecker_and_posDef sigma hsigma).2 hdb).trans
      (Real.sqrt_le_sqrt (conditionFactor_transferMatrix_sigmaSandwich_le sigma hsigma))
