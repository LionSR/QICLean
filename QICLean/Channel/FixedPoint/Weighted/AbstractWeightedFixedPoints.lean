/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
public import QICLean.Channel.FixedPoint.Weighted.CornerAlgebra
public import QICLean.Channel.Schwarz.AbstractMultiplicativeDomain
public import QICLean.Channel.Schwarz.PositiveMapProperties
public import QICLean.Channel.FixedPoint.DirectSum.DensityBlockMap
import QICLean.Channel.FixedPoint.Stationary.MaximalSupportBasic
import QICLean.Channel.FixedPoint.DensityBlock.SupportCompressedDensityBlocks
import Aesop.Main
import QICLean.Analysis.Support.Compression

/-!
# Weighted fixed points of positive maps

This file proves Wolf Corollary 6.7: for a stationary density `ρ` of maximal rank, the matrices
`ρ^{-1/2} X ρ^{-1/2}` with `X` a fixed point form a star-algebra, the inverse square root being
taken on the support of `ρ`. The multiplication argument uses the density blocks of Wolf
Theorem 6.14. In the coordinates of that theorem fixed points are `⨁ₖ σₖ ⊗ Xₖ` and
`ρ = ⨁ₖ σₖ ⊗ Rₖ`, and the weighted product of `⨁ₖ σₖ ⊗ Xₖ` and `⨁ₖ σₖ ⊗ Zₖ` is
`⨁ₖ σₖ ⊗ Xₖ Rₖ⁺ Zₖ`, with the generalized inverse `Rₖ⁺`.

## Main declarations

* `IsPositiveMap.weightedFixed_mul`: the weighted fixed points of a stationary positive
  semidefinite matrix are closed under multiplication.
* `IsPositiveMap.weightedCornerFixedPointsStarSubalgebra`: they form a star-subalgebra of the
  corner algebra of the support projection.
* `IsPositiveMap.mem_weightedCornerFixedPointsStarSubalgebra_iff_inverseSandwich`: for a stationary
  density of maximal rank, this is the set `ρ^{-1/2} {X | T X = X} ρ^{-1/2}`.
* `IsPositiveMap.wolfCorollary67`: Wolf Corollary 6.7 with its printed hypotheses.

## Reference

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Corollary 6.7;
  local source `Notes/WolfNoteTexSource/ch06_spectral_properties.tex`,
  lines 1497--1510.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix

noncomputable section

namespace IsPositiveMap

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- **Multiplication closure in Wolf Corollary 6.7.** Let `ρ ⪰ 0` be stationary, with support
projection `Q`. If `√ρ Y₁ √ρ` and `√ρ Y₂ √ρ` are fixed points and `Y₁ Q = Y₁`, then
`√ρ (Y₁ Y₂) √ρ` is a fixed point.

By Wolf Theorem 6.14, `√ρ Y₁ √ρ = W (⨁ₖ σₖ ⊗ X₁ₖ) W†`, `√ρ Y₂ √ρ = W (⨁ₖ σₖ ⊗ X₂ₖ) W†` and
`ρ = W (⨁ₖ σₖ ⊗ Rₖ) W†`. The matrix `Z = W (⨁ₖ 1 ⊗ X₁ₖ Rₖ⁺) W†` satisfies `Z ρ = √ρ Y₁ √ρ`, hence
`Z √ρ = √ρ Y₁`, and `√ρ (Y₁ Y₂) √ρ = Z (√ρ Y₂ √ρ) = W (⨁ₖ σₖ ⊗ X₁ₖ Rₖ⁺ X₂ₖ) W†`. -/
theorem weightedFixed_mul {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hTP : IsTracePreservingMap T) (hSchwarz : IsSchwarzMap (Matrix.traceAdjointMap T))
    {ρ : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ) {Y₁ Y₂ : Mat}
    (hY₁Q : Y₁ * hρ.supportProj = Y₁)
    (hY₁ : T (CFC.sqrt ρ * Y₁ * CFC.sqrt ρ) = CFC.sqrt ρ * Y₁ * CFC.sqrt ρ)
    (hY₂ : T (CFC.sqrt ρ * Y₂ * CFC.sqrt ρ) = CFC.sqrt ρ * Y₂ * CFC.sqrt ρ) :
    T (CFC.sqrt ρ * (Y₁ * Y₂) * CFC.sqrt ρ) = CFC.sqrt ρ * (Y₁ * Y₂) * CFC.sqrt ρ := by
  obtain ⟨K, d, m, W, σ, hW, -, -, -, hσ₁, hfix⟩ :=
    hT.exists_fixedPoints_densityBlocks_isometry hTP hSchwarz
  replace hfix (B : Mat) : T B = B ↔ ∃ X, B = densityBlockMap W σ X := hfix B
  obtain ⟨X₁, hX₁⟩ := (hfix _).1 hY₁
  obtain ⟨X₂, hX₂⟩ := (hfix _).1 hY₂
  obtain ⟨R, hR⟩ := (hfix _).1 hρfix
  have hinv (X) : densityBlockAdjoint W 1 (densityBlockMap W σ X) = X :=
    densityBlockAdjoint_densityBlockMap hW (fun k ↦ by simpa using hσ₁ k) X
  have hRpos (k) : (R k).PosSemidef := by
    have h := densityBlockAdjoint_monotone (W := W) (σ := 1) (fun _ ↦ PosSemidef.one)
      hρ.nonneg k
    rw [hR, hinv, map_zero] at h
    exact nonneg_iff_posSemidef.1 h
  set S := CFC.sqrt ρ
  have hSS : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  -- `X₁` is supported on `R`, because `√ρ Y₁ √ρ` vanishes on the kernel of `ρ`.
  let P : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ := fun k ↦ 1 - (hRpos k).supportProj
  have hρP : ρ * densityBlockMap W 1 P = 0 := by
    rw [hR, densityBlockMap_mul hW, mul_one, show R * P = 0 from funext fun k ↦ by
      simp [P, Matrix.mul_sub, (hRpos k).mul_supportProj_self], map_zero]
  have hSP : S * densityBlockMap W 1 P = 0 := by
    rwa [← hSS, ← show Sᴴ * S = S * S by rw [conjTranspose_cfc_sqrt],
      conjTranspose_mul_self_mul_eq_zero] at hρP
  have hX₁P : X₁ * P = 0 := by
    have h : densityBlockMap W σ (X₁ * P) = 0 := by
      rw [← mul_one σ, ← densityBlockMap_mul hW, ← hX₁, Matrix.mul_assoc, hSP, Matrix.mul_zero]
    rw [← hinv (X₁ * P), h, map_zero]
  let Z : Mat := densityBlockMap W 1 fun k ↦ X₁ k * (hRpos k).supportInv
  have hZρ : Z * ρ = S * Y₁ * S := by
    rw [hR, hX₁, densityBlockMap_mul hW, one_mul]
    congr 1
    funext k
    have h := congrFun hX₁P k
    simp only [Pi.mul_apply, P, Matrix.mul_sub, Matrix.mul_one, Pi.zero_apply, sub_eq_zero] at h
    rw [Pi.mul_apply, Matrix.mul_assoc, (hRpos k).supportInv_mul_self]
    exact h.symm
  have hZS : Z * S = S * Y₁ := by
    calc Z * S = Z * (S * S) * hρ.supportInvSqrt := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc S, hρ.sqrt_mul_supportInvSqrt,
            hρ.sqrt_mul_supportProj]
      _ = S * (Y₁ * (S * hρ.supportInvSqrt)) := by rw [hSS, hZρ]; simp only [Matrix.mul_assoc]
      _ = S * Y₁ := by rw [hρ.sqrt_mul_supportInvSqrt, hY₁Q]
  refine (hfix _).2 ⟨fun k ↦ X₁ k * (hRpos k).supportInv * X₂ k, ?_⟩
  calc S * (Y₁ * Y₂) * S = Z * (S * Y₂ * S) := by
        rw [← Matrix.mul_assoc S, ← hZS]
        simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hX₂, densityBlockMap_mul hW, one_mul]
      rfl

/-- Weighted fixed points on the support of a stationary positive matrix form
a star-subalgebra of the corner algebra.  This support-correct form
includes the zero-support case: then the corner is the zero algebra. -/
noncomputable def weightedCornerFixedPointsStarSubalgebra
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hTP : IsTracePreservingMap T)
    (hSchwarz : IsSchwarzMap (Matrix.traceAdjointMap T))
    {ρ : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ) :
    StarSubalgebra ℂ hρ.SupportCorner where
  carrier := {Y | T (CFC.sqrt ρ * Y.val * CFC.sqrt ρ) = CFC.sqrt ρ * Y.val * CFC.sqrt ρ}
  mul_mem' {X Y} := weightedFixed_mul hT hTP hSchwarz hρ hρfix
    ((Subsemigroup.mem_corner_iff hρ.isIdempotentElem_supportProj).mp X.property).2
  add_mem' {X Y} hX hY := by
    change T (CFC.sqrt ρ * (X.val + Y.val) * CFC.sqrt ρ) =
      CFC.sqrt ρ * (X.val + Y.val) * CFC.sqrt ρ
    rw [Matrix.mul_add, Matrix.add_mul, map_add, hX, hY]
  algebraMap_mem' c := by
    change T (CFC.sqrt ρ * (c • hρ.supportProj) * CFC.sqrt ρ) =
      CFC.sqrt ρ * (c • hρ.supportProj) * CFC.sqrt ρ
    rw [Matrix.mul_smul, Matrix.smul_mul, hρ.sqrt_mul_supportProj,
      CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, map_smul, hρfix]
  star_mem' {Y} hY := by
    change T (CFC.sqrt ρ * Y.valᴴ * CFC.sqrt ρ) = CFC.sqrt ρ * Y.valᴴ * CFC.sqrt ρ
    rw [show CFC.sqrt ρ * Y.valᴴ * CFC.sqrt ρ = (CFC.sqrt ρ * Y.val * CFC.sqrt ρ)ᴴ by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_cfc_sqrt, Matrix.mul_assoc],
      hT.map_conjTranspose, hY]

/-- Membership in the weighted fixed-point star-subalgebra is exactly the square-root sandwich
fixed-point condition. -/
@[simp] theorem mem_weightedCornerFixedPointsStarSubalgebra
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hTP : IsTracePreservingMap T)
    (hSchwarz : IsSchwarzMap (Matrix.traceAdjointMap T))
    {ρ : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ) (Y : hρ.SupportCorner) :
    Y ∈ weightedCornerFixedPointsStarSubalgebra hT hTP hSchwarz hρ hρfix ↔
      T (CFC.sqrt ρ * Y.val * CFC.sqrt ρ) = CFC.sqrt ρ * Y.val * CFC.sqrt ρ :=
  Iff.rfl

/-! ## Wolf Corollary 6.7: the displayed inverse-square-root set -/

/-- For a stationary density `ρ` of maximal rank, membership in the star-algebra is exactly
membership in Wolf's displayed set `ρ^(-1/2) {X | T X = X} ρ^(-1/2)`, with the inverse square root
totalized to zero off `supp(ρ)`. -/
theorem mem_weightedCornerFixedPointsStarSubalgebra_iff_inverseSandwich
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hTP : IsTracePreservingMap T)
    (hSchwarz : IsSchwarzMap (Matrix.traceAdjointMap T))
    {ρ : Mat} (hρ : ρ.PosSemidef)
    (hρfix : T ρ = ρ)
    (hρMax : ∀ σ : Mat, σ.PosSemidef → σ.trace = 1 →
      T σ = σ → σ.rank ≤ ρ.rank) (Y : hρ.SupportCorner) :
    Y ∈ weightedCornerFixedPointsStarSubalgebra hT hTP hSchwarz hρ hρfix ↔
      ∃ X : Mat, T X = X ∧ Y.val = hρ.supportInvSqrt * X * hρ.supportInvSqrt := by
  rw [mem_weightedCornerFixedPointsStarSubalgebra]
  constructor
  · intro hY
    have h (M : Mat) : hρ.supportInvSqrt * (CFC.sqrt ρ * M * CFC.sqrt ρ) * hρ.supportInvSqrt =
        hρ.supportProj * M * hρ.supportProj := by
      calc _ = (hρ.supportInvSqrt * CFC.sqrt ρ) * M * (CFC.sqrt ρ * hρ.supportInvSqrt) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hρ.supportInvSqrt_mul_sqrt, hρ.sqrt_mul_supportInvSqrt]
    exact ⟨_, hY, by rw [h, hρ.supportProj_mul_val_mul_supportProj]⟩
  · rintro ⟨X, hX, hY⟩
    rw [show CFC.sqrt ρ * Y.val * CFC.sqrt ρ = X by
      calc CFC.sqrt ρ * Y.val * CFC.sqrt ρ = (CFC.sqrt ρ * hρ.supportInvSqrt) * X *
            (hρ.supportInvSqrt * CFC.sqrt ρ) := by rw [hY]; simp only [Matrix.mul_assoc]
        _ = X := by
          rw [hρ.sqrt_mul_supportInvSqrt, hρ.supportInvSqrt_mul_sqrt]
          exact hT.maximalSupport_of_maximalRank hTP hρ hρfix hρMax X hX, hX]

/-- **Wolf Corollary 6.7.** Let `T` be positive and trace preserving, with
Schwarz trace adjoint.  For every maximum-rank stationary density `ρ`, the
support-inverse-square-root conjugate of the fixed-point space is a
star-algebra.  The returned carrier is identified exactly with Wolf's
displayed set; no ambient invertibility of `ρ` is assumed. -/
theorem wolfCorollary67
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hTP : IsTracePreservingMap T)
    (hSchwarz : IsSchwarzMap (Matrix.traceAdjointMap T))
    {ρ : Mat} (hρ : ρ.PosSemidef) (_hρTrace : ρ.trace = 1)
    (hρfix : T ρ = ρ)
    (hρMax : ∀ σ : Mat, σ.PosSemidef → σ.trace = 1 →
      T σ = σ → σ.rank ≤ ρ.rank) :
    ∃ A : StarSubalgebra ℂ hρ.SupportCorner,
      ∀ Y : hρ.SupportCorner, Y ∈ A ↔
        ∃ X : Mat, T X = X ∧ Y.val = hρ.supportInvSqrt * X * hρ.supportInvSqrt :=
  ⟨weightedCornerFixedPointsStarSubalgebra hT hTP hSchwarz hρ hρfix,
    mem_weightedCornerFixedPointsStarSubalgebra_iff_inverseSandwich hT hTP hSchwarz hρ hρfix hρMax⟩

end IsPositiveMap
