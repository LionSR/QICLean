/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.FixedPoint.Algebra.AbstractAlgebra
import QICLean.Channel.FixedPoint.Weighted.CornerAlgebra
import QICLean.Channel.FixedPoint.DensityBlock.SupportCompressedDensityBlocks
import QICLean.Algebra.StarSubalgebra.BlockForm

/-!
# Support-corner fixed points for positive maps

This file proves Wolf Corollary 6.6 under the hypotheses printed in the
source: `T` is positive and trace preserving, and its trace adjoint satisfies
the Schwarz inequality. No Kraus representation or complete positivity is
assumed.

For a positive-semidefinite stationary matrix `ρ`, let `Q` be its support
projection. The corner-restricted adjoint fixed points
`{Y ∈ Q M_D(ℂ) Q | Q T*(Y) Q = Y}` form a star-subalgebra of the corner
algebra. Wolf states the result for a maximum-rank stationary point; the proof
here works for every positive-semidefinite stationary point, and hence includes
that source case.

The multiplication proof follows the support-compression route of Wolf
Corollary 6.6: compress `T` to the support of
`ρ`, identify the displayed set with the fixed points of the compressed trace
adjoint, apply the full-support Schwarz fixed-point algebra theorem, and extend
the product back through the support isometry.

## Main declarations

* `IsPositiveMap.stationaryCornerAdjointFixedPointsStarSubalgebra`: Wolf
  Corollary 6.6 and Equation (6.61), under the source hypotheses.
* `IsPositiveMap.mem_stationaryCornerAdjointFixedPointsStarSubalgebra`: the
  exact displayed membership condition in Equation (6.61).
* `IsPositiveMap.stationaryCornerAdjointFixedPoints_blockDiagonal_iff`: the
  support-sector block form (Wolf Equation (1.39)) for the corner-restricted
  adjoint fixed points, under the same source hypotheses without a Kraus
  assumption.

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Corollary 6.6 and
  Equation (6.61); local source
  `Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1423--1437.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix

noncomputable section

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

namespace IsPositiveMap

/-- Multiplication closure for the support-corner fixed points of the trace
adjoint of a positive trace-preserving map whose trace adjoint is Schwarz.

The proof is the support-compression route in Wolf Corollary 6.6: the
compressed map has a positive-definite stationary point, so Wolf Theorem 6.12
applies to its trace adjoint. Source: local Wolf TeX, lines 1423--1437. -/
theorem stationaryCornerAdjointFixed_mul
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hTP : IsTracePreservingMap T)
    (hSchwarz : IsSchwarzMap (Matrix.traceAdjointMap T))
    {ρ : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ)
    {Y₁ Y₂ : Mat}
    (hY₁mem : Kraus.stationaryProj hρ * Y₁ * Kraus.stationaryProj hρ = Y₁)
    (hY₂mem : Kraus.stationaryProj hρ * Y₂ * Kraus.stationaryProj hρ = Y₂)
    (hY₁fix : Kraus.stationaryProj hρ * Matrix.traceAdjointMap T Y₁ *
      Kraus.stationaryProj hρ = Y₁)
    (hY₂fix : Kraus.stationaryProj hρ * Matrix.traceAdjointMap T Y₂ *
      Kraus.stationaryProj hρ = Y₂) :
    Kraus.stationaryProj hρ * Matrix.traceAdjointMap T (Y₁ * Y₂) *
      Kraus.stationaryProj hρ = Y₁ * Y₂ := by
  classical
  let Q : Mat := Kraus.stationaryProj hρ
  obtain ⟨n, V, hV, hVrange⟩ :=
    (Kraus.isOrthogonalProjection_stationaryProj hρ).exists_range_isometry
  let T' : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    stationarySupportCompression T V
  let E : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    Matrix.traceAdjointMap T'
  have hT'pos : IsPositiveMap T' :=
    stationarySupportCompression_isPositiveMap hT V
  have hT'tp : IsTracePreservingMap T' :=
    stationarySupportCompression_isTracePreservingMap
      hT hTP hρ hρfix V hV hVrange
  have hEpos : IsPositiveMap E := hT'pos.traceAdjointMap
  have hESchwarz : IsSchwarzMap E := by
    simpa only [E, T'] using
      hSchwarz.traceAdjointMap_stationarySupportCompression hT V hV
  obtain ⟨σ, hσpd, hσfix⟩ :=
    exists_posDef_fixedPoint_stationarySupportCompression
      hρ hρfix V hV hVrange
  have hσEfix : Matrix.traceAdjointMap E σ = σ := by
    change Matrix.traceAdjointMap (Matrix.traceAdjointMap T') σ = σ
    rw [Matrix.traceAdjointMap_traceAdjointMap]
    simpa only [T'] using hσfix
  have hEapply (X : Matrix (Fin n) (Fin n) ℂ) :
      E X = Vᴴ * Matrix.traceAdjointMap T (V * X * Vᴴ) * V := by
    change Matrix.traceAdjointMap T' X = _
    rw [Matrix.traceAdjointMap_stationarySupportCompression]
    rfl
  have hexpand {Y : Mat} (hY : Q * Y * Q = Y) :
      V * (Vᴴ * Y * V) * Vᴴ = Y := by
    calc
      V * (Vᴴ * Y * V) * Vᴴ = (V * Vᴴ) * Y * (V * Vᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = Q * Y * Q := by rw [hVrange]
      _ = Y := hY
  have hcompressFixed {Y : Mat}
      (hYmem : Q * Y * Q = Y)
      (hYfix : Q * Matrix.traceAdjointMap T Y * Q = Y) :
      E (Vᴴ * Y * V) = Vᴴ * Y * V := by
    rw [hEapply]
    rw [hexpand hYmem]
    calc
      Vᴴ * Matrix.traceAdjointMap T Y * V =
          Vᴴ * (Q * Matrix.traceAdjointMap T Y * Q) * V := by
        rw [show Q = V * Vᴴ by simpa only [Q] using hVrange.symm]
        calc
          Vᴴ * Matrix.traceAdjointMap T Y * V =
              (Vᴴ * V) * Vᴴ * Matrix.traceAdjointMap T Y * V * (Vᴴ * V) := by
            rw [hV]
            simp
          _ = Vᴴ * ((V * Vᴴ) * Matrix.traceAdjointMap T Y * (V * Vᴴ)) * V := by
            simp only [Matrix.mul_assoc]
      _ = Vᴴ * Y * V := by rw [hYfix]
  let X₁ : Matrix (Fin n) (Fin n) ℂ := Vᴴ * Y₁ * V
  let X₂ : Matrix (Fin n) (Fin n) ℂ := Vᴴ * Y₂ * V
  have hX₁fix : E X₁ = X₁ := by
    simpa only [X₁] using hcompressFixed hY₁mem hY₁fix
  have hX₂fix : E X₂ = X₂ := by
    simpa only [X₂] using hcompressFixed hY₂mem hY₂fix
  have hX₁₂fix : E (X₁ * X₂) = X₁ * X₂ :=
    SchwarzMap.mul_mem_fixedPoints E hEpos hESchwarz hσpd hσEfix hX₁fix hX₂fix
  have hQidem : Q * Q = Q := by
    simpa only [Q] using (Kraus.isOrthogonalProjection_stationaryProj hρ).2
  have hQY₁ : Q * Y₁ = Y₁ := by
    conv_lhs => rw [← hY₁mem]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQidem]
    exact hY₁mem
  have hY₂Q : Y₂ * Q = Y₂ := by
    conv_lhs => rw [← hY₂mem]
    rw [Matrix.mul_assoc, hQidem]
    exact hY₂mem
  have hY₁Q : Y₁ * Q = Y₁ := by
    conv_lhs => rw [← hY₁mem]
    rw [Matrix.mul_assoc, hQidem]
    exact hY₁mem
  have hmulExpand : V * (X₁ * X₂) * Vᴴ = Y₁ * Y₂ := by
    dsimp only [X₁, X₂]
    calc
      V * ((Vᴴ * Y₁ * V) * (Vᴴ * Y₂ * V)) * Vᴴ =
          (V * Vᴴ) * Y₁ * (V * Vᴴ) * Y₂ * (V * Vᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = Q * Y₁ * Q * Y₂ * Q := by rw [hVrange]
      _ = Y₁ * Y₂ := by
        calc
          Q * Y₁ * Q * Y₂ * Q = (Q * Y₁) * Q * (Y₂ * Q) := by
            simp only [Matrix.mul_assoc]
          _ = Y₁ * Y₂ := by rw [hQY₁, hY₁Q, hY₂Q]
  calc
    Q * Matrix.traceAdjointMap T (Y₁ * Y₂) * Q =
        (V * Vᴴ) * Matrix.traceAdjointMap T
          (V * (X₁ * X₂) * Vᴴ) * (V * Vᴴ) := by
      rw [hVrange, hmulExpand]
    _ = V * (Vᴴ * Matrix.traceAdjointMap T
          (V * (X₁ * X₂) * Vᴴ) * V) * Vᴴ := by
      simp only [Matrix.mul_assoc]
    _ = V * E (X₁ * X₂) * Vᴴ := by rw [hEapply]
    _ = V * (X₁ * X₂) * Vᴴ := by rw [hX₁₂fix]
    _ = Y₁ * Y₂ := hmulExpand

/-- The support projection is the unit of the support-corner adjoint fixed
points. This is unitality of the trace adjoint after stationary-support
compression. -/
theorem stationaryCornerAdjointFixed_one
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hTP : IsTracePreservingMap T)
    {ρ : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ) :
    Kraus.stationaryProj hρ *
        Matrix.traceAdjointMap T (Kraus.stationaryProj hρ) *
      Kraus.stationaryProj hρ = Kraus.stationaryProj hρ := by
  classical
  let Q : Mat := Kraus.stationaryProj hρ
  obtain ⟨n, V, hV, hVrange⟩ :=
    (Kraus.isOrthogonalProjection_stationaryProj hρ).exists_range_isometry
  let T' : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    stationarySupportCompression T V
  have hT'tp : IsTracePreservingMap T' :=
    stationarySupportCompression_isTracePreservingMap
      hT hTP hρ hρfix V hV hVrange
  have hEone : Matrix.traceAdjointMap T' (1 : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    isTracePreservingMap_iff_traceAdjointMap_one.mp hT'tp
  have hEapply :
      Matrix.traceAdjointMap T' (1 : Matrix (Fin n) (Fin n) ℂ) =
        Vᴴ * Matrix.traceAdjointMap T
          (V * (1 : Matrix (Fin n) (Fin n) ℂ) * Vᴴ) * V := by
    rw [Matrix.traceAdjointMap_stationarySupportCompression]
    rfl
  change Kraus.stationaryProj hρ *
      Matrix.traceAdjointMap T (Kraus.stationaryProj hρ) *
    Kraus.stationaryProj hρ = Kraus.stationaryProj hρ
  rw [← hVrange]
  calc
    (V * Vᴴ) * Matrix.traceAdjointMap T (V * Vᴴ) * (V * Vᴴ) =
        V * (Vᴴ * Matrix.traceAdjointMap T
          (V * (1 : Matrix (Fin n) (Fin n) ℂ) * Vᴴ) * V) * Vᴴ := by
      simp [Matrix.mul_assoc]
    _ = V * Matrix.traceAdjointMap T'
          (1 : Matrix (Fin n) (Fin n) ℂ) * Vᴴ := by rw [hEapply]
    _ = V * (1 : Matrix (Fin n) (Fin n) ℂ) * Vᴴ := by rw [hEone]
    _ = V * Vᴴ := by rw [Matrix.mul_one]

/-- **Wolf Corollary 6.6, Equation (6.61).**

Let `T` be positive and trace preserving, with Schwarz trace adjoint, and let
`Q` be the support projection of a positive-semidefinite stationary matrix
`ρ`. Then
`{Y ∈ Q M_D(ℂ) Q | Q T*(Y) Q = Y}` is a star-subalgebra of the corner
algebra `Q M_D(ℂ) Q`.

Wolf chooses `ρ` of maximum rank. The support-compression proof only uses that
`ρ` is positive semidefinite and stationary, so this statement strengthens the
choice of support while retaining exactly the source hypotheses on `T`. No
complete positivity or Kraus representation is assumed. -/
noncomputable def stationaryCornerAdjointFixedPointsStarSubalgebra
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hTP : IsTracePreservingMap T)
    (hSchwarz : IsSchwarzMap (Matrix.traceAdjointMap T))
    {ρ : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ) :
    letI hQ : IsIdempotentElem (Kraus.stationaryProj hρ) :=
      (Kraus.isOrthogonalProjection_stationaryProj hρ).2
    letI : Semiring hQ.Corner := instSemiringCorner _ hQ
    letI : Algebra ℂ hQ.Corner := MatrixCorner.instAlgebraComplexCorner hQ
    letI : Star hQ.Corner := MatrixCorner.cornerStar hQ
      (Kraus.isOrthogonalProjection_stationaryProj hρ).1.eq
    letI : StarRing hQ.Corner := MatrixCorner.cornerStarRing hQ
      (Kraus.isOrthogonalProjection_stationaryProj hρ).1.eq
    letI : StarModule ℂ hQ.Corner := MatrixCorner.cornerStarModuleComplex hQ
      (Kraus.isOrthogonalProjection_stationaryProj hρ).1.eq
    StarSubalgebra ℂ hQ.Corner :=
  letI hQ : IsIdempotentElem (Kraus.stationaryProj hρ) :=
    (Kraus.isOrthogonalProjection_stationaryProj hρ).2
  letI : Semiring hQ.Corner := instSemiringCorner _ hQ
  letI : Algebra ℂ hQ.Corner := MatrixCorner.instAlgebraComplexCorner hQ
  letI : Star hQ.Corner := MatrixCorner.cornerStar hQ
    (Kraus.isOrthogonalProjection_stationaryProj hρ).1.eq
  letI : StarRing hQ.Corner := MatrixCorner.cornerStarRing hQ
    (Kraus.isOrthogonalProjection_stationaryProj hρ).1.eq
  letI : StarModule ℂ hQ.Corner := MatrixCorner.cornerStarModuleComplex hQ
    (Kraus.isOrthogonalProjection_stationaryProj hρ).1.eq
  let Q : Mat := Kraus.stationaryProj hρ
  have hQherm : Qᴴ = Q :=
    (Kraus.isOrthogonalProjection_stationaryProj hρ).1.eq
  { carrier := {Y : hQ.Corner |
      Q * Matrix.traceAdjointMap T Y.val * Q = Y.val}
    zero_mem' := by
      change Q * Matrix.traceAdjointMap T (0 : Mat) * Q = (0 : Mat)
      simp
    add_mem' := by
      intro X Y hX hY
      change Q * Matrix.traceAdjointMap T (X.val + Y.val) * Q = X.val + Y.val
      rw [map_add, Matrix.mul_add, Matrix.add_mul, hX, hY]
    one_mem' := by
      change Q * Matrix.traceAdjointMap T Q * Q = Q
      exact stationaryCornerAdjointFixed_one hT hTP hρ hρfix
    mul_mem' := by
      intro X Y hX hY
      change Q * Matrix.traceAdjointMap T (X.val * Y.val) * Q = X.val * Y.val
      have hXmem : Q * X.val * Q = X.val := by
        obtain ⟨hL, hR⟩ := (Subsemigroup.mem_corner_iff hQ).mp X.property
        rw [Matrix.mul_assoc, hR, hL]
      have hYmem : Q * Y.val * Q = Y.val := by
        obtain ⟨hL, hR⟩ := (Subsemigroup.mem_corner_iff hQ).mp Y.property
        rw [Matrix.mul_assoc, hR, hL]
      exact stationaryCornerAdjointFixed_mul
        hT hTP hSchwarz hρ hρfix hXmem hYmem hX hY
    algebraMap_mem' := by
      intro c
      change Q * Matrix.traceAdjointMap T (c • Q) * Q = c • Q
      rw [map_smul, Matrix.mul_smul, Matrix.smul_mul,
        stationaryCornerAdjointFixed_one hT hTP hρ hρfix]
    star_mem' := by
      intro X hX
      change Q * Matrix.traceAdjointMap T X.valᴴ * Q = X.valᴴ
      rw [hT.traceAdjointMap.map_conjTranspose]
      have h := congrArg Matrix.conjTranspose hX
      simpa [Matrix.conjTranspose_mul, hQherm, Matrix.mul_assoc] using h }

/-- Membership in the source-general corner fixed-point star-algebra is exactly
the displayed condition `Q T*(Y) Q = Y` of Wolf Equation (6.61). -/
@[simp] theorem mem_stationaryCornerAdjointFixedPointsStarSubalgebra
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hTP : IsTracePreservingMap T)
    (hSchwarz : IsSchwarzMap (Matrix.traceAdjointMap T))
    {ρ : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ)
    (hQ : IsIdempotentElem (Kraus.stationaryProj hρ) :=
      (Kraus.isOrthogonalProjection_stationaryProj hρ).2)
    (Y : hQ.Corner) :
    letI : Semiring hQ.Corner := instSemiringCorner _ hQ
    letI : Algebra ℂ hQ.Corner := MatrixCorner.instAlgebraComplexCorner hQ
    letI : Star hQ.Corner := MatrixCorner.cornerStar hQ
      (Kraus.isOrthogonalProjection_stationaryProj hρ).1.eq
    letI : StarRing hQ.Corner := MatrixCorner.cornerStarRing hQ
      (Kraus.isOrthogonalProjection_stationaryProj hρ).1.eq
    letI : StarModule ℂ hQ.Corner := MatrixCorner.cornerStarModuleComplex hQ
      (Kraus.isOrthogonalProjection_stationaryProj hρ).1.eq
    Y ∈ stationaryCornerAdjointFixedPointsStarSubalgebra
      hT hTP hSchwarz hρ hρfix ↔
      Kraus.stationaryProj hρ * Matrix.traceAdjointMap T Y.val *
        Kraus.stationaryProj hρ = Y.val :=
  Iff.rfl

/-- **Block form of the support-corner adjoint fixed points.** Let `T` be a
positive trace-preserving map on `M_D(ℂ)` whose trace-pairing adjoint `T*`
satisfies the Schwarz inequality, let `ρ` be a positive-semidefinite fixed
point of `T`, and let `Q` be the support projection of `ρ`. Then there are a
sector dimension `r ≤ D`, a number `n` of blocks, positive dimensions `d_k`
and multiplicities `m_k` with `∑_k d_k m_k = r`, and an isometry `W` onto the
support sector (`W† W = 1_r`, `W W† = Q`) such that a matrix `Y` satisfies
`Q Y Q = Y` and `Q T*(Y) Q = Y` if and only if
`Y = W (⨁_k 1_{m_k} ⊗ B_k) W†` for some matrices `B_k ∈ M_{d_k}(ℂ)`.

This combines Wolf Corollary 6.6 with the block representation of Wolf
Equation (1.39) in the `∑_k d_k m_k ≤ D` support-sector form, without assuming
complete positivity or a Kraus representation. Source: Wolf Corollary 6.6 and
Equation (1.39); local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1423--1437. -/
theorem stationaryCornerAdjointFixedPoints_blockDiagonal_iff
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hTP : IsTracePreservingMap T)
    (hSchwarz : IsSchwarzMap (Matrix.traceAdjointMap T))
    {ρ : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ) :
    ∃ (r n : ℕ) (dims mult : Fin n → ℕ)
      (e : ((k : Fin n) × (Fin (mult k) × Fin (dims k))) ≃ Fin r)
      (W : Matrix (Fin D) (Fin r) ℂ),
      r ≤ D ∧ Wᴴ * W = 1 ∧ W * Wᴴ = Kraus.stationaryProj hρ ∧
        (∀ k, 0 < dims k) ∧ (∀ k, 0 < mult k) ∧
        ∀ Y : Mat,
          (Kraus.stationaryProj hρ * Y * Kraus.stationaryProj hρ = Y ∧
            Kraus.stationaryProj hρ * Matrix.traceAdjointMap T Y *
              Kraus.stationaryProj hρ = Y) ↔
          ∃ B : ∀ k, Matrix (Fin (dims k)) (Fin (dims k)) ℂ,
            Y = W * Matrix.reindex e e
              (Matrix.blockDiagonal' fun k =>
                (1 : Matrix (Fin (mult k)) (Fin (mult k)) ℂ) ⊗ₖ B k) * Wᴴ := by
  classical
  let Q : Mat := Kraus.stationaryProj hρ
  obtain ⟨r, V, hV, hVrange⟩ :=
    (Kraus.isOrthogonalProjection_stationaryProj hρ).exists_range_isometry
  let T' : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ :=
    stationarySupportCompression T V
  let E : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ :=
    Matrix.traceAdjointMap T'
  have hT'pos : IsPositiveMap T' := stationarySupportCompression_isPositiveMap hT V
  have hT'tp : IsTracePreservingMap T' :=
    stationarySupportCompression_isTracePreservingMap hT hTP hρ hρfix V hV hVrange
  have hEpos : IsPositiveMap E := hT'pos.traceAdjointMap
  have hEone : E 1 = 1 := isTracePreservingMap_iff_traceAdjointMap_one.mp hT'tp
  have hESchwarz : IsSchwarzMap E := by
    simpa only [E, T'] using
      hSchwarz.traceAdjointMap_stationarySupportCompression hT V hV
  obtain ⟨σ, hσpd, hσfix⟩ :=
    exists_posDef_fixedPoint_stationarySupportCompression hρ hρfix V hV hVrange
  have hσEfix : Matrix.traceAdjointMap E σ = σ := by
    change Matrix.traceAdjointMap (Matrix.traceAdjointMap T') σ = σ
    rw [Matrix.traceAdjointMap_traceAdjointMap]
    simpa only [T'] using hσfix
  have hEapply (X : Matrix (Fin r) (Fin r) ℂ) :
      E X = Vᴴ * Matrix.traceAdjointMap T (V * X * Vᴴ) * V := by
    change Matrix.traceAdjointMap T' X = _
    rw [Matrix.traceAdjointMap_stationarySupportCompression]
    rfl
  obtain ⟨n, dims, mult, e, U, hUmem, hdims, hmult, hUiff⟩ :=
    (SchwarzMap.fixedPointsStarSubalgebra E hEpos hEone hESchwarz hσpd
      hσEfix).exists_unitary_conj_blockDiagonal_iff
  have hU1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hUmem
  have hU2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hUmem
  let W : Matrix (Fin D) (Fin r) ℂ := V * U
  have hWH : Wᴴ = star U * Vᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose]
  have hWtW : Wᴴ * W = 1 := by
    rw [hWH]
    calc star U * Vᴴ * (V * U) = star U * (Vᴴ * V) * U := by simp only [Matrix.mul_assoc]
      _ = star U * U := by rw [hV, Matrix.mul_one]
      _ = 1 := hU1
  have hWWt : W * Wᴴ = Q := by
    rw [hWH]
    calc V * U * (star U * Vᴴ) = V * (U * star U) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hU2, Matrix.mul_one]
      _ = Q := hVrange
  have hrD : r ≤ D := by
    have hinj : Function.Injective (Matrix.mulVecLin V) := by
      intro x y hxy
      have h1 : (Vᴴ * V).mulVec x = (Vᴴ * V).mulVec y := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact congrArg _ hxy
      simpa [hV] using h1
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  refine ⟨r, n, dims, mult, e, W, hrD, hWtW, hWWt, hdims, hmult, fun Y => ?_⟩
  constructor
  · rintro ⟨hYmem, hYfix⟩
    let X : Matrix (Fin r) (Fin r) ℂ := Vᴴ * Y * V
    have hVXV : V * X * Vᴴ = Y := by
      calc V * (Vᴴ * Y * V) * Vᴴ = (V * Vᴴ) * Y * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
        _ = Q * Y * Q := by rw [hVrange]
        _ = Y := hYmem
    have hXfix : E X = X := by
      rw [hEapply, hVXV]
      calc Vᴴ * Matrix.traceAdjointMap T Y * V
          = (Vᴴ * V) * Vᴴ * Matrix.traceAdjointMap T Y * V * (Vᴴ * V) := by
            rw [hV]; simp
        _ = Vᴴ * ((V * Vᴴ) * Matrix.traceAdjointMap T Y * (V * Vᴴ)) * V := by
            simp only [Matrix.mul_assoc]
        _ = Vᴴ * (Q * Matrix.traceAdjointMap T Y * Q) * V := by rw [hVrange]
        _ = Vᴴ * Y * V := by rw [hYfix]
    obtain ⟨B, hB⟩ := (hUiff X).mp hXfix
    refine ⟨B, ?_⟩
    have hXeq : X = U * Matrix.reindex e e
        (Matrix.blockDiagonal' fun k =>
          (1 : Matrix (Fin (mult k)) (Fin (mult k)) ℂ) ⊗ₖ B k) * star U := by
      calc X = (U * star U) * X * (U * star U) := by rw [hU2]; simp
        _ = U * (star U * X * U) * star U := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hB]
    calc Y = V * X * Vᴴ := hVXV.symm
      _ = W * Matrix.reindex e e
            (Matrix.blockDiagonal' fun k =>
              (1 : Matrix (Fin (mult k)) (Fin (mult k)) ℂ) ⊗ₖ B k) * Wᴴ := by
          rw [hXeq, hWH]; simp only [W, Matrix.mul_assoc]
  · rintro ⟨B, hYeq⟩
    let Dblock : Matrix (Fin r) (Fin r) ℂ := Matrix.reindex e e
      (Matrix.blockDiagonal' fun k =>
        (1 : Matrix (Fin (mult k)) (Fin (mult k)) ℂ) ⊗ₖ B k)
    let X : Matrix (Fin r) (Fin r) ℂ := U * Dblock * star U
    have hXBd : star U * X * U = Dblock := by
      calc star U * (U * Dblock * star U) * U
          = (star U * U) * Dblock * (star U * U) := by simp only [Matrix.mul_assoc]
        _ = Dblock := by rw [hU1]; simp
    have hXfix : E X = X := (hUiff X).mpr ⟨B, hXBd⟩
    have hYX : Y = V * X * Vᴴ := by
      rw [hYeq, hWH]; simp only [W, X, Dblock, Matrix.mul_assoc]
    have hYmem : Q * Y * Q = Y := by
      rw [hYX, show Q = V * Vᴴ from hVrange.symm]
      calc (V * Vᴴ) * (V * X * Vᴴ) * (V * Vᴴ)
          = V * (Vᴴ * V) * X * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * X * Vᴴ := by rw [hV]; simp
    refine ⟨hYmem, ?_⟩
    calc Q * Matrix.traceAdjointMap T Y * Q
        = (V * Vᴴ) * Matrix.traceAdjointMap T (V * X * Vᴴ) * (V * Vᴴ) := by
          rw [show Q = V * Vᴴ from hVrange.symm, hYX]
      _ = V * (Vᴴ * Matrix.traceAdjointMap T (V * X * Vᴴ) * V) * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * E X * Vᴴ := by rw [hEapply]
      _ = V * X * Vᴴ := by rw [hXfix]
      _ = Y := hYX.symm

end IsPositiveMap
