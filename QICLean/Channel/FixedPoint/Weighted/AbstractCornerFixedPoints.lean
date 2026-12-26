/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.FixedPoint.Weighted.CornerAlgebra
public import QICLean.Analysis.Projection.PosSemidefSupport
public import QICLean.Channel.Schwarz.AbstractMultiplicativeDomain
public import QICLean.Channel.Schwarz.TwoPositive
public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
public import QICLean.Analysis.Order.SchwarzIsomorphism
import QICLean.Algebra.StarSubalgebra.BlockForm
import QICLean.Channel.FixedPoint.MeanErgodic.MeanErgodicAdjoint
import QICLean.Channel.Schwarz.PositiveMapProperties
import QICLean.Algebra.Matrix.MatrixAux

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

Wolf compresses `T` to the support of `ρ` and applies the theorem for a map with a full-rank fixed
point. The argument of that theorem applies directly in the corner: for a fixed point `Y`, the
Schwarz inequality gives `Q T*(Y†Y) Q ≥ Y†Y`, and the difference vanishes since its trace against
`ρ` is zero.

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

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix

noncomputable section

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

namespace IsPositiveMap

/-- If `T ρ = ρ` and `ρ B` has trace zero for a positive semidefinite matrix `B`, then the support
projection of `ρ` annihilates `B`. -/
private theorem supportProj_mul_eq_zero {ρ B : Mat} (hρ : ρ.PosSemidef) (hB : B.PosSemidef)
    (h : (ρ * B).trace = 0) : hρ.supportProj * B = 0 := by
  change hρ.isHermitian.supportProj * B = 0
  rw [← hρ.supportInv_mul_self, Matrix.mul_assoc, hρ.mul_eq_zero_of_trace_mul_eq_zero hB h,
    Matrix.mul_zero]

/-- The corner fixed-point equation is preserved by the conjugate transpose. -/
private theorem stationaryCornerAdjointFixed_star {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    {ρ : Mat} (hρ : ρ.PosSemidef) {Y : Mat}
    (hY : hρ.supportProj * Matrix.traceAdjointMap T Y * hρ.supportProj = Y) :
    hρ.supportProj * Matrix.traceAdjointMap T Yᴴ * hρ.supportProj = Yᴴ := by
  have h := congrArg conjTranspose hY
  rwa [conjTranspose_mul, conjTranspose_mul, hρ.supportProj_isHermitian.eq, ← Matrix.mul_assoc,
    ← hT.traceAdjointMap.map_conjTranspose] at h

/-- Multiplication closure for the support-corner fixed points of the trace
adjoint of a positive map whose trace adjoint is Schwarz. Trace preservation, which
Wolf assumes, is not needed for this step.

For a fixed point `Y`, the Schwarz inequality gives `Q T*(Y†Y) Q ≥ Y†Y`, and the difference has
zero trace against `ρ`, so it vanishes; polarization gives the products of two fixed points.
Source: Wolf Corollary 6.6; local Wolf TeX, lines 1423--1437. -/
theorem stationaryCornerAdjointFixed_mul
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hSchwarz : IsSchwarzMap (Matrix.traceAdjointMap T))
    {ρ : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ)
    {Y₁ Y₂ : Mat}
    (hY₁fix : hρ.supportProj * Matrix.traceAdjointMap T Y₁ *
      hρ.supportProj = Y₁)
    (hY₂fix : hρ.supportProj * Matrix.traceAdjointMap T Y₂ *
      hρ.supportProj = Y₂) :
    hρ.supportProj * Matrix.traceAdjointMap T (Y₁ * Y₂) *
      hρ.supportProj = Y₁ * Y₂ := by
  set Q := hρ.supportProj with hQdef
  have hQ : IsOrthogonalProjection Q := hρ.isOrthogonalProjection_supportProj
  set E := Matrix.traceAdjointMap T
  let L : Mat →ₗ[ℂ] Mat :=
    LinearMap.mulLeft ℂ Q ∘ₗ LinearMap.mulRight ℂ Q ∘ₗ E - LinearMap.id
  have hL (Y : Mat) : L Y = Q * E Y * Q - Y := by simp [L, Matrix.mul_assoc]
  have hsq (Y : Mat) (hY : L Y = 0) : L (star Y * Y) = 0 := by
    rw [hL, sub_eq_zero] at hY
    have hYY : star Y * Y = Q * (E Y)ᴴ * Q * E Y * Q := by
      conv_lhs => rw [← hY]
      simp only [star_eq_conjTranspose, conjTranspose_mul, hQ.1.eq]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Q Q, hQ.2]
    have hG : L (star Y * Y) = Qᴴ * (E (Yᴴ * Y) - E Yᴴ * E Y) * Q +
        ((1 - Q) * E Y * Q)ᴴ * ((1 - Q) * E Y * Q) := by
      have hP : (1 - Q) * ((1 - Q) * (E Y * Q)) = (1 - Q) * (E Y * Q) := by
        rw [← Matrix.mul_assoc, hQ.one_sub.2]
      rw [hL]
      nth_rw 2 [hYY]
      rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, hQ.one_sub.1.eq, hQ.1.eq,
        hT.traceAdjointMap.map_conjTranspose]
      simp only [Matrix.mul_assoc, hP]
      noncomm_ring
    have hpos : (L (star Y * Y)).PosSemidef := by
      rw [hG]
      exact ((hSchwarz Y).conjTranspose_mul_mul_same Q).add (posSemidef_conjTranspose_mul_self _)
    have htr : (ρ * L (star Y * Y)).trace = 0 := by
      rw [hL, Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hρ.mul_supportProj_self, trace_mul_comm, ← Matrix.mul_assoc, hρ.supportProj_mul_self,
        trace_mul_comm, Matrix.trace_traceAdjointMap_mul, hρfix, trace_mul_comm, sub_self]
    have hQL : Q * L (star Y * Y) = L (star Y * Y) := by
      rw [hL, hYY]
      simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hQ.2]
    rw [← hQL]
    exact supportProj_mul_eq_zero hρ hpos htr
  have h₁ : L (star Y₁) = 0 := by
    rw [hL, sub_eq_zero]
    exact stationaryCornerAdjointFixed_star hT hρ hY₁fix
  have h₂ : L Y₂ = 0 := by rw [hL, hY₂fix, sub_self]
  have h := L.map_star_mul_eq_zero (hsq _ h₁) (hsq _ h₂) (hsq _ (by rw [map_add, h₁, h₂, add_zero]))
    (hsq _ (by rw [map_add, map_smul, h₁, h₂, smul_zero, add_zero]))
  rwa [star_star, hL, sub_eq_zero] at h

/-- The support projection is the unit of the support-corner adjoint fixed
points: `T*(1 - Q)` has zero trace against `ρ`, so `Q T*(1 - Q) = 0`. -/
theorem stationaryCornerAdjointFixed_one
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hTP : IsTracePreservingMap T)
    {ρ : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ) :
    hρ.supportProj *
        Matrix.traceAdjointMap T (hρ.supportProj) *
      hρ.supportProj = hρ.supportProj := by
  have hQ := hρ.isOrthogonalProjection_supportProj
  have h := supportProj_mul_eq_zero hρ
    (hT.traceAdjointMap _ (isOrthogonalProjection_posSemidef hQ.one_sub)) (by
      rw [trace_mul_comm, Matrix.trace_traceAdjointMap_mul, hρfix, Matrix.sub_mul, Matrix.one_mul,
        hρ.supportProj_mul_self, sub_self, trace_zero])
  rw [map_sub, isTracePreservingMap_iff_traceAdjointMap_one.mp hTP, Matrix.mul_sub, Matrix.mul_one,
    sub_eq_zero] at h
  rw [← h, hQ.2]

/-- **Wolf Corollary 6.6, Equation (6.61).**

Let `T` be positive and trace preserving, with Schwarz trace adjoint, and let
`Q` be the support projection of a positive-semidefinite stationary matrix
`ρ`. Then
`{Y ∈ Q M_D(ℂ) Q | Q T*(Y) Q = Y}` is a star-subalgebra of the corner
algebra `Q M_D(ℂ) Q`.

Wolf chooses `ρ` of maximum rank. The proof only uses that
`ρ` is positive semidefinite and stationary, so this statement strengthens the
choice of support while retaining exactly the source hypotheses on `T`. No
complete positivity or Kraus representation is assumed. -/
noncomputable def stationaryCornerAdjointFixedPointsStarSubalgebra
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hTP : IsTracePreservingMap T)
    (hSchwarz : IsSchwarzMap (Matrix.traceAdjointMap T))
    {ρ : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ) :
    StarSubalgebra ℂ hρ.SupportCorner where
  carrier := {Y | hρ.supportProj * Matrix.traceAdjointMap T Y.val * hρ.supportProj = Y.val}
  mul_mem' := stationaryCornerAdjointFixed_mul hT hSchwarz hρ hρfix
  add_mem' {X Y} hX hY := by
    change _ * Matrix.traceAdjointMap T (X.val + Y.val) * _ = X.val + Y.val
    rw [map_add, Matrix.mul_add, Matrix.add_mul, hX, hY]
  algebraMap_mem' c := by
    change _ * Matrix.traceAdjointMap T (c • hρ.supportProj) * _ = c • hρ.supportProj
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul,
      stationaryCornerAdjointFixed_one hT hTP hρ hρfix]
  star_mem' := by exact stationaryCornerAdjointFixed_star hT hρ

/-- Membership in the source-general corner fixed-point star-algebra is exactly
the displayed condition `Q T*(Y) Q = Y` of Wolf Equation (6.61). -/
@[simp] theorem mem_stationaryCornerAdjointFixedPointsStarSubalgebra
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hTP : IsTracePreservingMap T)
    (hSchwarz : IsSchwarzMap (Matrix.traceAdjointMap T))
    {ρ : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ) (Y : hρ.SupportCorner) :
    Y ∈ stationaryCornerAdjointFixedPointsStarSubalgebra hT hTP hSchwarz hρ hρfix ↔
      hρ.supportProj * Matrix.traceAdjointMap T Y.val * hρ.supportProj = Y.val :=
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
      r ≤ D ∧ Wᴴ * W = 1 ∧ W * Wᴴ = hρ.supportProj ∧
        (∀ k, 0 < dims k) ∧ (∀ k, 0 < mult k) ∧
        ∀ Y : Mat,
          (hρ.supportProj * Y * hρ.supportProj = Y ∧
            hρ.supportProj * Matrix.traceAdjointMap T Y *
              hρ.supportProj = Y) ↔
          ∃ B : ∀ k, Matrix (Fin (dims k)) (Fin (dims k)) ℂ,
            Y = W * Matrix.reindex e e
              (Matrix.blockDiagonal' fun k =>
                (1 : Matrix (Fin (mult k)) (Fin (mult k)) ℂ) ⊗ₖ B k) * Wᴴ := by
  classical
  obtain ⟨r, V, hV, hVrange⟩ :=
    (hρ.isOrthogonalProjection_supportProj).exists_range_isometry
  -- The fixed points in the coordinates of the support form a star-subalgebra of `M_r(ℂ)`.
  let A : StarSubalgebra ℂ (Matrix (Fin r) (Fin r) ℂ) :=
    { carrier := {X | hρ.supportProj * Matrix.traceAdjointMap T (V * X * Vᴴ) *
        hρ.supportProj = V * X * Vᴴ}
      mul_mem' {X Y} hX hY := by
        have h := stationaryCornerAdjointFixed_mul hT hSchwarz hρ hρfix hX hY
        rwa [show V * X * Vᴴ * (V * Y * Vᴴ) = V * (X * (Vᴴ * V) * Y) * Vᴴ by
          simp only [Matrix.mul_assoc], hV, Matrix.mul_one] at h
      add_mem' {X Y} hX hY := by
        change _ * Matrix.traceAdjointMap T (V * (X + Y) * Vᴴ) * _ = V * (X + Y) * Vᴴ
        rw [Matrix.mul_add, Matrix.add_mul, map_add, Matrix.mul_add, Matrix.add_mul, hX, hY]
      algebraMap_mem' c := by
        change _ * Matrix.traceAdjointMap T (V * algebraMap ℂ _ c * Vᴴ) * _ =
          V * algebraMap ℂ _ c * Vᴴ
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          hVrange, map_smul, Matrix.mul_smul, Matrix.smul_mul,
          stationaryCornerAdjointFixed_one hT hTP hρ hρfix]
      star_mem' {X} hX := by
        have h := stationaryCornerAdjointFixed_star hT hρ hX
        rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          ← Matrix.mul_assoc] at h }
  obtain ⟨n, dims, mult, e, U, hUmem, hdims, hmult, hU⟩ := A.exists_unitary_conj_blockDiagonal_iff
  have hU1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hUmem
  have hU2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hUmem
  have hWtW : (V * U)ᴴ * (V * U) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
    exact hU1
  have hmem (X : Matrix (Fin r) (Fin r) ℂ) : X ∈ A ↔ hρ.supportProj *
      Matrix.traceAdjointMap T (V * X * Vᴴ) * hρ.supportProj = V * X * Vᴴ := Iff.rfl
  refine ⟨r, n, dims, mult, e, V * U, by simpa using IsIsometry.card_le V hV, hWtW, ?_, hdims,
    hmult, fun Y => ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, ← star_eq_conjTranspose U, hU2,
      Matrix.one_mul, hVrange]
  · have hconj (M : Matrix (Fin r) (Fin r) ℂ) :
        V * U * M * (V * U)ᴴ = V * (U * M * star U) * Vᴴ := by
      simp only [conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc]
    constructor
    · rintro ⟨hYQ, hY⟩
      have hYV : V * (Vᴴ * Y * V) * Vᴴ = Y := by
        conv_rhs => rw [← hYQ, ← hVrange]
        simp only [Matrix.mul_assoc]
      obtain ⟨B, hB⟩ := (hU _).1 ((hmem (Vᴴ * Y * V)).2 (by rw [hYV, hY]))
      refine ⟨B, ?_⟩
      rw [← hB, hconj, show U * (star U * (Vᴴ * Y * V) * U) * star U =
        (U * star U) * (Vᴴ * Y * V) * (U * star U) by simp only [Matrix.mul_assoc], hU2,
        Matrix.one_mul, Matrix.mul_one, hYV]
    · rintro ⟨B, rfl⟩
      rw [hconj]
      refine ⟨?_, (hmem _).1 ((hU _).2 ⟨B, ?_⟩)⟩
      · rw [← hVrange]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
      · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1, Matrix.one_mul, Matrix.mul_assoc, hU1,
          Matrix.mul_one]

end IsPositiveMap
