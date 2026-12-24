/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Hermitian.OrthogonalProjection
public import QICLean.Analysis.Projection.PosSemidefSupport
public import QICLean.Channel.FixedPoint.MeanErgodic.MeanErgodicProjection
public import QICLean.Analysis.Support.InverseSandwich
public import QICLean.Analysis.Order.DensityMatrix
import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import QICLean.Channel.FixedPoint.Stationary.MaximalSupportBasic
import QICLean.Channel.FixedPoint.MeanErgodic.MeanErgodicAdjoint
import QICLean.Channel.Schwarz.TwoPositive
import QICLean.Analysis.Support.Compression
import QICLean.Analysis.Support.MarginalSupport
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Restriction to the support of a stationary positive matrix

Let `T` be a positive trace-preserving endomorphism of a full matrix algebra and let
`ρ` be a positive semidefinite fixed point.  The support of `ρ` is a stationary
subspace: every matrix supported on this subspace is mapped to another matrix supported
there.  Consequently, compression along an isometry onto this support is again positive
and trace-preserving, and extension by zero intertwines the compressed and ambient maps.

Maximality of the support of `ρ` is not needed here.  Taking
`ρ = T∞(1)` from `IsPositiveMap.exists_maximalSupport_fixedPoint` gives the support used
in Wolf's subsequent fixed-space reduction.

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Proposition 6.10 and
  “Restriction to full rank fixed points,” local source
  `Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1241--1258 and
  1306--1336, especially Eqs. (6.51)--(6.52).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius ComplexOrder MatrixOrder BigOperators
open Matrix

namespace IsPositiveMap

variable {D n : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- The support projection of a positive semidefinite matrix is dominated by a
positive scalar multiple of the matrix.

This is the finite-dimensional order estimate used in Wolf, Proposition 6.10:
after compression to the support, the matrix is positive definite, so its least
eigenvalue gives the required scalar. -/
theorem exists_supportProj_le_smul {ρ : Mat} (hρ : ρ.PosSemidef) :
    ∃ c : ℂ, 0 ≤ c ∧ hρ.supportProj ≤ c • ρ := by
  classical
  have hinv := hρ.supportInv_posSemidef
  refine ⟨hρ.supportInv.trace, hinv.trace_nonneg, sub_nonneg.1 (PosSemidef.nonneg ?_)⟩
  have h := hinv.trace_smul_one_sub_self_posSemidef.conjTranspose_mul_mul_same
    (hρ.isHermitian.cfc Real.sqrt)
  rwa [hρ.cfc_sqrt_isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hρ.cfc_sqrt_mul_self, PosSemidef.supportInv,
    ← Matrix.mul_assoc, hρ.cfc_sqrt_mul_supportInvSqrt, Matrix.mul_assoc,
    hρ.supportInvSqrt_mul_cfc_sqrt, hρ.supportProj_idem] at h

/-- A positive semidefinite matrix supported on an orthogonal projection is dominated by its
trace times that projection. -/
private theorem le_trace_smul_of_supported {A Q : Mat} (hA : A.PosSemidef)
    (hQ : IsOrthogonalProjection Q) (hAQ : Q * A * Q = A) : A ≤ A.trace • Q := by
  have h := hA.trace_smul_one_sub_self_posSemidef.conjTranspose_mul_mul_same Q
  rw [hQ.1.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hQ.2, hAQ] at h
  exact sub_nonneg.1 h.nonneg

/-- If `0 ≤ A ≤ c B` and a positive map `T` sends `B` into the corner of a projection `Q`, then
it sends `A` into the same corner: `0 ≤ T A ≤ c T B`, so the kernel of `T A` contains that of
`T B`. -/
private theorem map_supported_of_le_smul {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    {A B Q : Mat} (hA : A.PosSemidef) (hQ : IsOrthogonalProjection Q) {c : ℂ}
    (hAB : A ≤ c • B) (hB : Q * T B * Q = T B) : Q * T A * Q = T A := by
  have hTA : (T A).PosSemidef := hT A hA
  have hle : T A ≤ c • T B := by
    have h := hT _ (sub_nonneg.2 hAB).posSemidef
    rw [map_sub, map_smul] at h
    exact sub_nonneg.1 h.nonneg
  have hQ0 : Q * (1 - Q) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hQ.2, sub_self]
  have h0 : T A * (1 - Q) = 0 := by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    refine hTA.mulVec_eq_zero_of_le hle _ ?_
    rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← hB, Matrix.mul_assoc _ Q, hQ0,
      Matrix.mul_zero, Matrix.zero_mulVec, smul_zero]
  have hR : T A * Q = T A := by
    rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm] at h0
  have hL := congrArg Matrix.conjTranspose hR
  rw [Matrix.conjTranspose_mul, hTA.isHermitian.eq, hQ.1.eq] at hL
  rw [hL, hR]

/-- Let `ρ` be positive semidefinite and let `Q` be its support projection.  If a
positive map `T` sends `ρ` into the corner `Q M_D Q`, then it sends every
positive semidefinite matrix in that corner back into the same corner.

This is the order-theoretic support argument used in the implication
`(1) → (2)` of Wolf Theorem 6.2.  Complete positivity is not used. -/
theorem map_posSemidef_supported_on_support_of_map
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    {ρ A : Mat} (hρ : ρ.PosSemidef)
    (hTρsupport :
      hρ.supportProj * T ρ * hρ.supportProj = T ρ)
    (hA : A.PosSemidef)
    (hAsupport : hρ.supportProj * A * hρ.supportProj = A) :
    hρ.supportProj * T A * hρ.supportProj = T A := by
  obtain ⟨c, _, hc⟩ := exists_supportProj_le_smul hρ
  refine map_supported_of_le_smul hT hA hρ.isOrthogonalProjection_supportProj
    (c := A.trace * c) ?_ hTρsupport
  rw [← smul_smul]
  exact (le_trace_smul_of_supported hA hρ.isOrthogonalProjection_supportProj hAsupport).trans
    (smul_le_smul_of_nonneg_left hc hA.trace_nonneg)

/-- **Wolf Proposition 6.10, positive-input form.** Let `ρ` be a positive
semidefinite fixed point of a positive map `T`, and let `Q` be
the support projection of `ρ`.  If a positive semidefinite matrix `A` is
supported on `Q`, then `T A` is supported on `Q`.

The proof is purely an order argument.  One has `A ≤ tr(A) Q`, while `Q` is
bounded above by a positive scalar multiple of `ρ`.  Positivity and `T ρ = ρ`
therefore place `T A` below a scalar multiple of `ρ`, so the support projection
of `ρ` absorbs `T A`. Trace preservation is not used in this support
invariance step.

Source: Wolf, Proposition 6.10; local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1241--1258. -/
theorem map_posSemidef_supported_on_fixedPoint_support
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    {ρ A : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ)
    (hA : A.PosSemidef)
    (hAsupport : hρ.supportProj * A * hρ.supportProj = A) :
    hρ.supportProj * T A * hρ.supportProj = T A := by
  apply map_posSemidef_supported_on_support_of_map hT hρ
  · rw [hρfix, hρ.supportProj_mul_self, hρ.mul_supportProj_self]
  · exact hA
  · exact hAsupport

/-- A linear map that preserves the positive semidefinite matrices in the corner of a projection
preserves the whole corner, since positive semidefinite matrices span. -/
private theorem map_supported_of_forall_posSemidef {T : Mat →ₗ[ℂ] Mat} {Q X : Mat}
    (hQ : IsOrthogonalProjection Q)
    (h : ∀ A : Mat, A.PosSemidef → Q * A * Q = A → Q * T A * Q = T A) (hX : Q * X * Q = X) :
    Q * T X * Q = T X := by
  let C : Mat →ₗ[ℂ] Mat := LinearMap.mulLeft ℂ Q ∘ₗ LinearMap.mulRight ℂ Q
  have hC (B : Mat) : C B = Q * B * Q := (Matrix.mul_assoc Q B Q).symm
  have hT : C ∘ₗ T ∘ₗ C = T ∘ₗ C := Matrix.linearMap_ext_of_posSemidef fun B hB => by
    have hCB : (C B).PosSemidef := by
      simpa only [hC, hQ.1.eq] using hB.conjTranspose_mul_mul_same Q
    refine (hC _).trans (h _ hCB ?_)
    rw [hC, show Q * (Q * B * Q) * Q = (Q * Q) * B * (Q * Q) by
      simp only [Matrix.mul_assoc], hQ.2]
  simpa only [LinearMap.comp_apply, hC, hX] using LinearMap.congr_fun hT X

/-- Let `ρ` be positive semidefinite and let `Q` be its support projection.  If
a positive map `T` sends `ρ` into the corner `Q M_D Q`, then it sends every
matrix in that corner back into the same corner.

The positive-input order argument is extended linearly by writing an arbitrary
matrix as a complex linear combination of four positive matrices.  No complete
positivity, Schwarz inequality, or multiplicative property is used.  This is
the support argument in Wolf Theorem 6.2, lines 570--579. -/
theorem map_supported_on_support_of_map
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    {ρ X : Mat} (hρ : ρ.PosSemidef)
    (hTρsupport :
      hρ.supportProj * T ρ * hρ.supportProj = T ρ)
    (hXsupport : hρ.supportProj * X * hρ.supportProj = X) :
    hρ.supportProj * T X * hρ.supportProj = T X := by
  exact map_supported_of_forall_posSemidef hρ.isOrthogonalProjection_supportProj
    (fun _ hA h ↦ map_posSemidef_supported_on_support_of_map hT hρ hTρsupport hA h) hXsupport

/-- If a positive map sends an orthogonal projection `P` into the corner
`P M_D P`, then it preserves the whole corner.

This is the projection form of the support argument in Wolf Theorem 6.2.  It
uses only positivity: a positive matrix `A` of the corner satisfies `A ≤ tr(A) P`. -/
theorem map_supported_on_projection_of_map_projection_supported
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    {P X : Mat} (hP : IsOrthogonalProjection P)
    (hTPsupport : P * T P * P = T P)
    (hXsupport : P * X * P = X) :
    P * T X * P = T X := by
  exact map_supported_of_forall_posSemidef hP
    (fun _ hA h ↦ map_supported_of_le_smul hT hA hP (le_trace_smul_of_supported hA hP h)
      hTPsupport) hXsupport

/-- If the positive matrix `T P` has zero trace on the orthogonal complement
of a projection `P`, then `T P` is supported on `P`.

This is the order-theoretic implication used in Wolf's trace-adjoint proof of
irreducibility: positivity turns the scalar condition
`tr ((1 - P) T(P)) = 0` into corner support. -/
theorem map_projection_supported_of_trace_complement_map_projection_eq_zero
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    {P : Mat} (hP : IsOrthogonalProjection P)
    (htrace : Matrix.trace ((1 - P) * T P) = 0) :
    P * T P * P = T P := by
  have hPpsd : P.PosSemidef := isOrthogonalProjection_posSemidef hP
  have hTPpsd : (T P).PosSemidef := hT P hPpsd
  have hcomplement_zero : (1 - P) * T P = 0 :=
    hTPpsd.proj_mul_eq_zero_of_trace_eq_zero hP.one_sub.1 hP.one_sub.2 htrace
  have hleft : P * T P = T P := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hcomplement_zero
    exact hcomplement_zero.symm
  have hright : T P * P = T P := by
    have h := congrArg Matrix.conjTranspose hleft
    simpa [Matrix.conjTranspose_mul, hP.1.eq, hTPpsd.isHermitian.eq] using h
  rw [hleft, hright]

/-- **Wolf Eq. (6.52), support form.** If `ρ` is a positive semidefinite fixed
point of a positive map `T`, then every matrix supported on `supp ρ` is mapped
to another matrix supported there.

Source: Wolf, “Restriction to full rank fixed points,” Eq. (6.52); local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1321--1333. -/
theorem map_supported_on_fixedPoint_support
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    {ρ X : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ)
    (hXsupport : hρ.supportProj * X * hρ.supportProj = X) :
    hρ.supportProj * T X * hρ.supportProj = T X := by
  apply map_supported_on_support_of_map hT hρ
  · rw [hρfix, hρ.supportProj_mul_self, hρ.mul_supportProj_self]
  · exact hXsupport

/-- A density matrix lies below an orthogonal projection exactly when its expectation in that
projection is one. -/
private theorem density_le_projection_iff {A Q : Mat} (hA : A ∈ densityMatrices D)
    (hQ : IsOrthogonalProjection Q) : A ≤ Q ↔ (Q * A).trace = 1 := by
  have hP := isOrthogonalProjection_posSemidef hQ.one_sub
  have hPA : ((1 - Q) * A).trace = 1 - (Q * A).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, hA.2]
  constructor
  · intro h
    have h1 := hP.trace_mul_nonneg hA.1
    have h2 := hP.trace_mul_nonneg (sub_nonneg.2 h).posSemidef
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, hQ.2, sub_self, zero_sub, trace_neg,
      neg_nonneg] at h2
    exact (sub_eq_zero.1 (hPA ▸ le_antisymm h2 h1)).symm
  · intro h
    have h0 := hA.1.proj_mul_eq_zero_of_trace_eq_zero hQ.one_sub.1 hQ.one_sub.2
      (by rw [hPA, h, sub_self])
    have hL : Q * A = A := by
      rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at h0
    have hR := congrArg Matrix.conjTranspose hL
    rw [Matrix.conjTranspose_mul, hA.1.isHermitian.eq, hQ.1.eq] at hR
    simpa only [hA.2, one_smul] using le_trace_smul_of_supported hA.1 hQ (by rw [hL, hR])

/-- A positive trace-preserving map sends density matrices to density
matrices. -/
private theorem map_mem_densityMatrices
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hTP : IsTracePreservingMap T) {A : Mat} (hA : A ∈ densityMatrices D) :
    T A ∈ densityMatrices D :=
  ⟨hT A hA.1, by rw [hTP A, hA.2]⟩

/-- **Wolf Proposition 6.10, displayed trace identity.** Let `Q` be the
support projection of a stationary density matrix `σ` for a positive
trace-preserving map `T`. Then the part of `T Q` on the orthogonal complement of `Q` has zero
trace:
`tr ((1 - Q) * T Q) = 0`.

Source: Wolf, Proposition 6.10; local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1241--1257. -/
theorem trace_one_sub_stationaryProj_mul_map_stationaryProj_eq_zero
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    {σ : Mat} (hσ : σ ∈ densityMatrices D) (hσfix : T σ = σ) :
    let Q := (hσ.1).supportProj
    Matrix.trace ((1 - Q) * T Q) = 0 := by
  have hQ := hσ.1.isOrthogonalProjection_supportProj
  have h := map_posSemidef_supported_on_fixedPoint_support hT hσ.1 hσfix
    (isOrthogonalProjection_posSemidef hQ) (by rw [hQ.2, hQ.2])
  dsimp only
  rw [← h, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ.2, sub_self,
    trace_zero]

/-- **Wolf Proposition 6.10, Equation (6.50).** Let `Q` be the support
projection of a stationary density matrix `σ` for a positive
trace-preserving map `T`. Every density matrix `ρ` satisfying `ρ ≤ Q` also
satisfies `T ρ ≤ Q`.

Source: Wolf, Proposition 6.10, Equation (6.50); local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1241--1257. -/
theorem map_density_le_stationaryProj
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hTP : IsTracePreservingMap T)
    {σ : Mat} (hσ : σ ∈ densityMatrices D) (hσfix : T σ = σ)
    {ρ : Mat} (hρ : ρ ∈ densityMatrices D)
    (hρQ : ρ ≤ (hσ.1).supportProj) :
    T ρ ≤ (hσ.1).supportProj := by
  have hQ := hσ.1.isOrthogonalProjection_supportProj
  obtain ⟨c, _, hc⟩ := exists_supportProj_le_smul hσ.1
  have h := le_trace_smul_of_supported (hT ρ hρ.1) hQ <|
    map_supported_of_le_smul hT hρ.1 hQ (hρQ.trans hc)
      (by rw [hσfix, hσ.1.supportProj_mul_self, hσ.1.mul_supportProj_self])
  rwa [hTP ρ, hρ.2, one_smul] at h

/-- **Wolf Proposition 6.11 (stationary subspaces II).** For a positive
trace-preserving map `T` and a Hermitian projection `Q`, preservation of every
density matrix below `Q` is equivalent to the sub-harmonic inequality
`Q ≤ T*(Q)`.

Source: Wolf, Proposition 6.11; local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1262--1285. -/
theorem map_density_le_projection_iff_le_traceAdjointMap
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (hTP : IsTracePreservingMap T) {Q : Mat}
    (hQ : IsOrthogonalProjection Q) :
    (∀ ρ : Mat, ρ ∈ densityMatrices D → ρ ≤ Q → T ρ ≤ Q) ↔
      Q ≤ Matrix.traceAdjointMap T Q := by
  have hQpsd := isOrthogonalProjection_posSemidef hQ
  constructor
  · intro h
    set B := Matrix.traceAdjointMap T (1 - Q) with hB
    have hBQ : Matrix.traceAdjointMap T Q = 1 - B := by
      rw [hB, map_sub, isTracePreservingMap_iff_traceAdjointMap_one.mp hTP, sub_sub_cancel]
    have hBpsd : B.PosSemidef :=
      hT.traceAdjointMap _ (isOrthogonalProjection_posSemidef hQ.one_sub)
    have hQB : Q * B = 0 := by
      rcases eq_or_ne Q 0 with rfl | hQ0
      · exact Matrix.zero_mul _
      have hq := hQpsd.inv_trace_smul_mem_densityMatrices hQ0
      have hqQ : Q.trace⁻¹ • Q ≤ Q := (density_le_projection_iff hq hQ).2 <| by
        rw [Matrix.mul_smul, hQ.2, hq.2]
      have hTq := (density_le_projection_iff (map_mem_densityMatrices hT hTP hq) hQ).1
        (h _ hq hqQ)
      refine hBpsd.proj_mul_eq_zero_of_trace_eq_zero hQ.1 hQ.2 ?_
      have h0 : (B * (Q.trace⁻¹ • Q)).trace = 0 := by
        rw [hB, Matrix.trace_traceAdjointMap_mul, Matrix.sub_mul, Matrix.one_mul, trace_sub, hTq,
          hTP, hq.2, sub_self]
      rw [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_eq_zero] at h0
      rw [trace_mul_comm]
      exact h0.resolve_left (inv_ne_zero fun h ↦ hQ0 (hQpsd.trace_eq_zero_iff.1 h))
    have hQB' := congrArg Matrix.conjTranspose hQB
    rw [Matrix.conjTranspose_mul, hBpsd.isHermitian.eq, hQ.1.eq, Matrix.conjTranspose_zero] at hQB'
    -- Compress `0 ≤ T*(Q) = 1 - B` by `1 - Q`.
    have hc := (hT.traceAdjointMap Q hQpsd).conjTranspose_mul_mul_same (1 - Q)
    rw [hQ.one_sub.1.eq, hBQ, show (1 - Q) * (1 - B) * (1 - Q) = 1 - B - Q by
      noncomm_ring
      simp only [hQB, hQB', hQ.2, Matrix.mul_zero]
      abel, ← hBQ] at hc
    exact sub_nonneg.1 hc.nonneg
  · intro h ρ hρ hρQ
    have hTρ := map_mem_densityMatrices hT hTP hρ
    refine (density_le_projection_iff hTρ hQ).2 (le_antisymm ?_ ?_)
    · have h1 := (isOrthogonalProjection_posSemidef hQ.one_sub).trace_mul_nonneg hTρ.1
      rwa [Matrix.sub_mul, Matrix.one_mul, trace_sub, hTρ.2, sub_nonneg] at h1
    · have h1 := (sub_nonneg.2 h).posSemidef.trace_mul_nonneg hρ.1
      rwa [Matrix.sub_mul, trace_sub, (density_le_projection_iff hρ hQ).1 hρQ,
        Matrix.trace_traceAdjointMap_mul, sub_nonneg] at h1

/-- Compression of a linear map along an isometric inclusion. -/
noncomputable def stationarySupportCompression
    (T : Mat →ₗ[ℂ] Mat) (V : Matrix (Fin D) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun Y := Vᴴ * T (V * Y * Vᴴ) * V
  map_add' X Y := by
    rw [Matrix.mul_add, Matrix.add_mul, T.map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    simp [Matrix.mul_smul, Matrix.smul_mul]

@[simp]
theorem stationarySupportCompression_apply
    (T : Mat →ₗ[ℂ] Mat) (V : Matrix (Fin D) (Fin n) ℂ)
    (Y : Matrix (Fin n) (Fin n) ℂ) :
    stationarySupportCompression T V Y = Vᴴ * T (V * Y * Vᴴ) * V := by
  rfl

/-- **Wolf Eq. (6.52), isometric form.** Extension by zero intertwines the
compression of `T` to the support of a stationary positive matrix with `T`.

Source: Wolf, “Restriction to full rank fixed points,” Eq. (6.52); local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1321--1333. -/
theorem stationarySupportCompression_intertwine
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    {ρ : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ)
    (V : Matrix (Fin D) (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (hVrange : V * Vᴴ = hρ.supportProj)
    (Y : Matrix (Fin n) (Fin n) ℂ) :
    T (V * Y * Vᴴ) = V * stationarySupportCompression T V Y * Vᴴ := by
  let Q : Mat := hρ.supportProj
  have hZsupport : Q * (V * Y * Vᴴ) * Q = V * Y * Vᴴ := by
    dsimp [Q]
    rw [← hVrange]
    calc
      (V * Vᴴ) * (V * Y * Vᴴ) * (V * Vᴴ) =
          V * ((Vᴴ * V) * Y * (Vᴴ * V)) * Vᴴ := by
            simp only [Matrix.mul_assoc]
      _ = V * Y * Vᴴ := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  have hTZsupport := map_supported_on_fixedPoint_support hT hρ hρfix
    (by simpa [Q] using hZsupport)
  calc
    T (V * Y * Vᴴ) = Q * T (V * Y * Vᴴ) * Q := by
      simpa [Q] using hTZsupport.symm
    _ = (V * Vᴴ) * T (V * Y * Vᴴ) * (V * Vᴴ) := by rw [hVrange]
    _ = V * (Vᴴ * T (V * Y * Vᴴ) * V) * Vᴴ := by
      simp only [Matrix.mul_assoc]
    _ = V * stationarySupportCompression T V Y * Vᴴ := rfl

/-- The compression of a positive map to the support of a stationary positive
matrix is positive.

Source: Wolf, “Restriction to full rank fixed points”; local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1321--1326. -/
theorem stationarySupportCompression_isPositiveMap
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (V : Matrix (Fin D) (Fin n) ℂ) :
    IsPositiveMap (stationarySupportCompression T V) := by
  intro Y hY
  have hVY : (V * Y * Vᴴ).PosSemidef := hY.mul_mul_conjTranspose_same V
  have hTVY : (T (V * Y * Vᴴ)).PosSemidef := hT _ hVY
  have hcompressed := hTVY.mul_mul_conjTranspose_same Vᴴ
  simpa [stationarySupportCompression, Matrix.conjTranspose_conjTranspose] using hcompressed

/-- The compression of a positive trace-preserving map to the support of a
stationary positive matrix is trace-preserving.

Source: Wolf, “Restriction to full rank fixed points”; local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1326--1333. -/
theorem stationarySupportCompression_isTracePreservingMap
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T) (hTP : IsTracePreservingMap T)
    {ρ : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ)
    (V : Matrix (Fin D) (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (hVrange : V * Vᴴ = hρ.supportProj) :
    IsTracePreservingMap (stationarySupportCompression T V) := by
  intro Y
  let T' := stationarySupportCompression T V
  have hintertwine :=
    stationarySupportCompression_intertwine
      hT hρ hρfix V hV hVrange Y
  have hext_trace (Z : Matrix (Fin n) (Fin n) ℂ) :
      Matrix.trace (V * Z * Vᴴ) = Matrix.trace Z := by
    calc
      Matrix.trace (V * Z * Vᴴ) = Matrix.trace (Vᴴ * (V * Z)) :=
        Matrix.trace_mul_comm (V * Z) Vᴴ
      _ = Matrix.trace Z := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  calc
    Matrix.trace (T' Y) = Matrix.trace (V * T' Y * Vᴴ) := (hext_trace (T' Y)).symm
    _ = Matrix.trace (T (V * Y * Vᴴ)) := by rw [hintertwine]
    _ = Matrix.trace (V * Y * Vᴴ) := hTP _
    _ = Matrix.trace Y := hext_trace Y

/-- Compression to the support of a stationary positive matrix preserves both
positivity and trace preservation, and extension by zero intertwines it with
the ambient map.

Source: Wolf, “Restriction to full rank fixed points”; local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1306--1333. -/
theorem stationarySupportCompression_isPositiveMap_and_isTracePreservingMap
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T) (hTP : IsTracePreservingMap T)
    {ρ : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ)
    (V : Matrix (Fin D) (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (hVrange : V * Vᴴ = hρ.supportProj) :
    IsPositiveMap (stationarySupportCompression T V) ∧
      IsTracePreservingMap (stationarySupportCompression T V) ∧
      ∀ Y : Matrix (Fin n) (Fin n) ℂ,
        T (V * Y * Vᴴ) = V * stationarySupportCompression T V Y * Vᴴ :=
  ⟨stationarySupportCompression_isPositiveMap hT V,
    stationarySupportCompression_isTracePreservingMap
      hT hTP hρ hρfix V hV hVrange,
    stationarySupportCompression_intertwine
      hT hρ hρfix V hV hVrange⟩

/-- The compression to the support of a positive stationary matrix has a
positive-definite fixed point, namely the compression of that matrix.

Source: Wolf, “Restriction to full rank fixed points”; local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1333--1336. -/
theorem exists_posDef_fixedPoint_stationarySupportCompression
    {T : Mat →ₗ[ℂ] Mat} {ρ : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ)
    (V : Matrix (Fin D) (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (hVrange : V * Vᴴ = hρ.supportProj) :
    ∃ σ : Matrix (Fin n) (Fin n) ℂ,
      σ.PosDef ∧ stationarySupportCompression T V σ = σ := by
  let σ : Matrix (Fin n) (Fin n) ℂ := Vᴴ * ρ * V
  have hσpd : σ.PosDef := by
    have h := Matrix.PosSemidef.compression_on_support_posDef
      (D := D) (ρ := ρ) hρ (k := n) (V := Vᴴ)
      (by simpa [Matrix.conjTranspose_conjTranspose] using hV)
      (by simpa [Matrix.conjTranspose_conjTranspose]
        using hVrange)
    simpa [σ, Matrix.conjTranspose_conjTranspose] using h
  refine ⟨σ, hσpd, ?_⟩
  have hρsupport : hρ.supportProj * ρ * hρ.supportProj = ρ := by
    rw [hρ.supportProj_mul_self, hρ.mul_supportProj_self]
  change Vᴴ * T (V * (Vᴴ * ρ * V) * Vᴴ) * V = Vᴴ * ρ * V
  rw [show V * (Vᴴ * ρ * V) * Vᴴ = ρ by
    calc
      V * (Vᴴ * ρ * V) * Vᴴ = (V * Vᴴ) * ρ * (V * Vᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = hρ.supportProj * ρ * hρ.supportProj := by rw [hVrange]
      _ = ρ := hρsupport, hρfix]

/-- **Wolf Eq. (6.51).** Suppose the support projection `Q` of the stationary
positive matrix `ρ` carries every fixed point of `T`.  Then the fixed points of
`T` are exactly the fixed points of the compressed map, extended by zero on
the orthogonal complement of `Q`.

For the canonical choice `ρ = T∞(1)`, the support hypothesis is supplied by
`IsPositiveMap.exists_maximalSupport_fixedPoint`.  Thus the theorem states the
complementary zero summand without imposing an additional property on `T`.

Source: Wolf, “Restriction to full rank fixed points,” Eq. (6.51); local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1306--1336.

**Scope restriction (supported fixed space):** this auxiliary statement takes
the support property of every fixed point as a hypothesis. The source-faithful
choice `ρ = T∞(1)` and the derivation of that property are packaged in
`exists_maximalSupportCompression`. The distinction is recorded in
`docs/paper-gaps/wolf_theorem6_14_fixed_point_projection_gap.tex`. -/
theorem fixedPoint_iff_exists_fixedPoint_stationarySupportCompression
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    {ρ : Mat} (hρ : ρ.PosSemidef) (hρfix : T ρ = ρ)
    (hmax : ∀ X : Mat, T X = X →
      hρ.supportProj * X * hρ.supportProj = X)
    (V : Matrix (Fin D) (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (hVrange : V * Vᴴ = hρ.supportProj) (X : Mat) :
    T X = X ↔ ∃ Y : Matrix (Fin n) (Fin n) ℂ,
      stationarySupportCompression T V Y = Y ∧ X = V * Y * Vᴴ := by
  constructor
  · intro hXfix
    let Y : Matrix (Fin n) (Fin n) ℂ := Vᴴ * X * V
    have hXsupport := hmax X hXfix
    have hXeq : X = V * Y * Vᴴ := by
      calc
        X = hρ.supportProj * X * hρ.supportProj := hXsupport.symm
        _ = (V * Vᴴ) * X * (V * Vᴴ) := by rw [hVrange]
        _ = V * (Vᴴ * X * V) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * Y * Vᴴ := rfl
    refine ⟨Y, ?_, hXeq⟩
    change Vᴴ * T (V * (Vᴴ * X * V) * Vᴴ) * V = Vᴴ * X * V
    rw [← hXeq, hXfix]
  · rintro ⟨Y, hYfix, rfl⟩
    rw [stationarySupportCompression_intertwine
      hT hρ hρfix V hV hVrange Y, hYfix]

/-- The canonical maximal-support stationary point `T∞(1)`. -/
noncomputable def maximalSupportPoint
    (T : Mat →ₗ[ℂ] Mat) (hT : IsPositiveMap T) (hTP : IsTracePreservingMap T) : Mat :=
  LinearMap.meanErgodicProjection (𝕜 := ℂ)
    (E := Matrix (Fin D) (Fin D) ℂ) T
    (hT.hasBoundedOrbits_of_tracePreserving hTP) 1

/-- **Wolf restriction to full-rank fixed points, Eqs. (6.51)--(6.52).**
Let `T` be positive and trace preserving, set `ρ₀ = T∞(1)`, and restrict `T`
to the support of `ρ₀`. There is an isometric support coordinate map `V` for
which the compressed endomorphism is positive and trace preserving, extension
by zero intertwines it with `T`, and the compressed endomorphism has a
positive-definite fixed point. Moreover, every fixed point of `T` is uniquely
represented by extension of a compressed fixed point, so the complementary
summand vanishes.

No complete positivity, Schwarz inequality, multiplicativity, or unitality is
assumed.

Source: Wolf, “Restriction to full rank fixed points”; local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1306--1336,
especially Eqs. (6.51)--(6.52). -/
theorem exists_maximalSupportCompression
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T) (hTP : IsTracePreservingMap T) :
    let ρ₀ := maximalSupportPoint T hT hTP
    ∃ (hρ₀ : ρ₀.PosSemidef) (n : ℕ) (V : Matrix (Fin D) (Fin n) ℂ),
      T ρ₀ = ρ₀ ∧ Vᴴ * V = 1 ∧ V * Vᴴ = hρ₀.supportProj ∧
      IsPositiveMap (stationarySupportCompression T V) ∧
      IsTracePreservingMap (stationarySupportCompression T V) ∧
      (∀ Y : Matrix (Fin n) (Fin n) ℂ,
        T (V * Y * Vᴴ) = V * stationarySupportCompression T V Y * Vᴴ) ∧
      (∃ σ : Matrix (Fin n) (Fin n) ℂ,
        σ.PosDef ∧ stationarySupportCompression T V σ = σ) ∧
      ∀ X : Mat, T X = X ↔ ∃ Y : Matrix (Fin n) (Fin n) ℂ,
        stationarySupportCompression T V Y = Y ∧ X = V * Y * Vᴴ := by
  classical
  dsimp only
  let hbounded : LinearMap.HasBoundedOrbits T :=
    hT.hasBoundedOrbits_of_tracePreserving hTP
  let ρ₀ : Mat := maximalSupportPoint T hT hTP
  have hmaximal : ∃ hρ₀ : ρ₀.PosSemidef, T ρ₀ = ρ₀ ∧
      ∀ X : Mat, T X = X →
        hρ₀.supportProj * X * hρ₀.supportProj = X := by
    simpa only [ρ₀, maximalSupportPoint, hbounded] using
      hT.exists_maximalSupport_fixedPoint hTP
  obtain ⟨hρ₀, hρ₀fix, hmax⟩ := hmaximal
  obtain ⟨n, V, hV, hVrange⟩ :=
    IsOrthogonalProjection.exists_range_isometry
      (hρ₀.isOrthogonalProjection_supportProj)
  obtain ⟨hpositive, htrace, hintertwine⟩ :=
    stationarySupportCompression_isPositiveMap_and_isTracePreservingMap
      hT hTP hρ₀ hρ₀fix V hV hVrange
  have hfaithful := exists_posDef_fixedPoint_stationarySupportCompression
    hρ₀ hρ₀fix V hV hVrange
  have hfixed := fixedPoint_iff_exists_fixedPoint_stationarySupportCompression
    hT hρ₀ hρ₀fix hmax V hV hVrange
  exact ⟨hρ₀, n, V, hρ₀fix, hV, hVrange, hpositive, htrace,
    hintertwine, hfaithful, hfixed⟩

end IsPositiveMap
