/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
public import QICLean.Channel.FixedPoint.MeanErgodic.MeanErgodicProjection
public import QICLean.Analysis.Projection.PosSemidefSupport
public import QICLean.Channel.Schwarz.PositiveMapProperties
public import QICLean.Analysis.Support.InverseSandwich
public import QICLean.Algebra.Matrix.MatrixRankBaseChange
public import QICLean.Analysis.Order.DensityMatrix

/-!
# Maximal support for fixed points of positive maps

For a positive endomorphism with bounded orbits, the mean-ergodic image of the
identity is a positive semidefinite fixed point whose support contains every
fixed point.  The argument uses only positive-map and finite-dimensional
support-projection facts.  Trace preservation supplies bounded orbits as a
special case.

## Main declarations

* `IsPositiveMap.exists_maximalSupport_fixedPoint_of_hasBoundedOrbits` -- the
  bounded-orbit form of maximal support.
* `IsPositiveMap.exists_maximalSupport_fixedPoint` -- the trace-preserving
  specialization.
* `IsPositiveMap.maximalSupport_of_maximalRank`: maximum-rank stationary support for positive maps.

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Proposition 6.9,
  local source `Notes/WolfNoteTexSource/ch06_spectral_properties.tex`,
  lines 1214--1235.
-/

@[expose] public section

section MaximalSupportBasic

open scoped Matrix Matrix.Norms.Frobenius ComplexOrder MatrixOrder BigOperators
open Matrix Finset Complex

namespace IsPositiveMap

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- The mean-ergodic image of the identity has maximal support among the fixed
points of a positive endomorphism with bounded orbits.

Unlike the trace-preserving form of Wolf, Proposition 6.9, the support
argument needs only positivity and bounded orbits. -/
theorem exists_maximalSupport_fixedPoint_of_hasBoundedOrbits
    {T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hT : IsPositiveMap T) (hbounded : T.HasBoundedOrbits) :
    let ρ₀ := LinearMap.meanErgodicProjection (𝕜 := ℂ)
      (E := Matrix (Fin D) (Fin D) ℂ) T hbounded 1
    ∃ hρ₀ : ρ₀.PosSemidef, T ρ₀ = ρ₀ ∧
      ∀ X, T X = X → hρ₀.supportProj * X * hρ₀.supportProj = X := by
  classical
  dsimp only
  let P := LinearMap.meanErgodicProjection (𝕜 := ℂ)
    (E := Matrix (Fin D) (Fin D) ℂ) T hbounded
  let ρ₀ : Matrix (Fin D) (Fin D) ℂ := P 1
  have hPpos : IsPositiveMap P := hT.meanErgodicProjection_isPositiveMap hbounded
  have hρ₀psd : ρ₀.PosSemidef := hPpos 1 Matrix.PosSemidef.one
  have hPfixed (A : Matrix (Fin D) (Fin D) ℂ) (hA : T A = A) : P A = A :=
    hbounded.meanErgodicProjection_apply_eq_self_iff A |>.2 hA
  have hρ₀fix : T ρ₀ = ρ₀ := by
    apply (hbounded.meanErgodicProjection_apply_eq_self_iff ρ₀).1
    exact hbounded.meanErgodicProjection_apply_meanErgodicProjection 1
  refine ⟨hρ₀psd, hρ₀fix, ?_⟩
  intro X hXfix
  cases isEmpty_or_nonempty (Fin D) with
  | inl hD =>
      let := hD
      have hXzero : X = 0 := Subsingleton.elim _ _
      rw [hXzero, Matrix.mul_zero, Matrix.zero_mul]
  | inr hD =>
      let := hD
      have hbound (A : Matrix (Fin D) (Fin D) ℂ) (hA : A.PosSemidef) :
          P A ≤ A.trace • ρ₀ := by
        have hshift : (A.trace • (1 : Matrix (Fin D) (Fin D) ℂ) - A).PosSemidef :=
          hA.trace_smul_one_sub_self_posSemidef
        have himage := hPpos _ hshift
        change (P (A.trace • (1 : Matrix (Fin D) (Fin D) ℂ) - A)).PosSemidef at himage
        rw [P.map_sub, P.map_smul] at himage
        change (A.trace • ρ₀ - P A).PosSemidef at himage
        exact sub_nonneg.mp himage.nonneg
      have hsupported (A : Matrix (Fin D) (Fin D) ℂ) (hA : A.PosSemidef) :
          hρ₀psd.supportProj * P A * hρ₀psd.supportProj = P A := by
        have hPA : (P A).PosSemidef := hPpos A hA
        obtain ⟨hQA, hAQ⟩ := hPA.supportProj_absorb_of_le_smul hρ₀psd (hbound A hA)
        rw [Matrix.mul_assoc, hAQ, hQA]
      have h : (LinearMap.mulLeft ℂ hρ₀psd.supportProj ∘ₗ
          LinearMap.mulRight ℂ hρ₀psd.supportProj) ∘ₗ P = P :=
        Matrix.linearMap_ext_of_posSemidef fun A hA =>
          (Matrix.mul_assoc _ _ _).symm.trans (hsupported A hA)
      have hX := LinearMap.congr_fun h X
      rw [LinearMap.comp_apply, hPfixed X hXfix] at hX
      exact (Matrix.mul_assoc _ _ _).trans hX

/-- **Maximal support of fixed points.** Let $T$ be a positive trace-preserving
endomorphism and $T_\infty$ its mean-ergodic projection. Then
$\rho_0=T_\infty(\mathbf 1)$ is positive semidefinite and fixed by $T$, and its
support projection $Q_0$ satisfies $Q_0XQ_0=X$ for every fixed point $X$.

Source: Wolf, Proposition 6.9, local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1214--1235. -/
theorem exists_maximalSupport_fixedPoint
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T) (hTP : IsTracePreservingMap T) :
    let hbounded := hT.hasBoundedOrbits_of_tracePreserving hTP
    let ρ₀ := LinearMap.meanErgodicProjection (𝕜 := ℂ)
      (E := Matrix (Fin D) (Fin D) ℂ) T hbounded 1
    ∃ hρ₀ : ρ₀.PosSemidef, T ρ₀ = ρ₀ ∧
      ∀ X : Mat, T X = X → hρ₀.supportProj * X * hρ₀.supportProj = X := by
  dsimp only
  exact hT.exists_maximalSupport_fixedPoint_of_hasBoundedOrbits
    (hT.hasBoundedOrbits_of_tracePreserving hTP)
end IsPositiveMap

end MaximalSupportBasic

section AbstractMaximalRank

/-!
## Maximum-rank stationary support for positive maps

This file transfers the source-general maximal-support stationary point to
every maximum-rank stationary density matrix.  No Kraus representation or
complete positivity is used.

The result is the support prerequisite in Wolf Corollary 6.7: for every
maximum-rank stationary density matrix `rho`, every fixed point is supported
on `supp(rho)`.
-/

open scoped Matrix Matrix.Norms.Frobenius ComplexOrder MatrixOrder Topology
open Matrix

noncomputable section

namespace IsPositiveMap

variable {D : Nat}

local notation "Mat" => Matrix (Fin D) (Fin D) Complex

/-- The support of every maximum-rank stationary density matrix carries the
entire fixed-point space of a positive trace-preserving map.

This is the exact `every maximum rank` support step used in Wolf Corollary
6.7.  The kernel of `rho` contains that of the canonical maximal-support point
`rho0`; since the ranks agree, the two kernels, and hence the two support
projections, coincide. -/
theorem maximalSupport_of_maximalRank
    {T : Mat →ₗ[Complex] Mat} (hT : IsPositiveMap T)
    (hTP : IsTracePreservingMap T)
    {rho : Mat} (hrho : rho.PosSemidef) (hrhoFix : T rho = rho)
    (hrhoMax : ∀ sigma : Mat, sigma.PosSemidef → sigma.trace = 1 →
      T sigma = sigma → sigma.rank ≤ rho.rank) :
    ∀ X : Mat, T X = X →
      hrho.supportProj * X * hrho.supportProj = X := by
  classical
  obtain ⟨hrho0, hrho0Fix, hmax⟩ := hT.exists_maximalSupport_fixedPoint hTP
  set rho0 := LinearMap.meanErgodicProjection (𝕜 := ℂ) (E := Matrix (Fin D) (Fin D) ℂ) T
    (hT.hasBoundedOrbits_of_tracePreserving hTP) 1
  have hrank : rho0.rank ≤ rho.rank := by
    rcases eq_or_ne rho0 0 with h0 | h0
    · simp [h0]
    · have hd := hrho0.inv_trace_smul_mem_densityMatrices h0
      have hc : rho0.trace⁻¹ ≠ 0 :=
        inv_ne_zero fun h ↦ h0 (hrho0.trace_eq_zero_iff.1 h)
      rw [← rank_smul_of_mem_nonZeroDivisors rho0 (mem_nonZeroDivisors_of_ne_zero hc)]
      exact hrhoMax _ hd.1 hd.2 (by rw [T.map_smul, hrho0Fix])
  have hker0 (v : Fin D → ℂ) (hv : rho0 *ᵥ v = 0) : rho *ᵥ v = 0 := by
    rw [← hmax rho hrhoFix, ← Matrix.mulVec_mulVec,
      hrho0.supportProj_mulVec_eq_zero_of_mulVec_eq_zero v hv, Matrix.mulVec_zero]
  have hle : LinearMap.ker rho0.mulVecLin ≤ LinearMap.ker rho.mulVecLin := hker0
  have hker := Submodule.eq_of_le_of_finrank_le hle (by
    have h1 := rho.rank_add_finrank_ker
    have h2 := rho0.rank_add_finrank_ker
    omega)
  intro X hX
  have hQ : hrho.supportProj = hrho0.supportProj :=
    hrho.isHermitian.supportProj_eq_of_mulVec_eq_zero_iff hrho0.isHermitian
      fun v ↦ (SetLike.ext_iff.1 hker v).symm
  rw [hQ, hmax X hX]

end IsPositiveMap

end

end AbstractMaximalRank
