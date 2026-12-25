/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import QICLean.Analysis.Order.LowEnergyPerturbation
public import QICLean.Analysis.Subspace.ViableSubspaceTensor
import QICLean.Spectral.LowEnergy.ChebyshevViability.PolynomialFamily
import Mathlib.Algebra.Order.Star.Real
import QICLean.Analysis.TensorProduct.MatrixTensorCoordinates
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Spectral.Filter.ChebyshevSpectralProjector
import QICLean.Spectral.LowEnergy.Coordinates
import QICLean.Spectral.Perturbation.ClusterNormPerturbation

/-!
# Chebyshev filters for nested spectral spaces and soft windows

A uniform finite product decomposition of polynomials in one actual matrix
supplies the middle operators of a Chebyshev filter. Viability for the upper
closed spectral space improves to viability for the lower one. The spectrum
between the two cutoffs may be arbitrary. The polynomial and its actual
conjugated decomposition precede every viable subspace.

This is an abstract matrix composition for ALVV, arXiv:1602.08828v2,
Theorem `t:aisgapless`, lines 1037–1041. The polynomial-family decomposition
is an explicit hypothesis here; the physical chain construction derives it
separately from the original supported interactions.

**Corrected (false-source, spectral boundaries):** The closed cutoffs and `delta < 1`
are the conventions of `docs/paper-gaps/alvv16_spectral_projector_boundary.tex`.
The squared contraction allows oscillating values of the polynomial.
-/

@[expose] public section

open scoped BigOperators TensorProduct InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

/-- A common polynomial family gives one actual Chebyshev filter and its
finite tensor decomposition before any viable subspace is chosen. It
improves viability from the upper closed spectral span to the lower one,
without assuming a gap between them. The polynomial family is an explicit
input to this auxiliary; the physical theorem constructs it separately.
ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1037–1041. -/
theorem exists_chebyshev_nested_viability_of_polynomial_family
    {σ ι m e : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype e] [DecidableEq e]
    {N degree : ℕ}
    (B : Matrix σ σ ℂ) (hB : B.IsHermitian)
    (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ σ)) (lam : ι → ℝ)
    (hv : ∀ i, B.toEuclideanLin (v i) = (lam i : ℂ) • v i)
    (W : Fin N → Matrix m m ℂ)
    (Tm : EuclideanSpace ℂ σ ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e))
    (hdecomp : ∀ Q : Polynomial ℂ, Q.natDegree ≤ degree →
      ∃ M : Fin N → Matrix e e ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) (Polynomial.aeval B Q) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ r, TensorProduct.mapL
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W r))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r)))
    (eta0 eta1 upper : ℝ) (hsep : eta0 < eta1) (hend : eta1 ≤ upper)
    (hnorm : ‖B‖ ≤ upper) :
    let A : Fin N → EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m := fun r ↦
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W r)
    let lower := (Submodule.spectralSpanLE v lam eta0).map Tm.toLinearEquiv.toLinearMap
    let higher := (Submodule.spectralSpanLE v lam eta1).map Tm.toLinearEquiv.toLinearMap
    let Delta := (2 * Real.exp
      (-2 * (degree : ℝ) * Real.sqrt ((eta1 - eta0) / (upper - eta0)))) ^ 2
    ∃ p : Polynomial ℝ, p.natDegree = degree ∧ p.eval eta0 = 1 ∧
      ∃ M : Fin N → Matrix e e ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ)
              (Polynomial.aeval B (p.map (algebraMap ℝ ℂ))) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ r, TensorProduct.mapL (A r)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r)) ∧
        ∀ (S : Submodule ℂ (EuclideanSpace ℂ m)) (delta : ℝ),
          Submodule.IsViable (F := EuclideanSpace ℂ e) delta S higher → delta < 1 →
          let grow := ⨆ r : Fin N, S.map (A r).toLinearMap
          Module.finrank ℂ grow ≤ N * Module.finrank ℂ S ∧
            Submodule.IsViable (F := EuclideanSpace ℂ e)
              (Delta / (1 - delta) ^ 2) grow lower := by
  intro A lower higher Delta
  -- Coincident endpoints obtain only the canonical coordinates, without a gap.
  obtain ⟨hK, _htrivial, hupper, hmap⟩ :=
    Matrix.exists_canonical_isometric_spectral_data B hB v lam hv eta0 eta0 upper rfl hnorm Tm
  let Hm : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →L[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) :=
    Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) B ∘L
      Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hHm : (Hm : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →ₗ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e)).IsSymmetric := hK
  have hhigher : higher = Submodule.span ℂ
      (hHm.eigenvectorBasis rfl '' {j | hHm.eigenvalues rfl j ≤ eta1}) := hmap eta1
  have hlower : lower = Submodule.span ℂ
      (hHm.eigenvectorBasis rfl '' {j | hHm.eigenvalues rfl j ≤ eta0}) := hmap eta0
  obtain ⟨p, hdegree, hp0, hp⟩ :=
    Submodule.exists_isSpectralProjector_chebyshev Hm hHm rfl degree hsep hend hupper
  obtain ⟨M, hM⟩ := hdecomp (p.map (algebraMap ℝ ℂ))
    (Polynomial.natDegree_map_le.trans hdegree.le)
  have hfilter (Q : Polynomial ℂ) : Polynomial.aeval Hm Q =
      Tm.toContinuousLinearEquiv.conjContinuousAlgEquiv
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) (Polynomial.aeval B Q)) :=
    aeval_conjEuclideanCLM Tm.toContinuousLinearEquiv B Q
  clear_value lower higher
  subst lower
  subst higher
  refine ⟨p, hdegree, hp0, M, hM, fun S delta hS hdelta ↦ ?_⟩
  simpa only [Fintype.card_fin] using
    (Submodule.IsViable.spectralProjector_between_cutoffs
      (𝕜 := ℂ) (M := EuclideanSpace ℂ m) (R := EuclideanSpace ℂ e) hp hsep.le A
      (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r))
      ((hfilter _).trans hM) hS hdelta (sq_nonneg _))

end Matrix

section SoftWindowComparison

open scoped BigOperators Kronecker TensorProduct Matrix.Norms.L2Operator

namespace Matrix

/-- The loss of one norm-perturbation step at cutoff `c`, buffer `w / 2` and accuracy `ξ`,
for an operator of norm `R`. ALVV, arXiv:1602.08828v2, `t:aisgaplessefficient`,
lines 1446–1457. -/
noncomputable def softWindowPerturbationLoss (R xi w c : ℝ) : ℝ :=
  (⌈(c - min (c - 1) (-(R + xi))) / (2 * xi)⌉₊ : ℝ) * (2 * xi) ^ 2 / (w / 2 + xi) ^ 2

/-- The perturbation loss is nonnegative. -/
theorem softWindowPerturbationLoss_nonneg (R xi w c : ℝ) :
    0 ≤ softWindowPerturbationLoss R xi w c := by
  unfold softWindowPerturbationLoss
  positivity

/-- **Bracketing a spectral band by two windows of an approximant.**
ALVV, arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1446–1457. -/
theorem soft_low_density_window_closeness {σ : Type*} [Fintype σ] [DecidableEq σ]
    {G B : Matrix σ σ ℂ} (hG : G.IsHermitian) (hB : B.IsHermitian)
    (bH : OrthonormalBasis σ ℂ (EuclideanSpace ℂ σ)) (aH : σ → ℝ)
    (E mu eta w rho1 xi L1 L2 : ℝ) (hxi : 0 < xi) (hw : 0 < w) (hL2 : 0 ≤ L2)
    (herr : ‖G - B‖ ≤ xi)
    (hR1 : Submodule.IsCloseTo L1
      (Submodule.spectralSpanLE hG.eigenvectorBasis hG.eigenvalues
        (mu + (eta - 3 * w) + rho1 + w / 2))
      (Submodule.spectralSpanLE bH aH (E + (eta - 3 * w))))
    (hR2 : Submodule.IsCloseTo L2
      (Submodule.spectralSpanLE bH aH (E + (eta - w / 2) + w / 2))
      (Submodule.spectralSpanLE hG.eigenvectorBasis hG.eigenvalues (mu + (eta - w / 2)))) :
    let c1 := mu + eta - w
    let c0 := mu + eta - 2 * w + rho1
    let R := ‖G‖
    Submodule.IsCloseTo (2 * (L2 + softWindowPerturbationLoss R xi w c1))
      (Submodule.spectralSpanLE bH aH (E + eta))
      (Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues c1) ∧
    Submodule.IsCloseTo (2 * (softWindowPerturbationLoss R xi w (c0 - w / 2) + L1))
      (Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues c0)
      (Submodule.spectralSpanLE bH aH (E + (eta - 3 * w))) := by
  intro c1 c0 R
  have hw2 : 0 < w / 2 := by positivity
  constructor
  · obtain ⟨-, hP⟩ := hG.isCloseTo_spectralSpanLE_pair_of_norm_sub_le hB c1 xi (w / 2)
      hxi hw2 herr
    have hc : c1 + w / 2 = mu + (eta - w / 2) := by dsimp only [c1]; ring
    rw [hc] at hP
    have hE : E + (eta - w / 2) + w / 2 = E + eta := by ring
    rw [hE] at hR2
    exact hR2.trans hP hL2
  · obtain ⟨hP, -⟩ := hG.isCloseTo_spectralSpanLE_pair_of_norm_sub_le hB (c0 - w / 2) xi
      (w / 2) hxi hw2 herr
    have hc : c0 - w / 2 + w / 2 = c0 := by ring
    rw [hc] at hP
    have hc' : mu + (eta - 3 * w) + rho1 + w / 2 = c0 - w / 2 := by dsimp only [c0]; ring
    rw [hc'] at hR1
    exact hP.trans hR1 (softWindowPerturbationLoss_nonneg _ _ _ _)

/-- **Nested Chebyshev improvement for a decomposed approximant.**
ALVV, arXiv:1602.08828v2, `t:aisgaplessefficient`, lines 1424–1437, and `t:aisgapless`,
lines 1037–1041. -/
theorem soft_low_density_chebyshev_viability
    {sigma mu nu : Type*} [Fintype sigma] [DecidableEq sigma]
    [Fintype mu] [Fintype nu] [DecidableEq nu] {n k : ℕ}
    (split : sigma ≃ mu × nu) (B : Matrix sigma sigma ℂ) (hB : B.IsHermitian)
    (W : Fin n → Matrix nu nu ℂ)
    (hpoly : ∀ Q : Polynomial ℂ, Q.natDegree ≤ k →
      ∃ M : Fin n → Matrix mu mu ℂ,
        Polynomial.aeval B Q = (∑ i, M i ⊗ₖ W i).submatrix split split)
    (c0 c1 M : ℝ) (hsep : c0 < c1) (hend : c1 ≤ M) (hNorm : ‖B‖ ≤ M) :
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split
    let Phi := ((EuclideanSpace.basisFun mu ℂ).tensorProduct
      (EuclideanSpace.basisFun nu ℂ)).repr
    let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
      (EuclideanSpace ℂ mu) (EuclideanSpace ℂ nu))
    let A := fun i : Fin n ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := nu) (W i)
    let lower := (Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues c0).map
      Tm.toLinearEquiv.toLinearMap
    let higher := (Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues c1).map
      Tm.toLinearEquiv.toLinearMap
    let Delta := (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (M - c0)))) ^ 2
    ∀ (S : Submodule ℂ (EuclideanSpace ℂ nu)) (delta : ℝ),
      Submodule.IsViable (F := EuclideanSpace ℂ mu) delta S higher → delta < 1 →
      let grow := ⨆ i : Fin n, S.map (A i).toLinearMap
      Module.finrank ℂ grow ≤ n * Module.finrank ℂ S ∧
        Submodule.IsViable (F := EuclideanSpace ℂ mu) (Delta / (1 - delta) ^ 2) grow lower := by
  classical
  intro U Phi Tm A lower higher Delta
  have hTensorDecomp (Q : Polynomial ℂ) (hQ : Q.natDegree ≤ k) :
      ∃ M : Fin n → Matrix mu mu ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := sigma) (Polynomial.aeval B Q) ∘L
          Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
            ∑ i, TensorProduct.mapL (A i)
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := mu) (M i)) := by
    obtain ⟨M, hM⟩ := hpoly Q hQ
    exact ⟨M, Matrix.toEuclideanCLM_middleFirst_conjugation_of_kronecker_sum
      split M W (Polynomial.aeval B Q) hM⟩
  obtain ⟨_p, _hpdeg, _hpeval, _M, _hdec, hview⟩ :=
    Matrix.exists_chebyshev_nested_viability_of_polynomial_family (degree := k)
      B hB hB.eigenvectorBasis hB.eigenvalues hB.toEuclideanCLM_eigenvectorBasis
      W Tm hTensorDecomp c0 c1 M hsep hend hNorm
  exact hview

end Matrix

end SoftWindowComparison
