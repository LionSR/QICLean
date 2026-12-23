/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Hermitian.FrameOperator
public import QICLean.Analysis.Projection.MatrixStarProjection
public import QICLean.Analysis.Projection.PosSemidefSupport
public import QICLean.Entropy.VonNeumann.Entropy

/-!
# Maximally mixed state on a subspace

For a subspace `G ⊆ ℂ^α`, the normalized orthogonal projection
`ρ_G = (dim G)⁻¹ • P_G` is the maximally mixed state supported on `G`.
When `G` is nonzero, `ρ_G` is positive semidefinite with unit trace, range equal to `G`,
and von Neumann entropy `log (dim G)`. Taking `G = ⊤` on `ℂ^d` recovers the entropy
`log d` of `Matrix.maximallyMixedOn`.

## Main definitions

* `Submodule.maximallyMixedState`: the normalized orthogonal projection
  `(dim G)⁻¹ • P_G` onto a subspace `G ⊆ ℂ^α`.

## Main results

* `Entropy.probabilityEntropy_eq_log_of_zero_or_inv`: Shannon entropy of a finite weight
  family summing to `1` whose entries are all `0` or `r⁻¹`.
* `Submodule.trace_starProjectionMatrix`: the trace of `G.starProjectionMatrix` equals
  `dim G`.
* `Submodule.maximallyMixedState_posSemidef`, `Submodule.trace_maximallyMixedState`,
  `Submodule.range_toEuclideanLin_maximallyMixedState`: positivity, normalization, and
  exact range of `G.maximallyMixedState`.
* `Submodule.vonNeumannEntropy_maximallyMixedState`: exact von Neumann entropy
  `S(ρ_G) = log (dim G)` for any nonzero subspace `G`.
* `Matrix.vonNeumannEntropy_maximallyMixedOn`: exact von Neumann entropy `log d` of
  `Matrix.maximallyMixedOn`.

## References

* Derived from the spectral definition of von Neumann entropy (M. Wolf,
  *Quantum Channels & Operations: Guided Tour*, Chapter 8, Section 8.2, Eq. (8.15)).
* I. Arad, Z. Landau, U. Vazirani, and T. Vidick, arXiv:1602.08828v2, proof of Theorem
  `thm:al-dg`, lines 1080–1099.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace Entropy

/-- **Shannon entropy of a distribution uniform on its support.**
If a finite family of real weights sums to `1` and every entry equals `0` or `r⁻¹`, then its
Shannon entropy equals `log r`. -/
theorem probabilityEntropy_eq_log_of_zero_or_inv
    {Z : Type*} [Fintype Z] {p : Z → ℝ} {r : ℝ}
    (hsum : ∑ z, p z = 1) (hp : ∀ z, p z = 0 ∨ p z = r⁻¹) :
    probabilityEntropy p = Real.log r := by
  have hterm (z : Z) : Real.negMulLog (p z) = -(p z) * Real.log r⁻¹ :=
    (hp z).elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by rw [h1, Real.negMulLog])
  rw [probabilityEntropy]
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib, hsum, Real.log_inv]
  ring

end Entropy

namespace Submodule

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The trace of the orthogonal projection matrix onto a subspace `G ⊆ ℂ^α` equals the complex
dimension of `G`. -/
theorem trace_starProjectionMatrix (G : Submodule ℂ (EuclideanSpace ℂ α)) :
    G.starProjectionMatrix.trace = (Module.finrank ℂ G : ℂ) := by
  have hP := G.isStarProjection_starProjectionMatrix
  have hre : G.starProjectionMatrix.trace.re = (Module.finrank ℂ G : ℝ) := by
    rw [← hP.isSelfAdjoint.isHermitian.rank_eq_trace_re_of_idem hP.isIdempotentElem.eq,
      Matrix.rank_eq_finrank_range_toLin _ (EuclideanSpace.basisFun α ℂ).toBasis
        (EuclideanSpace.basisFun α ℂ).toBasis,
      ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
      toEuclideanLin_starProjectionMatrix, range_starProjection]
  refine Complex.ext (by simpa using hre) ?_
  have him : star G.starProjectionMatrix.trace = G.starProjectionMatrix.trace := by
    rw [← Matrix.trace_conjTranspose, hP.isSelfAdjoint.isHermitian.eq]
  simpa [Complex.star_def, Complex.conj_eq_iff_im] using him

/-- The maximally mixed state on a subspace `G ⊆ ℂ^α`, defined as the normalized orthogonal
projection `(dim G)⁻¹ • P_G`. When `G = ⊥` this vanishes by `0⁻¹ = 0`. -/
noncomputable def maximallyMixedState (G : Submodule ℂ (EuclideanSpace ℂ α)) :
    Matrix α α ℂ :=
  ((Module.finrank ℂ G : ℂ)⁻¹) • G.starProjectionMatrix

/-- The maximally mixed state on any subspace is positive semidefinite. -/
theorem maximallyMixedState_posSemidef (G : Submodule ℂ (EuclideanSpace ℂ α)) :
    G.maximallyMixedState.PosSemidef := by
  have hP := G.isStarProjection_starProjectionMatrix
  have hprojPos : G.starProjectionMatrix.PosSemidef := by
    have hmul : G.starProjectionMatrix * G.starProjectionMatrixᴴ = G.starProjectionMatrix := by
      rw [hP.isSelfAdjoint.isHermitian.eq, hP.isIdempotentElem.eq]
    rw [← hmul]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  exact hprojPos.smul (by positivity)

/-- The maximally mixed state on a nonzero subspace has unit trace. -/
theorem trace_maximallyMixedState {G : Submodule ℂ (EuclideanSpace ℂ α)} (hG : G ≠ ⊥) :
    G.maximallyMixedState.trace = 1 := by
  have hr : 0 < Module.finrank ℂ G :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_finrank_iff.mpr hG)
  rw [maximallyMixedState, Matrix.trace_smul, smul_eq_mul, trace_starProjectionMatrix,
    inv_mul_cancel₀ (by exact_mod_cast hr.ne')]

/-- The range of the maximally mixed state on a nonzero subspace is that subspace. -/
theorem range_toEuclideanLin_maximallyMixedState
    {G : Submodule ℂ (EuclideanSpace ℂ α)} (hG : G ≠ ⊥) :
    LinearMap.range (Matrix.toEuclideanLin G.maximallyMixedState) = G := by
  have hr : (Module.finrank ℂ G : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_finrank_iff.mpr hG)).ne'
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [maximallyMixedState, map_smul, LinearMap.smul_apply, toEuclideanLin_starProjectionMatrix]
    exact G.smul_mem _ (G.starProjection_apply_mem x)
  · intro x hx
    refine ⟨(Module.finrank ℂ G : ℂ) • x, ?_⟩
    rw [maximallyMixedState, map_smul, map_smul, LinearMap.smul_apply,
      toEuclideanLin_starProjectionMatrix, smul_smul, mul_inv_cancel₀ hr, one_smul]
    exact G.starProjection_eq_self_iff.mpr hx

/-- **Von Neumann entropy of the maximally mixed state on a subspace.**
For any nonzero subspace `G ⊆ ℂ^α`, the normalized orthogonal projection `ρ_G = (dim G)⁻¹ • P_G`
has von Neumann entropy `log (dim G)`.

Derived from the spectral entropy definition (Wolf, Chapter 8, Section 8.2, Eq. (8.15));
supports ALVV, arXiv:1602.08828v2, proof of Theorem `thm:al-dg`, lines 1080–1099. -/
theorem vonNeumannEntropy_maximallyMixedState
    {G : Submodule ℂ (EuclideanSpace ℂ α)} (hG : G ≠ ⊥) :
    vonNeumannEntropy G.maximallyMixedState G.maximallyMixedState_posSemidef.isHermitian =
      Real.log (Module.finrank ℂ G : ℝ) := by
  set r := Module.finrank ℂ G
  set ρG := G.maximallyMixedState
  have hρG : ρG.PosSemidef := G.maximallyMixedState_posSemidef
  have hρG1 : ρG.trace = 1 := G.trace_maximallyMixedState hG
  have hPi : G.starProjectionMatrix * G.starProjectionMatrix = G.starProjectionMatrix :=
    G.isStarProjection_starProjectionMatrix.isIdempotentElem.eq
  have hsq : ρG * ρG = ((r : ℂ)⁻¹) • ρG := by
    dsimp only [ρG, maximallyMixedState]
    rw [Matrix.smul_mul, Matrix.mul_smul, hPi]
  have heig (k : α) :
      hρG.isHermitian.eigenvalues k = 0 ∨ hρG.isHermitian.eigenvalues k = (r : ℝ)⁻¹ := by
    let v := (hρG.isHermitian.eigenvectorBasis k).ofLp
    let μ := hρG.isHermitian.eigenvalues k
    have hv : ρG *ᵥ v = (μ : ℂ) • v := by
      simpa [v, μ, Complex.real_smul] using hρG.isHermitian.mulVec_eigenvectorBasis k
    have heq : ((μ * μ : ℝ) : ℂ) • v = (((r : ℝ)⁻¹ * μ : ℝ) : ℂ) • v := by
      calc ((μ * μ : ℝ) : ℂ) • v = (ρG * ρG) *ᵥ v := by
            rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, Complex.ofReal_mul]
        _ = (((r : ℂ)⁻¹) • ρG) *ᵥ v := by rw [hsq]
        _ = (((r : ℝ)⁻¹ * μ : ℝ) : ℂ) • v := by
            rw [Matrix.smul_mulVec, hv, smul_smul]
            congr 1
            push_cast
            rfl
    have hreal : μ * μ = (r : ℝ)⁻¹ * μ := Complex.ofReal_inj.mp (smul_left_injective ℂ
      (fun h0 ↦ hρG.isHermitian.eigenvectorBasis.orthonormal.ne_zero k
        (WithLp.ofLp_injective 2 h0)) heq)
    exact (mul_eq_zero.mp (show μ * (μ - (r : ℝ)⁻¹) = 0 by linarith only [hreal])).imp_right
      sub_eq_zero.mp
  exact Entropy.probabilityEntropy_eq_log_of_zero_or_inv
    (posSemidef_trace_one_eigenvalues_sum_one hρG hρG1) heig

end Submodule

namespace Matrix

/-- **Von Neumann entropy of the maximally mixed state on `ℂ^d`.**
For `d ≠ 0`, `S(d⁻¹ • 1_d) = log d`.

Derived from the spectral entropy definition (Wolf, Chapter 8, Section 8.2, Eq. (8.15)). -/
theorem vonNeumannEntropy_maximallyMixedOn {d : ℕ} [NeZero d] :
    vonNeumannEntropy (maximallyMixedOn (dA := d))
        (maximallyMixedOn_posSemidef (dA := d)).isHermitian =
      Real.log (d : ℝ) := by
  let G : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := ⊤
  have hP1 : G.starProjectionMatrix = 1 := Matrix.toEuclideanLin.injective (by
    rw [Submodule.toEuclideanLin_starProjectionMatrix, Submodule.starProjection_top,
      Matrix.toLpLin_one]
    rfl)
  have hdim : Module.finrank ℂ G = d := by
    simp [G, finrank_euclideanSpace]
  have hG : G ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by
    rw [hdim]
    exact Nat.pos_of_ne_zero (NeZero.ne d))
  have heq : maximallyMixedOn (dA := d) = G.maximallyMixedState := by
    simp [maximallyMixedOn, Submodule.maximallyMixedState, hP1, hdim]
  simpa only [hdim] using
    (vonNeumannEntropy_congr heq _ G.maximallyMixedState_posSemidef.isHermitian).trans
      (G.vonNeumannEntropy_maximallyMixedState hG)

end Matrix
