/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.Gluing.BoundaryGluing
import QICLean.Analysis.Isometry.IsometricDomainExtension
import QICLean.Analysis.Norm.MatrixL2Contraction
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Compressed boundary marginal map and program perturbation

Given a column isometry `Z : Matrix ((a × s) × b) (Fin n) ℂ` (`Zᴴ * Z = 1`), the linear map
`Matrix.compressedBoundaryLM Z` sends a compressed density matrix `τ : Matrix (Fin n) (Fin n) ℂ`
to the boundary partial trace `Matrix.partialTraceFirst (Z * τ * Zᴴ)` on `s × b`.

This module proves that `compressedBoundaryLM Z` is one-Lipschitz in the rectangular trace norm
and establishes quantitative perturbation and normalization-repair bounds for compressed
density-matrix optimization programs, independent of the ambient dimension of `a`.

## Main definitions and results

* `Matrix.compressedBoundaryLM`, `Matrix.compressedBoundaryLM_apply`: the compressed
  boundary-marginal linear map.
* `Matrix.isometricDensityExpansion_boundary_distance`: transporting the boundary trace-norm
  constraint to compressed coordinates.
* `Matrix.compressedBoundaryLM_distance_le`: one-Lipschitz contractivity of
  `compressedBoundaryLM Z`.
* `Matrix.compressedDensity_program_perturbation`,
  `Matrix.exists_normalizedPositiveMatrix_approximate_program`,
  `Matrix.isometricDensityExpansion_program_perturbation`,
  `Matrix.exists_normalized_isometricDensityExpansion_program_perturbation`: quantitative
  stability and positive-density repair for compressed boundary programs.

Moved from TNLean,
`TNLean/MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/FiniteBoundarySelection.lean` (Apache-2.0).
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace Matrix

/-- The boundary marginal of an isometrically expanded density, as a linear map of the
compressed density matrix. -/
noncomputable def compressedBoundaryLM {a s b : Type*} [Fintype a]
    {n : ℕ} (Z : Matrix ((a × s) × b) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (s × b) (s × b) ℂ :=
  let e := (Equiv.prodAssoc a s b).trans (Equiv.prodComm a (s × b))
  partialTraceRightLM.comp
    ((reindexLinearEquiv ℂ ℂ e e).toLinearMap.comp
      ((mulLeftLinearMap _ ℂ Z).comp (mulRightLinearMap _ ℂ Zᴴ)))

/-- Evaluation of the compressed boundary-marginal map. -/
theorem compressedBoundaryLM_apply {a s b : Type*} [Fintype a]
    {n : ℕ} (Z : Matrix ((a × s) × b) (Fin n) ℂ)
    (τ : Matrix (Fin n) (Fin n) ℂ) :
    compressedBoundaryLM Z τ = partialTraceFirst (Z * τ * Zᴴ) := by
  ext i j
  simp only [compressedBoundaryLM, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    coe_reindexLinearEquiv, mulLeftLinearMap_apply, mulRightLinearMap_apply,
    partialTraceRightLM, partialTraceFirst,
    partialTraceLeft_apply, reindex_apply, Matrix.mul_assoc]
  rfl

/-- Isometric density expansion transports the boundary trace-norm constraint to the
explicit linear map on compressed matrices. -/
theorem isometricDensityExpansion_boundary_distance {a s b : Type*}
    [Fintype a] [Fintype s] [Fintype b] [DecidableEq s] [DecidableEq b] {n : ℕ}
    (Z : Matrix ((a × s) × b) (Fin n) ℂ)
    (ρ : Matrix ((a × s) × b) ((a × s) × b) ℂ)
    (τ : Matrix (Fin n) (Fin n) ℂ) (hρ : ρ = Z * τ * Zᴴ)
    (X : Matrix (s × b) (s × b) ℂ) :
    rectangularTraceNorm (partialTraceFirst ρ - X) =
      rectangularTraceNorm (compressedBoundaryLM Z τ - X) := by
  classical
  rw [hρ, compressedBoundaryLM_apply]

/-- The compressed boundary map is one-Lipschitz in the rectangular trace norm. -/
theorem compressedBoundaryLM_distance_le {a s b : Type*} [Fintype a] [Fintype s]
    [Fintype b] [DecidableEq s] [DecidableEq b]
    {n : ℕ} (Z : Matrix ((a × s) × b) (Fin n) ℂ) (hZ : Zᴴ * Z = 1)
    (τ σ : Matrix (Fin n) (Fin n) ℂ) :
    rectangularTraceNorm (compressedBoundaryLM Z σ - compressedBoundaryLM Z τ) ≤
      rectangularTraceNorm (σ - τ) := by
  classical
  rw [compressedBoundaryLM_apply, compressedBoundaryLM_apply]
  have heq : Z * σ * Zᴴ - Z * τ * Zᴴ = Z * (σ - τ) * Zᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hpartial : partialTraceFirst (Z * σ * Zᴴ) -
      partialTraceFirst (Z * τ * Zᴴ) =
        partialTraceFirst (Z * σ * Zᴴ - Z * τ * Zᴴ) := by
    ext i j
    simp only [partialTraceFirst, partialTraceLeft_apply, reindex_apply,
      submatrix_sub, Matrix.sub_apply]
    rw [← Finset.sum_sub_distrib]
    rfl
  rw [hpartial, heq]
  refine (rectangularTraceNorm_partialTraceFirst_le _).trans ?_
  exact rectangularTraceNorm_mul_conjTranspose_le (σ - τ) Z Z
    (l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hZ)
    (l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hZ)

/-- Quantitative stability of all scalar and boundary conditions in a compressed boundary
program: a trace-norm perturbation by `ε` changes normalization and energy by their dual
bounds and enlarges the boundary tolerance by at most `ε`. -/
theorem compressedDensity_program_perturbation {a s b : Type*} [Fintype a] [Fintype s]
    [Fintype b] [DecidableEq s] [DecidableEq b]
    {n : ℕ} (Z : Matrix ((a × s) × b) (Fin n) ℂ) (hZ : Zᴴ * Z = 1)
    (τ σ K : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (s × b) (s × b) ℂ) (η ε : ℝ)
    (hclose : rectangularTraceNorm (σ - τ) ≤ ε)
    (hboundary : rectangularTraceNorm (compressedBoundaryLM Z τ - X) ≤ η) :
    ‖σ.trace - τ.trace‖ ≤ ε ∧
      |(σ * K).trace.re - (τ * K).trace.re| ≤ ‖K‖ * ε ∧
      rectangularTraceNorm (compressedBoundaryLM Z σ - X) ≤ η + ε := by
  classical
  obtain ⟨htrace, henergy⟩ := compressedDensity_trace_energy_perturbation τ σ K ε hclose
  refine ⟨htrace, henergy, ?_⟩
  have hmap := compressedBoundaryLM_distance_le Z hZ τ σ
  have hsum := rectangularTraceNorm_add_le
    (compressedBoundaryLM Z σ - compressedBoundaryLM Z τ)
    (compressedBoundaryLM Z τ - X)
  have heq : compressedBoundaryLM Z σ - X =
      (compressedBoundaryLM Z σ - compressedBoundaryLM Z τ) +
        (compressedBoundaryLM Z τ - X) := by abel
  rw [heq]
  exact hsum.trans (by linarith)

/-- A positive numerical approximation to a feasible compressed density can be normalized to an
exact density with slack `2 ‖K‖ ε` in the one-sided energy objective and `2 ε` in the boundary
tolerance. -/
theorem exists_normalizedPositiveMatrix_approximate_program
    {a s b : Type*} [Fintype a] [Fintype s] [Fintype b]
    [DecidableEq s] [DecidableEq b] {n : ℕ} (x₀ : Fin n)
    (Z : Matrix ((a × s) × b) (Fin n) ℂ) (hZ : Zᴴ * Z = 1)
    (τ σ K : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (s × b) (s × b) ℂ) (E η ε : ℝ)
    (hτtrace : τ.trace = 1) (hσpsd : σ.PosSemidef)
    (hclose : rectangularTraceNorm (σ - τ) ≤ ε)
    (henergy : (τ * K).trace.re ≤ E)
    (hboundary : rectangularTraceNorm (compressedBoundaryLM Z τ - X) ≤ η) :
    ∃ σ₀ : Matrix (Fin n) (Fin n) ℂ, σ₀.PosSemidef ∧ σ₀.trace = 1 ∧
      (σ₀ * K).trace.re ≤ E + 2 * ‖K‖ * ε ∧
      rectangularTraceNorm (compressedBoundaryLM Z σ₀ - X) ≤ η + 2 * ε := by
  classical
  obtain ⟨σ₀, hσ₀psd, hσ₀trace, hσ₀close⟩ :=
    exists_normalizedPositiveMatrix_close_of_close x₀ τ σ ε hτtrace hσpsd hclose
  obtain ⟨_htrace, henergyError, hboundary₀⟩ :=
    compressedDensity_program_perturbation Z hZ τ σ₀ K X η (2 * ε)
      hσ₀close hboundary
  refine ⟨σ₀, hσ₀psd, hσ₀trace, ?_, hboundary₀⟩
  have hone := le_abs_self ((σ₀ * K).trace.re - (τ * K).trace.re)
  linarith

/-- A positive trace-one solution of the compressed program expands to a density whose energy
and boundary errors are controlled in compressed coordinates. -/
theorem isometricDensityExpansion_program_perturbation {a s b : Type*}
    [Fintype a] [Fintype s] [Fintype b] [DecidableEq s] [DecidableEq b]
    {n : ℕ} (Z : Matrix ((a × s) × b) (Fin n) ℂ) (hZ : Zᴴ * Z = 1)
    (τ σ : Matrix (Fin n) (Fin n) ℂ)
    (H : Matrix ((a × s) × b) ((a × s) × b) ℂ)
    (X : Matrix (s × b) (s × b) ℂ) (η ε : ℝ)
    (hσpsd : σ.PosSemidef) (hσtrace : σ.trace = 1)
    (hclose : rectangularTraceNorm (σ - τ) ≤ ε)
    (hboundary : rectangularTraceNorm (compressedBoundaryLM Z τ - X) ≤ η) :
    let ρτ := Z * τ * Zᴴ
    let ρσ := Z * σ * Zᴴ
    ρσ.PosSemidef ∧ ρσ.trace = 1 ∧
      |(ρσ * H).trace.re - (ρτ * H).trace.re| ≤ ‖Zᴴ * H * Z‖ * ε ∧
      rectangularTraceNorm (partialTraceFirst ρσ - X) ≤ η + ε := by
  classical
  intro ρτ ρσ
  let K := Zᴴ * H * Z
  obtain ⟨_htrace, henergy, hboundary'⟩ :=
    compressedDensity_program_perturbation Z hZ τ σ K X η ε hclose hboundary
  have hτσ := isometricDensityExpansion_trace_and_energy Z hZ ρτ τ rfl H
  have hσσ := isometricDensityExpansion_trace_and_energy Z hZ ρσ σ rfl H
  refine ⟨hσpsd.mul_mul_conjTranspose_same Z, ?_, ?_, ?_⟩
  · exact hσσ.1.symm.trans hσtrace
  · rw [hσσ.2, hτσ.2]
    exact henergy
  · rw [isometricDensityExpansion_boundary_distance Z ρσ σ rfl X]
    exact hboundary'

/-- End-to-end repair of a positive numerical output: normalizing in compressed coordinates and
expanding isometrically produces a density with energy error at most `2 ‖Zᴴ H Z‖ ε` and
boundary tolerance `η + 2 ε`. -/
theorem exists_normalized_isometricDensityExpansion_program_perturbation
    {a s b : Type*} [Fintype a] [Fintype s] [Fintype b]
    [DecidableEq s] [DecidableEq b] {n : ℕ} (x₀ : Fin n)
    (Z : Matrix ((a × s) × b) (Fin n) ℂ) (hZ : Zᴴ * Z = 1)
    (τ σ : Matrix (Fin n) (Fin n) ℂ)
    (H : Matrix ((a × s) × b) ((a × s) × b) ℂ)
    (X : Matrix (s × b) (s × b) ℂ) (η ε : ℝ)
    (hτtrace : τ.trace = 1) (hσpsd : σ.PosSemidef)
    (hclose : rectangularTraceNorm (σ - τ) ≤ ε)
    (hboundary : rectangularTraceNorm (compressedBoundaryLM Z τ - X) ≤ η) :
    ∃ σ₀ : Matrix (Fin n) (Fin n) ℂ, σ₀.PosSemidef ∧ σ₀.trace = 1 ∧
      let ρτ := Z * τ * Zᴴ
      let ρσ := Z * σ₀ * Zᴴ
      ρσ.PosSemidef ∧ ρσ.trace = 1 ∧
        |(ρσ * H).trace.re - (ρτ * H).trace.re| ≤ ‖Zᴴ * H * Z‖ * (2 * ε) ∧
        rectangularTraceNorm (partialTraceFirst ρσ - X) ≤ η + 2 * ε := by
  obtain ⟨σ₀, hσ₀psd, hσ₀trace, hσ₀close⟩ :=
    exists_normalizedPositiveMatrix_close_of_close x₀ τ σ ε hτtrace hσpsd hclose
  refine ⟨σ₀, hσ₀psd, hσ₀trace, ?_⟩
  exact isometricDensityExpansion_program_perturbation Z hZ τ σ₀ H X η (2 * ε)
    hσ₀psd hσ₀trace hσ₀close hboundary

end Matrix
