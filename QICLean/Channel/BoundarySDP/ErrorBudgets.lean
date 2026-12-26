/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.BoundarySDP.ApproximateCertificates
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-!
# Density repair for all-spectral approximate boundary SDP certificates

This is part of the finite-precision analysis of the boundary optimization in
Landau, Vazirani and Vidick, arXiv:1307.5143v1, equation `eq:conv`.

Moved from TNLean,
`TNLean/MPS/AreaLaw/GroundStateAlgorithm/BoundarySDP/ErrorBudgets.lean` (Apache-2.0).
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace BoundarySDP
/-- Every exact feasible compressed SDP point is a fully approximate feasible point with
all four error parameters equal to zero. -/
theorem IsCompressedBoundarySDPFeasibleAtEnergy.toAllSpectralApprox
    {a s b : Type*} [Fintype a] [Fintype s] [Fintype b]
    [DecidableEq s] [DecidableEq b] [Nonempty (s × b)]
    {n : ℕ} [Nonempty (Fin n)]
    {Z : Matrix ((a × s) × b) (Fin n) ℂ}
    {K : Matrix (Fin n) (Fin n) ℂ} {X : Matrix (s × b) (s × b) ℂ}
    {η E : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    {P N : Matrix (s × b) (s × b) ℂ}
    (h : IsCompressedBoundarySDPFeasibleAtEnergy Z K X η E A P N) :
    IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy
      Z K X η E 0 0 0 0 A P N := by
  rcases h with ⟨hA, hAtrace, hP, hN, hsub, htraces, henergy⟩
  have hAmin : 0 ≤ minEigenvalue hA.isHermitian := by
    obtain ⟨i, hi⟩ := minEigenvalue_achieved hA.isHermitian
    rw [← hi]
    exact hA.eigenvalues_nonneg i
  have hPmin : 0 ≤ minEigenvalue hP.isHermitian := by
    obtain ⟨i, hi⟩ := minEigenvalue_achieved hP.isHermitian
    rw [← hi]
    exact hP.eigenvalues_nonneg i
  have hNmin : 0 ≤ minEigenvalue hN.isHermitian := by
    obtain ⟨i, hi⟩ := minEigenvalue_achieved hN.isHermitian
    rw [← hi]
    exact hN.eigenvalues_nonneg i
  refine ⟨hA.isHermitian, hP.isHermitian, hN.isHermitian, ?_, by norm_num,
    ?_, by norm_num, ?_, ?_, ?_, htraces, henergy⟩
  · rw [hAtrace]
    norm_num
  · simpa only [neg_zero] using hAmin
  · simpa only [neg_zero] using hPmin
  · simpa only [neg_zero] using hNmin
  · rw [hsub, sub_self, traceNorm_zero]

/-- An exact feasible density produces auxiliary matrices satisfying the unified
finite-precision feasibility statement with every error parameter equal to zero. -/
theorem exists_allSpectralApproxCompressedBoundarySDPFeasibleAtEnergy_zero
    {a s b : Type*} [Fintype a] [Fintype s] [Fintype b]
    [DecidableEq s] [DecidableEq b] [Nonempty (s × b)]
    {n : ℕ} [Nonempty (Fin n)]
    (Z : Matrix ((a × s) × b) (Fin n) ℂ)
    (K : Matrix (Fin n) (Fin n) ℂ) (X : Matrix (s × b) (s × b) ℂ)
    (hX : X.IsHermitian) {η E : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hAtrace : A.trace = 1)
    (hAboundary : traceNorm (compressedBoundaryLM Z A - X) ≤ η)
    (hAenergy : (A * K).trace.re ≤ E) :
    ∃ P N : Matrix (s × b) (s × b) ℂ,
      IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy
        Z K X η E 0 0 0 0 A P N := by
  obtain ⟨P, N, hP, hN, hsub, htraces⟩ :=
    (compressedBoundary_traceNorm_le_iff_exists_posSemidef_sub
      Z hA.isHermitian X hX η).mp hAboundary
  exact ⟨P, N,
    IsCompressedBoundarySDPFeasibleAtEnergy.toAllSpectralApprox
      ⟨hA, hAtrace, hP, hN, hsub, htraces, hAenergy⟩⟩

/-- A numerical semidefinite certificate may also violate positivity of the auxiliary
boundary matrices by `εb`.  Repairing both by the same shift preserves their difference
and adds only `2 r εb` to the boundary trace budget. -/
theorem exists_density_of_all_spectral_approx_sdp_certificate
    {a s b : Type*} [Fintype a] [Fintype s] [Fintype b]
    [DecidableEq s] [DecidableEq b] [Nonempty (s × b)]
    {n : ℕ} [Nonempty (Fin n)]
    (Z : Matrix ((a × s) × b) (Fin n) ℂ) (hZ : Zᴴ * Z = 1)
    (K : Matrix (Fin n) (Fin n) ℂ) (X : Matrix (s × b) (s × b) ℂ)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    {P N : Matrix (s × b) (s × b) ℂ} (hP : P.IsHermitian) (hN : N.IsHermitian)
    {η E δ κ ε εb : ℝ} (htrace : |1 - A.trace.re| ≤ κ)
    (hε : 0 ≤ ε) (hmin : -ε ≤ minEigenvalue hA)
    (hPmin : -εb ≤ minEigenvalue hP)
    (hNmin : -εb ≤ minEigenvalue hN)
    (hresidual : traceNorm
      ((compressedBoundaryLM Z A - X) - (P - N)) ≤ δ)
    (htraces : P.trace.re + N.trace.re ≤ η)
    (henergy : (A * K).trace.re ≤ E) :
    ∃ A₀ : Matrix (Fin n) (Fin n) ℂ,
      A₀.PosSemidef ∧ A₀.trace = 1 ∧
      traceNorm (A₀ - A) ≤ κ + 2 * n * ε ∧
      traceNorm (compressedBoundaryLM Z A₀ - X) ≤
        (η + 2 * Fintype.card (s × b) * εb) + δ + (κ + 2 * n * ε) ∧
      (A₀ * K).trace.re ≤ E + ‖K‖ * (κ + 2 * n * ε) := by
  obtain ⟨P₀, N₀, hP₀, hN₀, hsub, htrace₀⟩ :=
    exists_posSemidef_pair_same_sub_of_neg_le_minEigenvalue
      hP hN hPmin hNmin
  have hresidual₀ : traceNorm
      ((compressedBoundaryLM Z A - X) - (P₀ - N₀)) ≤ δ := by
    rwa [hsub]
  have htraces₀ : P₀.trace.re + N₀.trace.re ≤
      η + 2 * Fintype.card (s × b) * εb := by
    rw [htrace₀]
    linarith
  exact exists_density_of_fully_approx_sdp_certificate
    Z hZ K X hA hP₀ hN₀ htrace hε hmin hresidual₀ htraces₀ henergy

/-- Every fully approximate feasible certificate repairs to an exact density with the
explicit trace-norm, boundary, and objective losses. -/
theorem IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy.exists_density
    {a s b : Type*} [Fintype a] [Fintype s] [Fintype b]
    [DecidableEq s] [DecidableEq b] [Nonempty (s × b)]
    {n : ℕ} [Nonempty (Fin n)]
    {Z : Matrix ((a × s) × b) (Fin n) ℂ} (hZ : Zᴴ * Z = 1)
    {K : Matrix (Fin n) (Fin n) ℂ} {X : Matrix (s × b) (s × b) ℂ}
    {η E κ ε εb δ : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    {P N : Matrix (s × b) (s × b) ℂ}
    (h : IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy
      Z K X η E κ ε εb δ A P N) :
    ∃ A₀ : Matrix (Fin n) (Fin n) ℂ,
      A₀.PosSemidef ∧ A₀.trace = 1 ∧
      traceNorm (A₀ - A) ≤ κ + 2 * n * ε ∧
      traceNorm (compressedBoundaryLM Z A₀ - X) ≤
        (η + 2 * Fintype.card (s × b) * εb) + δ + (κ + 2 * n * ε) ∧
      (A₀ * K).trace.re ≤ E + ‖K‖ * (κ + 2 * n * ε) := by
  rcases h with ⟨hA, hP, hN, htrace, hε, hmin, _hεb, hPmin, hNmin,
    hresidual, htraces, henergy⟩
  exact exists_density_of_all_spectral_approx_sdp_certificate
    Z hZ K X hA hP hN htrace hε hmin hPmin hNmin hresidual htraces henergy


end BoundarySDP
