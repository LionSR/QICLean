/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import QICLean.Channel.Positive.ClassicalChernoffConverse
public import QICLean.Channel.Positive.QuantumChernoff
import QICLean.Algebra.Kronecker.KroneckerFactorPositivity
import QICLean.Analysis.FunctionalCalculus.CfcConjugation

/-!
# Quantum Chernoff converse and asymptotic rate equality

This file completes Wolf, *Quantum Channels & Operations*, Equation (8.44),
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 568–590, proving the
asymptotic converse and exact logarithmic rate equality
`lim_{N → ∞} -(1 / N) log e_N = -log (inf_{s ∈ [0, 1]} Re tr[ρ^s σ^{1 - s}])`
for arbitrary finite-dimensional density matrices `ρ, σ` and any prior
`p ∈ (0, 1)`, including singular states and the orthogonal-support infinite-rate
regime.

The converse uses the Nussbaum–Szkoła reduction to the classical distributions
`P_NS(i, j) = λ_i ‖(Uᴴ V)_{i,j}‖²` and `Q_NS(i, j) = μ_j ‖(Uᴴ V)_{i,j}‖²`
formed from spectral decompositions `ρ = U diag(λ) Uᴴ` and `σ = V diag(μ) Vᴴ`:

1. For every `s ∈ [0, 1]`, the ordinary Petz overlap equals the classical
   overlap `petzOverlap s ρ σ = ∑ x, P_NS(x)^s Q_NS(x)^{1 - s}`
   (`Matrix.petzOverlap_eq_sum_nussbaumSzkola`).
2. For any orthogonal projection `E` (`Eᴴ = E`, `E * E = E`), inserting the
   eigenbases gives
   `Re tr[ρ (1 - E)] + Re tr[σ E] ≥ (1 / 2) ∑ x, min (P_NS x) (Q_NS x)`
   (`Matrix.spectral_proj_error_ge_half_sum_min`). Since the Helstrom optimum is
   attained by `posPartSupportProj` and the `N`-copy spectral decomposition
   factors via `piKronecker`, the `N`-copy optimal error satisfies
   `e_N ≥ (1 / 2) min(p, 1 - p) ∑_ω min (∏ t, P_NS(ω t)) (∏ t, Q_NS(ω t))`
   (`Matrix.optimalHypothesisTestError_iid_ge_nussbaumSzkola`).
3. Combining the Nussbaum–Szkoła reduction with the classical converse
   (`QuantumInfo.ClassicalChernoff.exists_min_iid_ge_exp`) and the direct bound
   (`Matrix.optimalHypothesisTestError_iid_le_exp`) establishes the real-valued
   limit when `0 < chernoffOverlapInf ρ σ`
   (`Matrix.tendsto_neg_inv_mul_log_optimalHypothesisTestError_iid`), exact
   vanishing `e_N = 0` for `N ≥ 1` under orthogonal supports
   (`Matrix.optimalHypothesisTestError_iid_eq_zero_of_chernoffOverlapInf_eq_zero`),
   and the unified `EReal`-valued limit covering all density matrices without
   support restrictions (`Matrix.tendsto_chernoffErrorRate_iid`).

## Main definitions

* `Matrix.nussbaumSzkolaP`, `Matrix.nussbaumSzkolaQ` — the Nussbaum–Szkoła
  classical distributions associated to a pair of positive-semidefinite matrices.
* `Matrix.chernoffOverlapInf` — the infimum `inf_{s ∈ [0, 1]} petzOverlap s ρ σ`.
* `Matrix.extendedNegLog`, `Matrix.chernoffErrorRate` — `EReal`-valued negative
  logarithm and per-copy error exponent unifying positive-overlap and zero-error
  regimes.

## Main results

* `Matrix.nussbaumSzkolaP_nonneg`, `Matrix.nussbaumSzkolaQ_nonneg` —
  nonnegativity of the Nussbaum–Szkoła distributions.
* `Matrix.petzOverlap_eq_sum_nussbaumSzkola` — exact equality of quantum and
  Nussbaum–Szkoła classical overlaps for `s ∈ [0, 1]`.
* `Matrix.spectral_proj_error_ge_half_sum_min`,
  `Matrix.optimalHypothesisTestError_iid_ge_nussbaumSzkola` — Nussbaum–Szkoła
  finite-copy lower bound on optimal binary discrimination error.
* `Matrix.chernoffOverlapInf_nonneg`,
  `Matrix.chernoffOverlapInf_le_petzOverlap` — basic properties of the optimal
  one-copy overlap.
* `Matrix.exists_optimalHypothesisTestError_iid_ge_exp` — asymptotic exponential
  lower bound (quantum Chernoff converse).
* `Matrix.optimalHypothesisTestError_iid_eq_zero_of_chernoffOverlapInf_eq_zero`
  — exact vanishing for `N ≥ 1` when `chernoffOverlapInf ρ σ = 0`.
* `Matrix.tendsto_neg_inv_mul_log_optimalHypothesisTestError_iid` — Wolf
  Equation (8.44) in `ℝ` when `0 < chernoffOverlapInf ρ σ`.
* `Matrix.tendsto_chernoffErrorRate_iid` — full Wolf Equation (8.44) in `EReal`
  for arbitrary density matrices and any prior `p ∈ (0, 1)`.

## References

* Wolf, *Quantum Channels & Operations*, Section 8.5, Equation (8.44),
  `Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 568–590.
* Nussbaum & Szkoła (2009), *The Chernoff lower bound for symmetric quantum
  hypothesis testing*, Ann. Statist. 37(2), 1040–1057 (arXiv:quant-ph/0607216).
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QuantumInfo.ClassicalChernoff

noncomputable section

namespace Matrix

/-! ### Nussbaum–Szkoła distributions and finite-copy lower bound -/

section NussbaumSzkola

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- First Nussbaum–Szkoła classical distribution `P_NS(i, j) = λ_i ‖(Uᴴ V)_{i,j}‖²`
obtained from the spectral decompositions `ρ = U diag(λ) Uᴴ` and `σ = V diag(μ) Vᴴ`. -/
def nussbaumSzkolaP {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) : m × m → ℝ :=
  fun x ↦ hρ.isHermitian.eigenvalues x.1 *
    ‖((hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ *
      (hσ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)) x.1 x.2‖ ^ 2

/-- Second Nussbaum–Szkoła classical distribution `Q_NS(i, j) = μ_j ‖(Uᴴ V)_{i,j}‖²`
obtained from the spectral decompositions `ρ = U diag(λ) Uᴴ` and `σ = V diag(μ) Vᴴ`. -/
def nussbaumSzkolaQ {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) : m × m → ℝ :=
  fun x ↦ hσ.isHermitian.eigenvalues x.2 *
    ‖((hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ *
      (hσ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)) x.1 x.2‖ ^ 2

theorem nussbaumSzkolaP_nonneg {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (x : m × m) : 0 ≤ nussbaumSzkolaP hρ hσ x :=
  mul_nonneg (hρ.eigenvalues_nonneg x.1) (sq_nonneg _)

theorem nussbaumSzkolaQ_nonneg {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (x : m × m) : 0 ≤ nussbaumSzkolaQ hρ hσ x :=
  mul_nonneg (hσ.eigenvalues_nonneg x.2) (sq_nonneg _)

private theorem re_trace_diagonal_mul_conjTranspose {k : Type*} [Fintype k] [DecidableEq k]
    (d : k → ℝ) (A : Matrix k k ℂ) :
    (diagonal (fun i ↦ (d i : ℂ)) * A * Aᴴ).trace.re =
      ∑ i : k, ∑ j : k, d i * ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, conjTranspose_apply, ← Finset.mul_sum]
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  rw [Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem rpow_eq_conj_diagonal_eigenvalues {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (s : ℝ) :
    ρ ^ s = (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ) *
      diagonal (fun i ↦ ((hρ.isHermitian.eigenvalues i ^ s : ℝ) : ℂ)) *
      (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
  let U := hρ.isHermitian.eigenvectorUnitary
  let d : Matrix m m ℂ := diagonal (fun i ↦ (hρ.isHermitian.eigenvalues i : ℂ))
  have hd_psd : d.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by
    exact_mod_cast hρ.eigenvalues_nonneg i
  have hspec : ρ = (U : Matrix m m ℂ) * d * (U : Matrix m m ℂ)ᴴ := by
    conv_lhs => rw [hρ.isHermitian.spectral_theorem]
    rfl
  conv_lhs => rw [hspec, ← star_eq_conjTranspose]
  rw [rpow_conj_unitary hd_psd s U, star_eq_conjTranspose, CFC.rpow_eq_cfc_real hd_psd.nonneg,
    cfc_diagonal hρ.isHermitian.eigenvalues (fun x : ℝ ↦ x ^ s)
      ((Set.finite_range _).continuousOn _)]

/-- **Nussbaum–Szkoła overlap identity.** For positive-semidefinite matrices `ρ, σ` and every
`s ∈ [0, 1]`, the ordinary Petz overlap equals the classical overlap of the Nussbaum–Szkoła
distributions `(P_NS, Q_NS)`. -/
theorem petzOverlap_eq_sum_nussbaumSzkola {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    petzOverlap s ρ σ =
      ∑ x : m × m, nussbaumSzkolaP hρ hσ x ^ s * nussbaumSzkolaQ hρ hσ x ^ (1 - s) := by
  let U : Matrix m m ℂ := hρ.isHermitian.eigenvectorUnitary
  let V : Matrix m m ℂ := hσ.isHermitian.eigenvectorUnitary
  let W : Matrix m m ℂ := Uᴴ * V
  let D₁ : Matrix m m ℂ := diagonal (fun i ↦ ((hρ.isHermitian.eigenvalues i ^ s : ℝ) : ℂ))
  let D₂ : Matrix m m ℂ := diagonal (fun j ↦ ((hσ.isHermitian.eigenvalues j ^ (1 - s) : ℝ) : ℂ))
  have htrace : petzOverlap s ρ σ =
      ∑ i : m, ∑ j : m, hρ.isHermitian.eigenvalues i ^ s *
        hσ.isHermitian.eigenvalues j ^ (1 - s) * ‖W i j‖ ^ 2 := by
    unfold petzOverlap
    rw [rpow_eq_conj_diagonal_eigenvalues hρ s, rpow_eq_conj_diagonal_eigenvalues hσ (1 - s)]
    have hcyc : (U * D₁ * Uᴴ * (V * D₂ * Vᴴ)).trace = (D₁ * W * D₂ * Wᴴ).trace := by
      calc (U * D₁ * Uᴴ * (V * D₂ * Vᴴ)).trace
          = (U * (D₁ * Uᴴ * (V * D₂ * Vᴴ))).trace := by simp only [Matrix.mul_assoc]
        _ = (D₁ * Uᴴ * (V * D₂ * Vᴴ) * U).trace := Matrix.trace_mul_comm ..
        _ = (D₁ * W * D₂ * Wᴴ).trace := by
            simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    change (U * D₁ * Uᴴ * (V * D₂ * Vᴴ)).trace.re = _
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [D₁, D₂, Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, conjTranspose_apply]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hreorder : (((hρ.isHermitian.eigenvalues i ^ s : ℝ) : ℂ) * W i j *
        ((hσ.isHermitian.eigenvalues j ^ (1 - s) : ℝ) : ℂ)) * star (W i j) =
        (((hρ.isHermitian.eigenvalues i ^ s * hσ.isHermitian.eigenvalues j ^ (1 - s) : ℝ) : ℂ) *
          (W i j * star (W i j))) := by
      push_cast; ring
    rw [hreorder, Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [htrace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [nussbaumSzkolaP, nussbaumSzkolaQ]
  change hρ.isHermitian.eigenvalues i ^ s * hσ.isHermitian.eigenvalues j ^ (1 - s) * ‖W i j‖ ^ 2 =
    (hρ.isHermitian.eigenvalues i * ‖W i j‖ ^ 2) ^ s *
      (hσ.isHermitian.eigenvalues j * ‖W i j‖ ^ 2) ^ (1 - s)
  rw [Real.mul_rpow (hρ.eigenvalues_nonneg i) (sq_nonneg _),
    Real.mul_rpow (hσ.eigenvalues_nonneg j) (sq_nonneg _)]
  have hWpow : (‖W i j‖ ^ 2) ^ s * (‖W i j‖ ^ 2) ^ (1 - s) = ‖W i j‖ ^ 2 := by
    rw [← Real.rpow_add_of_nonneg (sq_nonneg _) hs.1 (sub_nonneg.mpr hs.2), add_sub_cancel,
      Real.rpow_one]
  calc hρ.isHermitian.eigenvalues i ^ s * hσ.isHermitian.eigenvalues j ^ (1 - s) * ‖W i j‖ ^ 2
      = hρ.isHermitian.eigenvalues i ^ s * hσ.isHermitian.eigenvalues j ^ (1 - s) *
          ((‖W i j‖ ^ 2) ^ s * (‖W i j‖ ^ 2) ^ (1 - s)) := by rw [hWpow]
    _ = _ := by ring

/-- **Nussbaum–Szkoła projection lower bound.** For any spectral representations
`U diag(λ) Uᴴ` and `V diag(μ) Vᴴ` with nonnegative eigenvalues and any orthogonal projection `E`,
the sum of type-I and type-II errors is bounded below by half the classical minimum error of the
associated Nussbaum–Szkoła distributions. -/
theorem spectral_proj_error_ge_half_sum_min {k : Type*} [Fintype k] [DecidableEq k]
    (U V : unitaryGroup k ℂ) (ev₁ ev₂ : k → ℝ) (h₁ : ∀ i, 0 ≤ ev₁ i) (h₂ : ∀ j, 0 ≤ ev₂ j)
    {E : Matrix k k ℂ} (hEh : E.IsHermitian) (hEid : E * E = E) :
    (1 / 2 : ℝ) * ∑ x : k × k,
      min (ev₁ x.1 * ‖((U : Matrix k k ℂ)ᴴ * (V : Matrix k k ℂ)) x.1 x.2‖ ^ 2)
          (ev₂ x.2 * ‖((U : Matrix k k ℂ)ᴴ * (V : Matrix k k ℂ)) x.1 x.2‖ ^ 2) ≤
      ((U : Matrix k k ℂ) * diagonal (fun i ↦ (ev₁ i : ℂ)) * (U : Matrix k k ℂ)ᴴ *
        (1 - E)).trace.re +
      ((V : Matrix k k ℂ) * diagonal (fun j ↦ (ev₂ j : ℂ)) * (V : Matrix k k ℂ)ᴴ * E).trace.re := by
  let F : Matrix k k ℂ := 1 - E
  have hFh : F.IsHermitian := isHermitian_one.sub hEh
  have hFid : F * F = F := by
    simp only [F, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hEid]
    abel
  have hU2 : (U : Matrix k k ℂ) * (U : Matrix k k ℂ)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem U.property
  have hV2 : (V : Matrix k k ℂ) * (V : Matrix k k ℂ)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem V.property
  let A : Matrix k k ℂ := (U : Matrix k k ℂ)ᴴ * F * (V : Matrix k k ℂ)
  let B : Matrix k k ℂ := (U : Matrix k k ℂ)ᴴ * E * (V : Matrix k k ℂ)
  have htrF : ((U : Matrix k k ℂ) * diagonal (fun i ↦ (ev₁ i : ℂ)) * (U : Matrix k k ℂ)ᴴ *
      F).trace.re = ∑ i : k, ∑ j : k, ev₁ i * ‖A i j‖ ^ 2 := by
    rw [← re_trace_diagonal_mul_conjTranspose ev₁ A]
    congr 1
    calc ((U : Matrix k k ℂ) * diagonal (fun i ↦ (ev₁ i : ℂ)) * (U : Matrix k k ℂ)ᴴ * F).trace
        = ((U : Matrix k k ℂ) *
            (diagonal (fun i ↦ (ev₁ i : ℂ)) * (U : Matrix k k ℂ)ᴴ * (F * F))).trace := by
          rw [hFid]; simp only [Matrix.mul_assoc]
      _ = (diagonal (fun i ↦ (ev₁ i : ℂ)) * (U : Matrix k k ℂ)ᴴ * (F * F) *
            (U : Matrix k k ℂ)).trace := Matrix.trace_mul_comm ..
      _ = (diagonal (fun i ↦ (ev₁ i : ℂ)) * ((U : Matrix k k ℂ)ᴴ * F * (V : Matrix k k ℂ)) *
            ((V : Matrix k k ℂ)ᴴ * Fᴴ * (U : Matrix k k ℂ))).trace := by
          rw [hFh.eq]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (V : Matrix k k ℂ) (V : Matrix k k ℂ)ᴴ, hV2, Matrix.one_mul]
      _ = (diagonal (fun i ↦ (ev₁ i : ℂ)) * A * Aᴴ).trace := by
          simp only [A, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have htrE : ((V : Matrix k k ℂ) * diagonal (fun j ↦ (ev₂ j : ℂ)) * (V : Matrix k k ℂ)ᴴ *
      E).trace.re = ∑ i : k, ∑ j : k, ev₂ j * ‖B i j‖ ^ 2 := by
    have hB' : ((V : Matrix k k ℂ) * diagonal (fun j ↦ (ev₂ j : ℂ)) * (V : Matrix k k ℂ)ᴴ *
        E).trace.re = ∑ j : k, ∑ i : k, ev₂ j * ‖Bᴴ j i‖ ^ 2 := by
      rw [← re_trace_diagonal_mul_conjTranspose ev₂ Bᴴ]
      congr 1
      calc ((V : Matrix k k ℂ) * diagonal (fun j ↦ (ev₂ j : ℂ)) * (V : Matrix k k ℂ)ᴴ * E).trace
          = ((V : Matrix k k ℂ) *
              (diagonal (fun j ↦ (ev₂ j : ℂ)) * (V : Matrix k k ℂ)ᴴ * (E * E))).trace := by
            rw [hEid]; simp only [Matrix.mul_assoc]
        _ = (diagonal (fun j ↦ (ev₂ j : ℂ)) * (V : Matrix k k ℂ)ᴴ * (E * E) *
              (V : Matrix k k ℂ)).trace := Matrix.trace_mul_comm ..
        _ = (diagonal (fun j ↦ (ev₂ j : ℂ)) * ((V : Matrix k k ℂ)ᴴ * Eᴴ * (U : Matrix k k ℂ)) *
              ((U : Matrix k k ℂ)ᴴ * E * (V : Matrix k k ℂ))).trace := by
            rw [hEh.eq]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (U : Matrix k k ℂ) (U : Matrix k k ℂ)ᴴ, hU2, Matrix.one_mul]
        _ = (diagonal (fun j ↦ (ev₂ j : ℂ)) * Bᴴ * (Bᴴ)ᴴ).trace := by
            simp only [B, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hB', Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [conjTranspose_apply]
  have hAB : ∀ i j, A i j + B i j = ((U : Matrix k k ℂ)ᴴ * (V : Matrix k k ℂ)) i j := by
    intro i j
    have hmat : A + B = (U : Matrix k k ℂ)ᴴ * (V : Matrix k k ℂ) := by
      simp only [A, B, F]
      rw [← Matrix.add_mul, ← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]
    exact congrArg (fun M : Matrix k k ℂ ↦ M i j) hmat
  rw [htrF, htrE, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hnorm : ‖((U : Matrix k k ℂ)ᴴ * (V : Matrix k k ℂ)) i j‖ ^ 2 ≤
      2 * (‖A i j‖ ^ 2 + ‖B i j‖ ^ 2) := by
    rw [← hAB i j]
    have htri : ‖A i j + B i j‖ ≤ ‖A i j‖ + ‖B i j‖ := norm_add_le _ _
    nlinarith only [htri, sq_nonneg (‖A i j‖ - ‖B i j‖), norm_nonneg (A i j + B i j)]
  have hmin_eq :
      min (ev₁ i * ‖((U : Matrix k k ℂ)ᴴ * (V : Matrix k k ℂ)) i j‖ ^ 2)
          (ev₂ j * ‖((U : Matrix k k ℂ)ᴴ * (V : Matrix k k ℂ)) i j‖ ^ 2) =
        min (ev₁ i) (ev₂ j) * ‖((U : Matrix k k ℂ)ᴴ * (V : Matrix k k ℂ)) i j‖ ^ 2 :=
    (min_mul_of_nonneg (ev₁ i) (ev₂ j) (sq_nonneg _)).symm
  rw [hmin_eq]
  have hmin0 : 0 ≤ min (ev₁ i) (ev₂ j) := le_min (h₁ i) (h₂ j)
  calc (1 / 2 : ℝ) * (min (ev₁ i) (ev₂ j) * ‖((U : Matrix k k ℂ)ᴴ * (V : Matrix k k ℂ)) i j‖ ^ 2)
      ≤ (1 / 2 : ℝ) * (min (ev₁ i) (ev₂ j) * (2 * (‖A i j‖ ^ 2 + ‖B i j‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm hmin0) (by norm_num)
    _ = min (ev₁ i) (ev₂ j) * ‖A i j‖ ^ 2 + min (ev₁ i) (ev₂ j) * ‖B i j‖ ^ 2 := by ring
    _ ≤ ev₁ i * ‖A i j‖ ^ 2 + ev₂ j * ‖B i j‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

/-- **Nussbaum–Szkoła finite-copy lower bound.** On `N` identical copies, the optimal quantum
binary testing error is bounded below by `(1 / 2) min(p, 1 - p)` times the classical `N`-copy
minimum error of `(nussbaumSzkolaP hρ hσ, nussbaumSzkolaQ hρ hσ)`. -/
theorem optimalHypothesisTestError_iid_ge_nussbaumSzkola {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    (1 / 2 : ℝ) * min p (1 - p) *
      ∑ ω : Fin N → m × m,
        min (∏ t : Fin N, nussbaumSzkolaP hρ hσ (ω t))
            (∏ t : Fin N, nussbaumSzkolaQ hρ hσ (ω t)) ≤
      optimalHypothesisTestError p (piKronecker fun _ : Fin N ↦ ρ)
        (piKronecker fun _ : Fin N ↦ σ) := by
  let ρN := piKronecker fun _ : Fin N ↦ ρ
  let σN := piKronecker fun _ : Fin N ↦ σ
  have hρN : ρN.PosSemidef := piKronecker_posSemidef _ fun _ ↦ hρ
  have hσN : σN.PosSemidef := piKronecker_posSemidef _ fun _ ↦ hσ
  have hρN1 : ρN.trace = 1 := by simp [ρN, trace_piKronecker, hρ1]
  have hσN1 : σN.trace = 1 := by simp [σN, trace_piKronecker, hσ1]
  have hA : (p • ρN - (1 - p) • σN).IsHermitian :=
    (hρN.isHermitian.smul (IsSelfAdjoint.all p)).sub
      (hσN.isHermitian.smul (IsSelfAdjoint.all (1 - p)))
  let E := hA.posPartSupportProj
  have hopt : optimalHypothesisTestError p ρN σN = hypothesisTestError p ρN σN E := by
    rw [optimalHypothesisTestError_eq hρN.isHermitian hσN.isHermitian hρN1 hσN1 p,
      ← hypothesisTestError_posPartSupportProj hρN.isHermitian hσN.isHermitian hρN1 hσN1 p hA]
  rw [hopt, hypothesisTestError]
  have htr1 : 0 ≤ (ρN * (1 - E)).trace.re :=
    hρN.re_trace_mul_nonneg (Matrix.le_iff.mp hA.posPartSupportProj_le_one)
  have htr2 : 0 ≤ (σN * E).trace.re :=
    hσN.re_trace_mul_nonneg hA.posPartSupportProj_posSemidef
  have hprior : min p (1 - p) * ((ρN * (1 - E)).trace.re + (σN * E).trace.re) ≤
      p * (ρN * (1 - E)).trace.re + (1 - p) * (σN * E).trace.re := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) htr1)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) htr2)
  let UN : unitaryGroup (Fin N → m) ℂ :=
    ⟨piKronecker fun _ : Fin N ↦ (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ),
      piKronecker_mem_unitaryGroup fun _ ↦ hρ.isHermitian.eigenvectorUnitary.property⟩
  let VN : unitaryGroup (Fin N → m) ℂ :=
    ⟨piKronecker fun _ : Fin N ↦ (hσ.isHermitian.eigenvectorUnitary : Matrix m m ℂ),
      piKronecker_mem_unitaryGroup fun _ ↦ hσ.isHermitian.eigenvectorUnitary.property⟩
  let ev₁ : (Fin N → m) → ℝ := fun a ↦ ∏ t : Fin N, hρ.isHermitian.eigenvalues (a t)
  let ev₂ : (Fin N → m) → ℝ := fun b ↦ ∏ t : Fin N, hσ.isHermitian.eigenvalues (b t)
  have hρN_spec : ρN = (UN : Matrix (Fin N → m) (Fin N → m) ℂ) *
      diagonal (fun a ↦ (ev₁ a : ℂ)) * (UN : Matrix (Fin N → m) (Fin N → m) ℂ)ᴴ := by
    have h1 : ρ = (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ) *
        diagonal (fun i ↦ (hρ.isHermitian.eigenvalues i : ℂ)) *
        (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
      conv_lhs => rw [hρ.isHermitian.spectral_theorem]
      rfl
    have hev : (fun a : Fin N → m ↦ (ev₁ a : ℂ)) =
        fun a ↦ ∏ t : Fin N, (hρ.isHermitian.eigenvalues (a t) : ℂ) := by
      funext a; simp [ev₁]
    rw [hev, ← piKronecker_diagonal (fun _ : Fin N ↦ fun i ↦ (hρ.isHermitian.eigenvalues i : ℂ))]
    change piKronecker (fun _ : Fin N ↦ ρ) =
      (piKronecker fun _ : Fin N ↦ (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)) *
        (piKronecker fun _ : Fin N ↦ diagonal fun i ↦ (hρ.isHermitian.eigenvalues i : ℂ)) *
        (piKronecker fun _ : Fin N ↦ (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ))ᴴ
    rw [conjTranspose_piKronecker, piKronecker_mul, piKronecker_mul]
    exact congrArg piKronecker (funext fun _ ↦ h1)
  have hσN_spec : σN = (VN : Matrix (Fin N → m) (Fin N → m) ℂ) *
      diagonal (fun b ↦ (ev₂ b : ℂ)) * (VN : Matrix (Fin N → m) (Fin N → m) ℂ)ᴴ := by
    have h1 : σ = (hσ.isHermitian.eigenvectorUnitary : Matrix m m ℂ) *
        diagonal (fun j ↦ (hσ.isHermitian.eigenvalues j : ℂ)) *
        (hσ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
      conv_lhs => rw [hσ.isHermitian.spectral_theorem]
      rfl
    have hev : (fun b : Fin N → m ↦ (ev₂ b : ℂ)) =
        fun b ↦ ∏ t : Fin N, (hσ.isHermitian.eigenvalues (b t) : ℂ) := by
      funext b; simp [ev₂]
    rw [hev, ← piKronecker_diagonal (fun _ : Fin N ↦ fun j ↦ (hσ.isHermitian.eigenvalues j : ℂ))]
    change piKronecker (fun _ : Fin N ↦ σ) =
      (piKronecker fun _ : Fin N ↦ (hσ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)) *
        (piKronecker fun _ : Fin N ↦ diagonal fun j ↦ (hσ.isHermitian.eigenvalues j : ℂ)) *
        (piKronecker fun _ : Fin N ↦ (hσ.isHermitian.eigenvectorUnitary : Matrix m m ℂ))ᴴ
    rw [conjTranspose_piKronecker, piKronecker_mul, piKronecker_mul]
    exact congrArg piKronecker (funext fun _ ↦ h1)
  have hspec := spectral_proj_error_ge_half_sum_min UN VN ev₁ ev₂
    (fun a ↦ Finset.prod_nonneg fun t _ ↦ hρ.eigenvalues_nonneg _)
    (fun b ↦ Finset.prod_nonneg fun t _ ↦ hσ.eigenvalues_nonneg _)
    hA.posPartSupportProj_posSemidef.isHermitian
    hA.posPartSupportProj_mul_posPartSupportProj
  rw [← hρN_spec, ← hσN_spec] at hspec
  let WN : Matrix (Fin N → m) (Fin N → m) ℂ :=
    (UN : Matrix (Fin N → m) (Fin N → m) ℂ)ᴴ * (VN : Matrix (Fin N → m) (Fin N → m) ℂ)
  have hsum_eq :
      ∑ ω : Fin N → m × m,
          min (∏ t : Fin N, nussbaumSzkolaP hρ hσ (ω t))
              (∏ t : Fin N, nussbaumSzkolaQ hρ hσ (ω t)) =
        ∑ x : (Fin N → m) × (Fin N → m),
          min (ev₁ x.1 * ‖WN x.1 x.2‖ ^ 2) (ev₂ x.2 * ‖WN x.1 x.2‖ ^ 2) := by
    let e := Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ m) (fun _ ↦ m)
    refine Fintype.sum_equiv e _ _ fun ω ↦ ?_
    have hUV : WN (e ω).1 (e ω).2 =
        ∏ t : Fin N, ((hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ *
          (hσ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)) (ω t).1 (ω t).2 := by
      simp only [WN, UN, VN, conjTranspose_piKronecker, piKronecker_mul, piKronecker_apply, e]
      rfl
    have hnorm : ‖WN (e ω).1 (e ω).2‖ ^ 2 =
        ∏ t : Fin N, ‖((hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ *
          (hσ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)) (ω t).1 (ω t).2‖ ^ 2 := by
      rw [hUV, norm_prod, Finset.prod_pow]
    rw [hnorm]
    simp only [ev₁, ev₂, nussbaumSzkolaP, nussbaumSzkolaQ, ← Finset.prod_mul_distrib, e]
    rfl
  rw [hsum_eq]
  have hmin_nonneg : 0 ≤ min p (1 - p) := le_min hp.1 (sub_nonneg.mpr hp.2)
  calc (1 / 2 : ℝ) * min p (1 - p) * _
      = min p (1 - p) * ((1 / 2 : ℝ) * _) := by ring
    _ ≤ min p (1 - p) * ((ρN * (1 - E)).trace.re + (σN * E).trace.re) :=
        mul_le_mul_of_nonneg_left hspec hmin_nonneg
    _ ≤ p * (ρN * (1 - E)).trace.re + (1 - p) * (σN * E).trace.re := hprior

end NussbaumSzkola

/-! ### Asymptotic quantum Chernoff rate equality (Wolf Equation 8.44) -/

section Asymptotics

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The optimal one-copy Chernoff overlap `inf_{s ∈ [0, 1]} Re tr[ρ^s σ^{1 - s}]`.
Wolf, Equation (8.44), `ch08_distance_measures.tex`, lines 568–590. -/
def chernoffOverlapInf (ρ σ : Matrix m m ℂ) : ℝ :=
  sInf ((fun s : ℝ ↦ petzOverlap s ρ σ) '' Set.Icc (0 : ℝ) 1)

theorem chernoffOverlapInf_nonneg (ρ σ : Matrix m m ℂ) : 0 ≤ chernoffOverlapInf ρ σ :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ petzOverlap_nonneg _ ρ σ

theorem chernoffOverlapInf_le_petzOverlap (ρ σ : Matrix m m ℂ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    chernoffOverlapInf ρ σ ≤ petzOverlap s ρ σ :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ petzOverlap_nonneg _ ρ σ⟩ ⟨s, hs, rfl⟩

/-- The quantum Chernoff infimum over `[0, 1]` agrees with the classical infimum of the
common-support Nussbaum–Szkoła overlap, even for singular states where `petzOverlap` jumps up to
`1` at the endpoints `s = 0, 1`. -/
private theorem chernoffOverlapInf_eq_overlapInf {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    chernoffOverlapInf ρ σ =
      overlapInf (nussbaumSzkolaP hρ hσ) (nussbaumSzkolaQ hρ hσ) := by
  let P := nussbaumSzkolaP hρ hσ
  let Q := nussbaumSzkolaQ hρ hσ
  have hopen : ∀ s ∈ Set.Ioo (0 : ℝ) 1, petzOverlap s ρ σ = overlap P Q s := by
    intro s hs
    rw [petzOverlap_eq_sum_nussbaumSzkola hρ hσ ⟨hs.1.le, hs.2.le⟩, overlap]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    simp only [commonSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hx
    rcases hx with hP0 | hQ0
    · have : P x = 0 := le_antisymm hP0 (nussbaumSzkolaP_nonneg hρ hσ x)
      rw [this, Real.zero_rpow hs.1.ne', zero_mul]
    · have : Q x = 0 := le_antisymm hQ0 (nussbaumSzkolaQ_nonneg hρ hσ x)
      rw [this, Real.zero_rpow (sub_pos.mpr hs.2).ne', mul_zero]
  have hle_all : ∀ s ∈ Set.Icc (0 : ℝ) 1, overlap P Q s ≤ petzOverlap s ρ σ := by
    intro s hs
    rw [petzOverlap_eq_sum_nussbaumSzkola hρ hσ hs, overlap]
    exact Finset.sum_le_univ_sum_of_nonneg fun x ↦
      mul_nonneg (Real.rpow_nonneg (nussbaumSzkolaP_nonneg hρ hσ x) _)
        (Real.rpow_nonneg (nussbaumSzkolaQ_nonneg hρ hσ x) _)
  apply le_antisymm
  · refine le_csInf ((Set.nonempty_Icc.mpr (by norm_num)).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    by_contra hlt
    push Not at hlt
    have hcont := (continuous_overlap P Q).continuousAt (x := s)
    have hmem : {t | overlap P Q t < chernoffOverlapInf ρ σ} ∈ nhds s :=
      hcont.preimage_mem_nhds (Iio_mem_nhds hlt)
    rw [Metric.mem_nhds_iff] at hmem
    obtain ⟨δ, hδ, hball⟩ := hmem
    let t : ℝ := if s = 0 then min (1 / 2) (δ / 2)
      else if s = 1 then max (1 / 2) (1 - δ / 2) else s
    have ht_open : t ∈ Set.Ioo (0 : ℝ) 1 := by
      simp only [t]
      split_ifs with h0 h1
      · exact ⟨lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num)⟩
      · exact ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _),
          max_lt (by norm_num) (by linarith)⟩
      · exact ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
    have ht_ball : t ∈ Metric.ball s δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      simp only [t]
      split_ifs with h0 h1
      · subst h0
        rw [sub_zero, abs_of_pos (lt_min (by norm_num) (by linarith))]
        exact (min_le_right _ _).trans_lt (by linarith)
      · subst h1
        rw [abs_of_neg (sub_neg.mpr (max_lt (by norm_num) (by linarith)))]
        have : 1 - δ / 2 ≤ max (1 / 2) (1 - δ / 2) := le_max_right _ _
        linarith
      · simp [hδ]
    have hlt' : overlap P Q t < chernoffOverlapInf ρ σ := hball ht_ball
    rw [← hopen t ht_open] at hlt'
    exact not_lt_of_ge (chernoffOverlapInf_le_petzOverlap ρ σ ⟨ht_open.1.le, ht_open.2.le⟩) hlt'
  · refine le_csInf ((Set.nonempty_Icc.mpr (by norm_num)).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hmem : overlap P Q s ∈ overlap P Q '' Set.Icc (0 : ℝ) 1 := ⟨s, hs, rfl⟩
    have hle : overlapInf P Q ≤ overlap P Q s :=
      csInf_le ⟨0, by rintro _ ⟨t, -, rfl⟩; exact overlap_nonneg P Q t⟩ hmem
    exact hle.trans (hle_all s hs)

/-- **Quantum Chernoff converse.** When `0 < chernoffOverlapInf ρ σ` and `p ∈ (0, 1)`, for every
`ε > 0` the `N`-copy optimal error is eventually bounded below by
`(1 / 4) min(p, 1 - p) exp(N (log (chernoffOverlapInf ρ σ) - ε))`.

Wolf, Equation (8.44), `ch08_distance_measures.tex`, lines 568–590. -/
theorem exists_optimalHypothesisTestError_iid_ge_exp {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < chernoffOverlapInf ρ σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (1 / 4 : ℝ) * min p (1 - p) *
          Real.exp ((N : ℝ) * (Real.log (chernoffOverlapInf ρ σ) - ε)) ≤
        optimalHypothesisTestError p (piKronecker fun _ : Fin N ↦ ρ)
          (piKronecker fun _ : Fin N ↦ σ) := by
  have hne : (commonSupp (nussbaumSzkolaP hρ hσ) (nussbaumSzkolaQ hρ hσ)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : chernoffOverlapInf ρ σ = 0 := by
      rw [chernoffOverlapInf_eq_overlapInf hρ hσ]
      have hconst : ∀ s, overlap (nussbaumSzkolaP hρ hσ)
          (nussbaumSzkolaQ hρ hσ) s = 0 := fun s ↦ by
        simp [overlap, hemp]
      simp [overlapInf, hconst]
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_min_iid_ge_exp (nussbaumSzkolaP_nonneg hρ hσ)
    (nussbaumSzkolaQ_nonneg hρ hσ) hne hε
  rw [← chernoffOverlapInf_eq_overlapInf hρ hσ] at hN₀
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hns := optimalHypothesisTestError_iid_ge_nussbaumSzkola hρ hσ hρ1 hσ1
    ⟨hp.1.le, hp.2.le⟩ N
  have hmin_nn : 0 ≤ min p (1 - p) := le_min hp.1.le (sub_nonneg.mpr hp.2.le)
  calc (1 / 4 : ℝ) * min p (1 - p) *
          Real.exp ((N : ℝ) * (Real.log (chernoffOverlapInf ρ σ) - ε))
      = (1 / 2 : ℝ) * min p (1 - p) *
          ((1 / 2 : ℝ) * Real.exp ((N : ℝ) * (Real.log (chernoffOverlapInf ρ σ) - ε))) := by ring
    _ ≤ (1 / 2 : ℝ) * min p (1 - p) *
          ∑ ω : Fin N → m × m, min (∏ t : Fin N, nussbaumSzkolaP hρ hσ (ω t))
            (∏ t : Fin N, nussbaumSzkolaQ hρ hσ (ω t)) :=
        mul_le_mul_of_nonneg_left (hN₀ N hN) (mul_nonneg (by norm_num) hmin_nn)
    _ ≤ _ := hns

/-- **Orthogonal-support case of Wolf Equation (8.44).** If `chernoffOverlapInf ρ σ = 0`, then
the optimal testing error vanishes identically for every copy count `N ≥ 1`. -/
theorem optimalHypothesisTestError_iid_eq_zero_of_chernoffOverlapInf_eq_zero {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : chernoffOverlapInf ρ σ = 0)
    {N : ℕ} (hN : 1 ≤ N) :
    optimalHypothesisTestError p (piKronecker fun _ : Fin N ↦ ρ)
      (piKronecker fun _ : Fin N ↦ σ) = 0 := by
  have hemp : commonSupp (nussbaumSzkolaP hρ hσ) (nussbaumSzkolaQ hρ hσ) = ∅ := by
    by_contra hne
    have hpos : 0 < chernoffOverlapInf ρ σ := by
      rw [chernoffOverlapInf_eq_overlapInf hρ hσ]
      obtain ⟨s₀, hs₀, hmin⟩ :=
        isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
          (continuous_overlap (nussbaumSzkolaP hρ hσ)
            (nussbaumSzkolaQ hρ hσ)).continuousOn
      have hle : overlap (nussbaumSzkolaP hρ hσ) (nussbaumSzkolaQ hρ hσ) s₀ ≤
          overlapInf (nussbaumSzkolaP hρ hσ) (nussbaumSzkolaQ hρ hσ) := by
        refine le_csInf ((Set.nonempty_Icc.mpr (by norm_num)).image _) ?_
        rintro _ ⟨s, hs, rfl⟩
        exact hmin hs
      exact (overlap_pos (Finset.ne_empty_iff_nonempty.symm.mpr hne) s₀).trans_le hle
    linarith
  have hhalf : petzOverlap (1 / 2) ρ σ = 0 := by
    rw [petzOverlap_eq_sum_nussbaumSzkola hρ hσ (by norm_num)]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hx : x ∉ commonSupp (nussbaumSzkolaP hρ hσ) (nussbaumSzkolaQ hρ hσ) := by
      rw [hemp]; exact Finset.notMem_empty x
    simp only [commonSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hx
    rcases hx with hP0 | hQ0
    · have : nussbaumSzkolaP hρ hσ x = 0 := le_antisymm hP0 (nussbaumSzkolaP_nonneg hρ hσ x)
      rw [this, Real.zero_rpow (by norm_num), zero_mul]
    · have : nussbaumSzkolaQ hρ hσ x = 0 := le_antisymm hQ0 (nussbaumSzkolaQ_nonneg hρ hσ x)
      rw [this, Real.zero_rpow (by norm_num), mul_zero]
  have hle := optimalHypothesisTestError_iid_le hρ hσ hρ1 hσ1 hp (s := 1 / 2) (by norm_num) N
  rw [hhalf, zero_pow (by omega), mul_zero] at hle
  have hρN : (piKronecker fun _ : Fin N ↦ ρ).PosSemidef :=
    piKronecker_posSemidef (fun _ : Fin N ↦ ρ) fun _ ↦ hρ
  have hσN : (piKronecker fun _ : Fin N ↦ σ).PosSemidef :=
    piKronecker_posSemidef (fun _ : Fin N ↦ σ) fun _ ↦ hσ
  have hge := optimalHypothesisTestError_nonneg hρN hσN
    (by simp [trace_piKronecker, hρ1]) (by simp [trace_piKronecker, hσ1]) hp
  linarith

/-- **Quantum Chernoff asymptotic rate equality (positive overlap).** For density matrices `ρ, σ`
with `0 < chernoffOverlapInf ρ σ` and any prior `p ∈ (0, 1)`, the per-copy logarithmic error rate
converges to `-Real.log (chernoffOverlapInf ρ σ)`.

Wolf, Equation (8.44), `ch08_distance_measures.tex`, lines 568–590. -/
theorem tendsto_neg_inv_mul_log_optimalHypothesisTestError_iid {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < chernoffOverlapInf ρ σ) :
    Filter.Tendsto
      (fun N : ℕ ↦ -(1 / (N : ℝ)) * Real.log (optimalHypothesisTestError p
        (piKronecker fun _ : Fin N ↦ ρ) (piKronecker fun _ : Fin N ↦ σ)))
      Filter.atTop (nhds (-Real.log (chernoffOverlapInf ρ σ))) := by
  set q := chernoffOverlapInf ρ σ
  have hmin_pos : 0 < min p (1 - p) := lt_min hp.1 (sub_pos.mpr hp.2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ :=
    exists_optimalHypothesisTestError_iid_ge_exp hρ hσ hρ1 hσ1 hp hq (half_pos hε)
  have hlt_exp : q < q * Real.exp ε := lt_mul_of_one_lt_right hq (Real.one_lt_exp_iff.mpr hε)
  obtain ⟨_, ⟨s₁, hs₁, rfl⟩, hs₁_lt⟩ := exists_lt_of_csInf_lt
    ((Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)).image _) hlt_exp
  have hs₁_pos : 0 < petzOverlap s₁ ρ σ := hq.trans_le (chernoffOverlapInf_le_petzOverlap ρ σ hs₁)
  have hlog_s₁ : Real.log (petzOverlap s₁ ρ σ) < Real.log q + ε := by
    rw [← Real.log_exp ε, ← Real.log_mul hq.ne' (Real.exp_pos ε).ne']
    exact Real.log_lt_log hs₁_pos hs₁_lt
  set c := (1 / 4 : ℝ) * min p (1 - p)
  have hc_pos : 0 < c := mul_pos (by norm_num) hmin_pos
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max 1 (2 * |Real.log c| / ε))
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by
    have : (1 : ℝ) < N₂ := lt_of_le_of_lt (le_max_left _ _) hN₂
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (this.le.trans (Nat.cast_le.mpr hN2))
  have he_ge : c * Real.exp ((N : ℝ) * (Real.log q - ε / 2)) ≤
      optimalHypothesisTestError p (piKronecker fun _ : Fin N ↦ ρ)
        (piKronecker fun _ : Fin N ↦ σ) := hN₁ N hN1
  have he_pos : 0 < optimalHypothesisTestError p (piKronecker fun _ : Fin N ↦ ρ)
      (piKronecker fun _ : Fin N ↦ σ) :=
    (mul_pos hc_pos (Real.exp_pos _)).trans_le he_ge
  have he_le : optimalHypothesisTestError p (piKronecker fun _ : Fin N ↦ ρ)
      (piKronecker fun _ : Fin N ↦ σ) ≤ Real.exp ((N : ℝ) * Real.log (petzOverlap s₁ ρ σ)) :=
    optimalHypothesisTestError_iid_le_exp hρ hσ hρ1 hσ1 ⟨hp.1.le, hp.2.le⟩ hs₁ hs₁_pos N
  have hlog_ge : Real.log c + (N : ℝ) * (Real.log q - ε / 2) ≤
      Real.log (optimalHypothesisTestError p (piKronecker fun _ : Fin N ↦ ρ)
        (piKronecker fun _ : Fin N ↦ σ)) := by
    have h := Real.log_le_log (mul_pos hc_pos (Real.exp_pos _)) he_ge
    rwa [Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  have hlog_le : Real.log (optimalHypothesisTestError p (piKronecker fun _ : Fin N ↦ ρ)
        (piKronecker fun _ : Fin N ↦ σ)) ≤ (N : ℝ) * Real.log (petzOverlap s₁ ρ σ) := by
    have h := Real.log_le_log he_pos he_le
    rwa [Real.log_exp] at h
  have hinv_pos : 0 < 1 / (N : ℝ) := one_div_pos.mpr hNpos
  have hupper : -(1 / (N : ℝ)) * Real.log (optimalHypothesisTestError p
      (piKronecker fun _ : Fin N ↦ ρ) (piKronecker fun _ : Fin N ↦ σ)) ≤
      -Real.log q + ε / 2 + |Real.log c| / (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hinv_pos.le
    have hcancel : (1 / (N : ℝ)) * (Real.log c + (N : ℝ) * (Real.log q - ε / 2)) =
        Real.log c / (N : ℝ) + Real.log q - ε / 2 := by field_simp; ring
    rw [hcancel] at hmul
    have habs : -(Real.log c / (N : ℝ)) ≤ |Real.log c| / (N : ℝ) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (neg_le_abs _) hNpos.le
    linarith
  have hlower : -Real.log q - ε <
      -(1 / (N : ℝ)) * Real.log (optimalHypothesisTestError p
        (piKronecker fun _ : Fin N ↦ ρ) (piKronecker fun _ : Fin N ↦ σ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le hinv_pos.le
    have hcancel : (1 / (N : ℝ)) * ((N : ℝ) * Real.log (petzOverlap s₁ ρ σ)) =
        Real.log (petzOverlap s₁ ρ σ) := by field_simp
    rw [hcancel] at hmul
    linarith
  have hrem : |Real.log c| / (N : ℝ) < ε / 2 := by
    have hNbig : 2 * |Real.log c| / ε < (N : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (hN₂.trans_le (Nat.cast_le.mpr hN2))
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hε] at hNbig
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Extended-real negative logarithm taking `x ≤ 0` to `⊤` and `x > 0` to `-Real.log x`. -/
def extendedNegLog (x : ℝ) : EReal :=
  if x ≤ 0 then ⊤ else ((-Real.log x : ℝ) : EReal)

/-- Per-copy error exponent in `EReal`: `⊤` when `e ≤ 0` and `-(1 / N) log e` when `e > 0`. -/
def chernoffErrorRate (e : ℝ) (N : ℕ) : EReal :=
  if e ≤ 0 then ⊤ else ((-(1 / (N : ℝ)) * Real.log e : ℝ) : EReal)

/-- **Full quantum Chernoff theorem (Wolf Equation 8.44, including singular and orthogonal
states).** For arbitrary density matrices `ρ, σ` and any prior `p ∈ (0, 1)`, the extended-real
per-copy error exponent converges to `extendedNegLog (chernoffOverlapInf ρ σ)` (`-log q*` when
`q* > 0`, and `⊤` when `q* = 0`).

Wolf, Equation (8.44), `ch08_distance_measures.tex`, lines 568–590. -/
theorem tendsto_chernoffErrorRate_iid {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ chernoffErrorRate
        (optimalHypothesisTestError p (piKronecker fun _ : Fin N ↦ ρ)
          (piKronecker fun _ : Fin N ↦ σ)) N)
      Filter.atTop (nhds (extendedNegLog (chernoffOverlapInf ρ σ))) := by
  by_cases hq : chernoffOverlapInf ρ σ = 0
  · have hlim : extendedNegLog (chernoffOverlapInf ρ σ) = ⊤ := by simp [extendedNegLog, hq]
    rw [hlim]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have h0 := optimalHypothesisTestError_iid_eq_zero_of_chernoffOverlapInf_eq_zero hρ hσ hρ1 hσ1
      ⟨hp.1.le, hp.2.le⟩ hq hN
    simp [chernoffErrorRate, h0]
  · have hqpos : 0 < chernoffOverlapInf ρ σ :=
      lt_of_le_of_ne (chernoffOverlapInf_nonneg ρ σ) (Ne.symm hq)
    have hlim : extendedNegLog (chernoffOverlapInf ρ σ) =
        ((-Real.log (chernoffOverlapInf ρ σ) : ℝ) : EReal) := by
      simp [extendedNegLog, not_le.mpr hqpos]
    rw [hlim]
    have hreal := tendsto_neg_inv_mul_log_optimalHypothesisTestError_iid hρ hσ hρ1 hσ1 hp hqpos
    have hcoe : Filter.Tendsto
        (fun N : ℕ ↦ ((-(1 / (N : ℝ)) * Real.log (optimalHypothesisTestError p
          (piKronecker fun _ : Fin N ↦ ρ) (piKronecker fun _ : Fin N ↦ σ)) : ℝ) : EReal))
        Filter.atTop (nhds ((-Real.log (chernoffOverlapInf ρ σ) : ℝ) : EReal)) :=
      ((EReal.continuous_coe_iff.mpr continuous_id).tendsto _).comp hreal
    obtain ⟨N₀, hN₀⟩ :=
      exists_optimalHypothesisTestError_iid_ge_exp hρ hσ hρ1 hσ1 hp hqpos zero_lt_one
    refine hcoe.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    have hmin_pos : 0 < min p (1 - p) := lt_min hp.1 (sub_pos.mpr hp.2)
    have he_pos : 0 < optimalHypothesisTestError p (piKronecker fun _ : Fin N ↦ ρ)
        (piKronecker fun _ : Fin N ↦ σ) :=
      (mul_pos (mul_pos (by norm_num) hmin_pos) (Real.exp_pos _)).trans_le (hN₀ N hN)
    simp [chernoffErrorRate, not_le.mpr he_pos]

end Asymptotics

end Matrix
