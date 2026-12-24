/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.PiKronecker
public import QICLean.Channel.Schwarz.PetzOverlapDataProcessing
public import QICLean.Entropy.VonNeumann.Entropy
import QICLean.Channel.Positive.QuantumChernoff
import QICLean.Channel.Schwarz.PetzOverlapReverse
import QICLean.Entropy.Relative.Relations
import QICLean.Entropy.Relative.TensorAdditivity
import Aesop.Main
import QICLean.Algebra.Kronecker.KroneckerFactorPositivity
import QICLean.Entropy.Relative.KleinInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quantum Stein converse and error functional

This module defines the asymmetric binary quantum hypothesis testing error
`Matrix.quantumSteinError` (Wolf, Equation (8.45)) and establishes the
finite-copy and asymptotic Quantum Stein converse (Wolf, Equations (8.51)–(8.53)),
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 588–592 and 644–657.

## Proof summary

On `ker σ ⊆ ker ρ`, the cumulant generating function
`f(s) = log Q_{1 + s}(ρ, σ)` is smooth near `s = 0` with `f(0) = 0` and
`f'(0) = D(ρ ‖ σ)` (`hasDerivAt_log_petzOverlap_one_add`). Applying Wolf
Equation (8.55) (`re_trace_posPart_le_rpow_mul_rpow_neg`) to `A = ρ^{⊗n}` and
`B = exp(λ n) • σ^{⊗n}` yields Equation (8.53)
(`quantumSteinError_ge_exp_sub`), and choosing `λ = D(ρ ‖ σ) + δ` with small
`s > 0` yields the asymptotic lower bound on `β_n(ε)`
(`exists_quantumSteinError_ge_exp`).

## Scope and support conventions

**Scope restriction (finite support domain):** `quantumRelativeEntropy` uses
the totalized logarithm `log 0 = 0`, which equals the Umegaki relative entropy
`S(ρ | σ)` precisely when `ker σ ⊆ ker ρ`. The cumulant-derivative and converse
theorems in this module (`Matrix.petzOverlap_one_add_pos_of_ker_le`,
`Matrix.hasDerivAt_log_petzOverlap_one_add`, `Matrix.quantumSteinError_ge_exp_sub`,
and `Matrix.exists_quantumSteinError_ge_exp`) restrict to `ker σ ⊆ ker ρ`, the
exact domain where the source relative entropy is finite; `Matrix.quantumSteinError`
and its basic bounds (`Matrix.quantumSteinError_nonneg`,
`Matrix.quantumSteinError_le_one`, `Matrix.quantumSteinError_le_of_effect`) carry
no support restriction. See
`docs/paper-gaps/wolf_ch8_petz_reverse_and_stein_domain.tex`.

## Main definitions

* `Matrix.quantumSteinError` — minimum type-II error `β_n(ε)` (Wolf Eq. 8.45).

## Main results

* `Matrix.quantumSteinError_nonneg`, `Matrix.quantumSteinError_le_one`,
  `Matrix.quantumSteinError_le_of_effect` — basic bounds on `β_n(ε)`.
* `Matrix.petzOverlap_one_add_pos_of_ker_le` — strict positivity of `Q_{1 + s}(ρ, σ)`.
* `Matrix.hasDerivAt_log_petzOverlap_one_add` — `f'(0) = D(ρ ‖ σ)`.
* `Matrix.quantumSteinError_ge_exp_sub` — finite-copy converse (Wolf Eqs. 8.51–8.53).
* `Matrix.exists_quantumSteinError_ge_exp` — asymptotic Stein converse.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder BigOperators Topology Matrix.Norms.L2Operator
open Filter

noncomputable section

namespace Matrix

variable {m : Type} [Fintype m] [DecidableEq m]

/-! ### Definition and basic properties (Wolf Equation 8.45) -/

/-- Minimum type-II error probability in asymmetric binary quantum hypothesis
testing on `n` copies:
`β_n(ε) = inf { Re tr[σ^{⊗n} P] | 0 ≤ P ≤ 1, Re tr[ρ^{⊗n} (1 - P)] ≤ ε }`.

Wolf, Equation (8.45), `Notes/WolfNoteTexSource/ch08_distance_measures.tex`,
lines 588–591. -/
def quantumSteinError (n : ℕ) (ρ σ : Matrix m m ℂ) (ε : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ P : Matrix (Fin n → m) (Fin n → m) ℂ,
    P.PosSemidef ∧ (1 - P).PosSemidef ∧
    ((piKronecker fun _ : Fin n ↦ ρ) * (1 - P)).trace.re ≤ ε ∧
    x = ((piKronecker fun _ : Fin n ↦ σ) * P).trace.re}

private lemma quantumSteinError_bddBelow (n : ℕ) (ρ : Matrix m m ℂ) {σ : Matrix m m ℂ}
    (hσ : σ.PosSemidef) (ε : ℝ) :
    BddBelow {x : ℝ | ∃ P : Matrix (Fin n → m) (Fin n → m) ℂ,
      P.PosSemidef ∧ (1 - P).PosSemidef ∧
      ((piKronecker fun _ : Fin n ↦ ρ) * (1 - P)).trace.re ≤ ε ∧
      x = ((piKronecker fun _ : Fin n ↦ σ) * P).trace.re} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨P, hP, _, _, rfl⟩
  exact (piKronecker_posSemidef (fun _ : Fin n ↦ σ) (fun _ ↦ hσ)).re_trace_mul_nonneg hP

private lemma quantumSteinError_one_mem (n : ℕ) (ρ : Matrix m m ℂ) {σ : Matrix m m ℂ}
    (hσ1 : σ.trace = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (1 : ℝ) ∈ {x : ℝ | ∃ P : Matrix (Fin n → m) (Fin n → m) ℂ,
      P.PosSemidef ∧ (1 - P).PosSemidef ∧
      ((piKronecker fun _ : Fin n ↦ ρ) * (1 - P)).trace.re ≤ ε ∧
      x = ((piKronecker fun _ : Fin n ↦ σ) * P).trace.re} := by
  refine ⟨1, PosSemidef.one, by simpa using PosSemidef.zero, by simpa using hε, ?_⟩
  simp [trace_piKronecker, hσ1]

/-- The minimum type-II error is nonnegative whenever `σ ≥ 0`. -/
theorem quantumSteinError_nonneg (n : ℕ) (ρ : Matrix m m ℂ) {σ : Matrix m m ℂ}
    (hσ : σ.PosSemidef) (ε : ℝ) :
    0 ≤ quantumSteinError n ρ σ ε := by
  apply Real.sInf_nonneg
  rintro _ ⟨P, hP, _, _, rfl⟩
  exact (piKronecker_posSemidef (fun _ : Fin n ↦ σ) (fun _ ↦ hσ)).re_trace_mul_nonneg hP

/-- The minimum type-II error is at most `1` for any normalized `σ` and `ε ≥ 0`. -/
theorem quantumSteinError_le_one (n : ℕ) (ρ : Matrix m m ℂ) {σ : Matrix m m ℂ}
    (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    quantumSteinError n ρ σ ε ≤ 1 :=
  csInf_le (quantumSteinError_bddBelow n ρ hσ ε) (quantumSteinError_one_mem n ρ hσ1 hε)

/-- Any feasible effect `0 ≤ P ≤ 1` with `Re tr[ρ^{⊗n}(1 - P)] ≤ ε` upper-bounds
`quantumSteinError n ρ σ ε`. -/
theorem quantumSteinError_le_of_effect {n : ℕ} {ρ σ : Matrix m m ℂ}
    (hσ : σ.PosSemidef) {ε : ℝ} {P : Matrix (Fin n → m) (Fin n → m) ℂ}
    (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef)
    (hI : ((piKronecker fun _ : Fin n ↦ ρ) * (1 - P)).trace.re ≤ ε) :
    quantumSteinError n ρ σ ε ≤ ((piKronecker fun _ : Fin n ↦ σ) * P).trace.re :=
  csInf_le (quantumSteinError_bddBelow n ρ hσ ε) ⟨P, hP, h1P, hI, rfl⟩

/-! ### Cumulant derivative and Wolf Equations (8.51)–(8.53) -/

private lemma petzOverlap_one_add_eq_double_sum {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) {s : ℝ} (hs : -1 < s) :
    petzOverlap (1 + s) ρ σ =
      ∑ i : m, ∑ j : m,
        if 0 < hρ.isHermitian.eigenvalues i ∧ 0 < hσ.isHermitian.eigenvalues j then
          hρ.isHermitian.eigenvalues i ^ (1 + s) *
            hσ.isHermitian.eigenvalues j ^ (-s) *
            Complex.normSq (((star (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)) *
              (hσ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)) i j)
        else 0 := by
  unfold petzOverlap
  rw [show (1 : ℝ) - (1 + s) = -s by ring]
  have h1 : ρ ^ (1 + s) = hρ.isHermitian.cfc (fun x : ℝ ↦ x ^ (1 + s)) := by
    rw [CFC.rpow_eq_cfc_real, hρ.isHermitian.cfc_eq]
  have h2 : σ ^ (-s) = hσ.isHermitian.cfc (fun x : ℝ ↦ x ^ (-s)) := by
    rw [CFC.rpow_eq_cfc_real, hσ.isHermitian.cfc_eq]
  rw [h1, h2, re_trace_cfc_mul_cfc_eq_double_sum hρ.isHermitian hσ.isHermitian]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases (hρ.eigenvalues_nonneg i).eq_or_lt with hi0 | hipos
  · simp only [← hi0, lt_irrefl, false_and, ↓reduceIte]
    rw [Real.zero_rpow (by linarith), zero_mul, zero_mul]
  · rcases (hσ.eigenvalues_nonneg j).eq_or_lt with hj0 | hjpos
    · have hzero := eigenvalues_mul_normSq_eq_zero_of_ker_le hρ hσ.isHermitian hsupp i j hj0.symm
      have hP0 : Complex.normSq (((star (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)) *
          (hσ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)) i j) = 0 :=
        (mul_eq_zero.mp hzero).resolve_left hipos.ne'
      simp [← hj0, hP0]
    · simp [hipos, hjpos]

/-- On `ker σ ⊆ ker ρ`, `Q_{1 + s}(ρ, σ) > 0` for all `s > -1` whenever `tr ρ = 1`. -/
theorem petzOverlap_one_add_pos_of_ker_le {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef)
    (hsupp : ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) {s : ℝ} (hs : -1 < s) :
    0 < petzOverlap (1 + s) ρ σ := by
  let P : m → m → ℝ := fun i j ↦
    Complex.normSq (((star (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)) *
      (hσ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)) i j)
  have hsum0 : ∑ i : m, ∑ j : m,
      (if 0 < hρ.isHermitian.eigenvalues i ∧ 0 < hσ.isHermitian.eigenvalues j then
        hρ.isHermitian.eigenvalues i * P i j else 0) = 1 := by
    have h0 := petzOverlap_one_add_eq_double_sum hρ hσ hsupp (s := 0) (by norm_num)
    simp only [add_zero, neg_zero, Real.rpow_one, Real.rpow_zero, mul_one] at h0
    have hval : petzOverlap 1 ρ σ = 1 := by
      rw [petzOverlap_one hρ hσ, hρ1, Complex.one_re]
    exact h0.symm.trans hval
  have hex : ∃ i j : m,
      0 < hρ.isHermitian.eigenvalues i ∧ 0 < hσ.isHermitian.eigenvalues j ∧ 0 < P i j := by
    by_contra hall
    push Not at hall
    have hle : ∑ i : m, ∑ j : m,
        (if 0 < hρ.isHermitian.eigenvalues i ∧ 0 < hσ.isHermitian.eigenvalues j then
          hρ.isHermitian.eigenvalues i * P i j else 0) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
      split_ifs with h
      · exact mul_nonpos_of_nonneg_of_nonpos h.1.le (hall i j h.1 h.2)
      · exact le_rfl
    linarith
  obtain ⟨i₀, j₀, hi₀, hj₀, hP₀⟩ := hex
  rw [petzOverlap_one_add_eq_double_sum hρ hσ hsupp hs]
  have hterm_nn : ∀ i j : m,
      0 ≤ (if 0 < hρ.isHermitian.eigenvalues i ∧ 0 < hσ.isHermitian.eigenvalues j then
        hρ.isHermitian.eigenvalues i ^ (1 + s) * hσ.isHermitian.eigenvalues j ^ (-s) * P i j
        else 0) := fun i j ↦ by
    split_ifs with h
    · exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos h.1 _).le
        (Real.rpow_pos_of_pos h.2 _).le) (Complex.normSq_nonneg _)
    · exact le_rfl
  have hsingle :
      (if 0 < hρ.isHermitian.eigenvalues i₀ ∧ 0 < hσ.isHermitian.eigenvalues j₀ then
        hρ.isHermitian.eigenvalues i₀ ^ (1 + s) *
          hσ.isHermitian.eigenvalues j₀ ^ (-s) * P i₀ j₀
      else 0) ≤
      ∑ i : m, ∑ j : m,
        if 0 < hρ.isHermitian.eigenvalues i ∧ 0 < hσ.isHermitian.eigenvalues j then
          hρ.isHermitian.eigenvalues i ^ (1 + s) * hσ.isHermitian.eigenvalues j ^ (-s) * P i j
        else 0 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ ∑ j : m,
      if 0 < hρ.isHermitian.eigenvalues i ∧ 0 < hσ.isHermitian.eigenvalues j then
        hρ.isHermitian.eigenvalues i ^ (1 + s) * hσ.isHermitian.eigenvalues j ^ (-s) * P i j
      else 0) (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j) (Finset.mem_univ i₀))
    exact Finset.single_le_sum (fun j _ ↦ hterm_nn i₀ j) (Finset.mem_univ j₀)
  have hpos_term : 0 < hρ.isHermitian.eigenvalues i₀ ^ (1 + s) *
      hσ.isHermitian.eigenvalues j₀ ^ (-s) * P i₀ j₀ :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hi₀ _) (Real.rpow_pos_of_pos hj₀ _)) hP₀
  simp only [hi₀, hj₀, and_self, ↓reduceIte] at hsingle
  exact lt_of_lt_of_le hpos_term hsingle

/-- Derivative of the cumulant generating function `f(s) = log Q_{1 + s}(ρ, σ)` at
`s = 0` equals the quantum relative entropy `D(ρ ‖ σ)` on `ker σ ⊆ ker ρ`. -/
theorem hasDerivAt_log_petzOverlap_one_add {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef)
    (hsupp : ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) :
    HasDerivAt (fun s : ℝ ↦ Real.log (petzOverlap (1 + s) ρ σ))
      (quantumRelativeEntropy ρ σ) 0 := by
  let P : m → m → ℝ := fun i j ↦
    Complex.normSq (((star (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)) *
      (hσ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)) i j)
  let g : ℝ → ℝ := fun s ↦ ∑ i : m, ∑ j : m,
    if 0 < hρ.isHermitian.eigenvalues i ∧ 0 < hσ.isHermitian.eigenvalues j then
      hρ.isHermitian.eigenvalues i ^ (1 + s) *
        hσ.isHermitian.eigenvalues j ^ (-s) * P i j
    else 0
  have hev : (fun s : ℝ ↦ petzOverlap (1 + s) ρ σ) =ᶠ[𝓝 (0 : ℝ)] g := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
    exact petzOverlap_one_add_eq_double_sum hρ hσ hsupp hs
  have hterm : ∀ i j : m,
      HasDerivAt (fun s : ℝ ↦
        if 0 < hρ.isHermitian.eigenvalues i ∧ 0 < hσ.isHermitian.eigenvalues j then
          hρ.isHermitian.eigenvalues i ^ (1 + s) *
            hσ.isHermitian.eigenvalues j ^ (-s) * P i j
        else 0)
        (if 0 < hρ.isHermitian.eigenvalues i ∧ 0 < hσ.isHermitian.eigenvalues j then
          hρ.isHermitian.eigenvalues i *
            (Real.log (hρ.isHermitian.eigenvalues i) -
              Real.log (hσ.isHermitian.eigenvalues j)) * P i j
        else 0) 0 := by
    intro i j
    split_ifs with h
    · rcases h with ⟨hi, hj⟩
      have heq_fn : (fun s : ℝ ↦
          hρ.isHermitian.eigenvalues i ^ (1 + s) *
            hσ.isHermitian.eigenvalues j ^ (-s) * P i j) =
          (fun s : ℝ ↦
            (hρ.isHermitian.eigenvalues i * P i j) *
              (hρ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) ^ s) := by
        ext s
        rw [Real.rpow_add hi, Real.rpow_one, Real.div_rpow hi.le hj.le,
          Real.rpow_neg hj.le, div_eq_mul_inv]
        ring
      rw [heq_fn]
      have hd := ((Real.hasStrictDerivAt_const_rpow (div_pos hi hj) 0).hasDerivAt).const_mul
        (hρ.isHermitian.eigenvalues i * P i j)
      convert hd using 1
      rw [Real.rpow_zero, one_mul, Real.log_div hi.ne' hj.ne']
      ring
    · exact hasDerivAt_const 0 0
  have hdg : HasDerivAt g
      (∑ i : m, ∑ j : m,
        if 0 < hρ.isHermitian.eigenvalues i ∧ 0 < hσ.isHermitian.eigenvalues j then
          hρ.isHermitian.eigenvalues i *
            (Real.log (hρ.isHermitian.eigenvalues i) -
              Real.log (hσ.isHermitian.eigenvalues j)) * P i j
        else 0) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hterm i j
  have hderiv_eq : (∑ i : m, ∑ j : m,
      if 0 < hρ.isHermitian.eigenvalues i ∧ 0 < hσ.isHermitian.eigenvalues j then
        hρ.isHermitian.eigenvalues i *
          (Real.log (hρ.isHermitian.eigenvalues i) -
            Real.log (hσ.isHermitian.eigenvalues j)) * P i j
      else 0) = quantumRelativeEntropy ρ σ := by
    rw [quantumRelativeEntropy_eq_trace_mul_log_sub]
    have h1 : (ρ * CFC.log ρ).trace.re =
        ∑ i : m, ∑ j : m, hρ.isHermitian.eigenvalues i *
          Real.log (hρ.isHermitian.eigenvalues i) * P i j := by
      have hρlog : ρ * CFC.log ρ =
          hρ.isHermitian.cfc (fun x : ℝ ↦ x * Real.log x) *
            hσ.isHermitian.cfc (fun _ ↦ 1) := by
        rw [← hρ.isHermitian.cfc_eq, ← hσ.isHermitian.cfc_eq,
          cfc_const_one ℝ σ, Matrix.mul_one,
          CFC.log, cfc_mul _ _ ρ (ρ.finite_real_spectrum.continuousOn _)
            (ρ.finite_real_spectrum.continuousOn _),
          cfc_id' ℝ ρ (isSelfAdjoint_iff.mpr hρ.isHermitian)]
      rw [hρlog, re_trace_cfc_mul_cfc_eq_double_sum hρ.isHermitian hσ.isHermitian]
      simp [P]
    have h2 : (ρ * CFC.log σ).trace.re =
        ∑ i : m, ∑ j : m, hρ.isHermitian.eigenvalues i *
          Real.log (hσ.isHermitian.eigenvalues j) * P i j := by
      have hρσ : ρ * CFC.log σ =
          hρ.isHermitian.cfc id * hσ.isHermitian.cfc Real.log := by
        rw [← hρ.isHermitian.cfc_eq, ← hσ.isHermitian.cfc_eq,
          cfc_id ℝ ρ (isSelfAdjoint_iff.mpr hρ.isHermitian), CFC.log]
      rw [hρσ, re_trace_cfc_mul_cfc_eq_double_sum hρ.isHermitian hσ.isHermitian]
      rfl
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases (hρ.eigenvalues_nonneg i).eq_or_lt with hi0 | hipos
    · simp [← hi0]
    · rcases (hσ.eigenvalues_nonneg j).eq_or_lt with hj0 | hjpos
      · have hzero :=
          eigenvalues_mul_normSq_eq_zero_of_ker_le hρ hσ.isHermitian hsupp i j hj0.symm
        have hP0 : P i j = 0 := (mul_eq_zero.mp hzero).resolve_left hipos.ne'
        simp [← hj0, hP0]
      · simp only [hipos, hjpos, and_self, ↓reduceIte]; ring
  have hd_ov : HasDerivAt (fun s : ℝ ↦ petzOverlap (1 + s) ρ σ)
      (quantumRelativeEntropy ρ σ) 0 := by
    rw [← hderiv_eq]
    exact hdg.congr_of_eventuallyEq hev
  have hval0 : petzOverlap (1 + (0 : ℝ)) ρ σ = 1 := by
    rw [add_zero, petzOverlap_one hρ hσ, hρ1, Complex.one_re]
  have hd_log := hd_ov.log (by rw [hval0]; exact one_ne_zero)
  rw [hval0, div_one] at hd_log
  exact hd_log

private lemma re_trace_mul_effect_le_posPart {n : Type*} [Fintype n] [DecidableEq n]
    {H P : Matrix n n ℂ} (hH : H.IsHermitian) (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef) :
    (H * P).trace.re ≤ (H⁺).trace.re := by
  have hdecomp := CFC.posPart_sub_negPart H (isSelfAdjoint_iff.mpr hH)
  have hpos : (H⁺).PosSemidef := nonneg_iff_posSemidef.mp (CFC.posPart_nonneg H)
  have hneg : (H⁻).PosSemidef := nonneg_iff_posSemidef.mp (CFC.negPart_nonneg H)
  have h1 : (H⁺ * (1 - P)).trace.re ≥ 0 := hpos.re_trace_mul_nonneg h1P
  have h2 : (H⁻ * P).trace.re ≥ 0 := hneg.re_trace_mul_nonneg hP
  have hdiff : ((H⁺).trace - (H * P).trace).re =
      (H⁺ * (1 - P)).trace.re + (H⁻ * P).trace.re := by
    have hmat : H⁺ - H * P = H⁺ * (1 - P) + H⁻ * P := by
      conv_lhs => arg 2; arg 1; rw [← hdecomp]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one]
      abel
    rw [← trace_sub, hmat, trace_add, Complex.add_re]
  rw [Complex.sub_re] at hdiff
  linarith

/-- **Finite-copy Quantum Stein converse (Wolf Equations (8.51)–(8.53)).**
For density matrices `ρ, σ` with `ker σ ⊆ ker ρ`, `0 ≤ ε`, `s ∈ [0, 1]`,
`lam : ℝ`, and `n : ℕ`,
`exp(-lam * n) * ((1 - ε) - exp(-(lam * s - log Q_{1 + s}(ρ, σ)) * n)) ≤ β_n(ε)`.

Wolf, Equations (8.51)–(8.53), `Notes/WolfNoteTexSource/ch08_distance_measures.tex`,
lines 644–654. -/
theorem quantumSteinError_ge_exp_sub {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (hsupp : ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0)
    {ε : ℝ} (hε : 0 ≤ ε) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ) (n : ℕ) :
    Real.exp (-(lam * (n : ℝ))) *
        ((1 - ε) - Real.exp (-((lam * s - Real.log (petzOverlap (1 + s) ρ σ)) * (n : ℝ)))) ≤
      quantumSteinError n ρ σ ε := by
  have hQpos : 0 < petzOverlap (1 + s) ρ σ :=
    petzOverlap_one_add_pos_of_ker_le hρ hρ1 hσ hsupp (by linarith [hs.1])
  refine le_csInf ⟨1, quantumSteinError_one_mem n ρ hσ1 hε⟩ ?_
  rintro _ ⟨P, hP, h1P, hI, rfl⟩
  let A : Matrix (Fin n → m) (Fin n → m) ℂ := piKronecker fun _ : Fin n ↦ ρ
  let σn : Matrix (Fin n → m) (Fin n → m) ℂ := piKronecker fun _ : Fin n ↦ σ
  let c : ℝ := Real.exp (lam * (n : ℝ))
  let B : Matrix (Fin n → m) (Fin n → m) ℂ := c • σn
  have hc_pos : 0 < c := Real.exp_pos _
  have hA : A.PosSemidef := piKronecker_posSemidef (fun _ : Fin n ↦ ρ) (fun _ ↦ hρ)
  have hσn : σn.PosSemidef := piKronecker_posSemidef (fun _ : Fin n ↦ σ) (fun _ ↦ hσ)
  have hB : B.PosSemidef := hσn.smul hc_pos.le
  have hsupp_AB : ∀ v : (Fin n → m) → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0 := fun v hv ↦ by
    have hσv : σn *ᵥ v = 0 := by
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      have : (c : ℂ) • (σn *ᵥ v) = 0 := by
        simpa [B, Complex.real_smul, smul_mulVec] using hv
      exact (smul_eq_zero.mp this).resolve_left hc0
    exact ker_piKronecker_le hρ hσ hsupp n v hσv
  have h855 := re_trace_posPart_le_rpow_mul_rpow_neg hA hB hsupp_AB hs
  have hle_pos := re_trace_mul_effect_le_posPart (hA.isHermitian.sub hB.isHermitian) hP h1P
  have hlhs : (1 - ε) - c * (σn * P).trace.re ≤ ((A - B) * P).trace.re := by
    have hAtr : A.trace.re = 1 := by simp [A, trace_piKronecker, hρ1]
    have hAP : (A * P).trace.re = 1 - (A * (1 - P)).trace.re := by
      have hsub : A * P = A - A * (1 - P) := by
        rw [Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel]
      rw [hsub, trace_sub, Complex.sub_re, hAtr]
    have hBP : (B * P).trace.re = c * (σn * P).trace.re := by
      simp [B, trace_smul]
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re, hAP, hBP]
    linarith
  have hrhs : (A ^ (1 + s) * B ^ (-s)).trace.re =
      Real.exp (-((lam * s - Real.log (petzOverlap (1 + s) ρ σ)) * (n : ℝ))) := by
    have h1 : (A ^ (1 + s) * B ^ (-s)).trace.re = petzOverlap (1 + s) A B := by
      unfold petzOverlap
      rw [show (1 : ℝ) - (1 + s) = -s by ring]
    rw [h1]
    have hsm : petzOverlap (1 + s) A B =
        c ^ (-s) * petzOverlap (1 + s) A σn := by
      have h := petzOverlap_smul hA hσn zero_le_one hc_pos.le (1 + s)
      simpa [B, show (1 : ℝ) - (1 + s) = -s by ring] using h
    rw [hsm, petzOverlap_piKronecker (fun _ : Fin n ↦ ρ) (fun _ : Fin n ↦ σ)
      (fun _ ↦ hρ) (fun _ ↦ hσ) (1 + s),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hc_pow : c ^ (-s) = Real.exp (-(s * (lam * (n : ℝ)))) := by
      simp only [c, ← Real.exp_mul]
      congr 1; ring
    have hQ_pow : petzOverlap (1 + s) ρ σ ^ n =
        Real.exp ((n : ℝ) * Real.log (petzOverlap (1 + s) ρ σ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hQpos]
      congr 1; ring
    rw [hc_pow, hQ_pow, ← Real.exp_add]
    congr 1; ring
  have hcomb : (1 - ε) - c * (σn * P).trace.re ≤
      Real.exp (-((lam * s - Real.log (petzOverlap (1 + s) ρ σ)) * (n : ℝ))) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left (show (1 - ε) -
      Real.exp (-((lam * s - Real.log (petzOverlap (1 + s) ρ σ)) * (n : ℝ))) ≤
      c * (σn * P).trace.re by linarith) (Real.exp_pos (-(lam * (n : ℝ)))).le
  have hcancel : Real.exp (-(lam * (n : ℝ))) * (c * (σn * P).trace.re) = (σn * P).trace.re := by
    rw [← mul_assoc, ← Real.exp_add]
    simp
  linarith

/-- **Asymptotic Quantum Stein converse:** on `ker σ ⊆ ker ρ`, for any `ε ∈ (0, 1)`
and `δ > 0`, eventually `((1 - ε) / 2) * exp(-n (D(ρ ‖ σ) + δ)) ≤ β_n(ε)`. -/
theorem exists_quantumSteinError_ge_exp {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (hsupp : ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ((1 - ε) / 2) * Real.exp (-((quantumRelativeEntropy ρ σ + δ) * (n : ℝ))) ≤
        quantumSteinError n ρ σ ε := by
  let D : ℝ := quantumRelativeEntropy ρ σ
  let lam : ℝ := D + δ
  let f : ℝ → ℝ := fun s ↦ Real.log (petzOverlap (1 + s) ρ σ)
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [add_zero, petzOverlap_one hρ hσ, hρ1, Complex.one_re, Real.log_one]
  have hderiv : HasDerivAt f D 0 := hasDerivAt_log_petzOverlap_one_add hρ hρ1 hσ hsupp
  have hslope : Tendsto (fun s : ℝ ↦ (f s - f 0) / (s - 0)) (𝓝[>] 0) (𝓝 D) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
      |>.congr' (Eventually.of_forall fun s ↦ by simp [smul_eq_mul, div_eq_inv_mul])
  have hlt_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), (f s - f 0) / (s - 0) < lam :=
    hslope.eventually (gt_mem_nhds (by linarith : D < lam))
  have hIoo_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one))
  obtain ⟨s, hs_lt, hs_Ioo⟩ := (hlt_ev.and hIoo_ev).exists
  have hgap : 0 < lam * s - f s := by
    rw [hf0, sub_zero, sub_zero, div_lt_iff₀ hs_Ioo.1] at hs_lt
    linarith
  have hdec :
      Tendsto (fun n : ℕ ↦ Real.exp (-((lam * s - f s) * (n : ℝ)))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ -((lam * s - f s) * (n : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop hgap tendsto_natCast_atTop_atTop)
    exact Real.tendsto_exp_atBot.comp hmul
  have hhalf_pos : 0 < (1 - ε) / 2 := by linarith [hε.2]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hdec.eventually (gt_mem_nhds hhalf_pos))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have h853 := quantumSteinError_ge_exp_sub hρ hρ1 hσ hσ1 hsupp hε.1.le
    ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩ lam n
  have hsm := hN₀ n hn
  have h1 : (1 - ε) / 2 ≤ (1 - ε) - Real.exp (-((lam * s - f s) * (n : ℝ))) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(lam * (n : ℝ)))).le
  linarith

end Matrix
