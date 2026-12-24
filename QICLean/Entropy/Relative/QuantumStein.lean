/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.QuantumSteinConverse
public import QICLean.Entropy.Relative.RootFidelityRelativeEntropy
import QICLean.Channel.Positive.ClassicalChernoffConverse
import QICLean.Entropy.Relative.HiaiPetz
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Analysis.TraceNorm.JordanSupport
import QICLean.Entropy.Relative.RelativeEntropyUnitaryInvariance
import QICLean.Entropy.Relative.TensorAdditivity

/-!
# Quantum Stein lemma

This module completes the formalization of Wolf, *Quantum Channels & Operations*,
Section 8.5, Theorem "Quantum Stein Lemma", Equation (8.50),
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 632–658.

## Proof structure

1. **Achievability (`exists_quantumSteinError_le_exp`):** By `tendsto_hiai_petz`
   (Wolf Equation (8.49)), a fixed block size `block ≥ 1` makes the pinched
   relative entropy `D(T_{block}(ρ^{⊗block}) ‖ σ^{⊗block}) / block` arbitrarily
   close to `D(ρ ‖ σ)`. Simultaneously diagonalizing the commuting pair
   `(T_{block}(ρ^{⊗block}), σ^{⊗block})` yields classical distributions `(p, q)`
   with `D(p ‖ q) = D(T_{block}(ρ^{⊗block}) ‖ σ^{⊗block})`, and the Chebyshev
   lower-tail bound (`QuantumInfo.ClassicalChernoff.chebyshev_tail_le`) produces
   `k`-block diagonal projections lifting to `n = k * block + r` copies with
   type-I error `≤ ε` and type-II error `≤ exp(-n (D(ρ ‖ σ) - δ))`.
2. **Finite limit (`tendsto_neg_inv_mul_log_quantumSteinError`):** Combining
   `exists_quantumSteinError_ge_exp` and `exists_quantumSteinError_le_exp` gives
   `-(1 / n) log β_n(ε) → D(ρ ‖ σ)` on `ker σ ⊆ ker ρ`.
3. **Unconditional `EReal` theorem (`tendsto_quantumSteinErrorRate`):** When
   `ker σ ⊄ ker ρ`, a rank-one projection `P₁` in `ker σ` with `tr[ρ P₁] > 0`
   yields `P_n = 1 - (1 - P₁)^{⊗n}` with zero type-II error and exponentially
   vanishing type-I error (`exists_quantumSteinError_eq_zero_of_not_ker_le`),
   so the extended-real rate converges to `⊤ = extendedRelativeEntropy ρ σ`.

## Scope and support conventions

**Scope restriction (finite support domain):** The real-valued achievability
and convergence theorems in this module
(`Matrix.exists_quantumSteinError_le_exp` and
`Matrix.tendsto_neg_inv_mul_log_quantumSteinError`) restrict to `ker σ ⊆ ker ρ`,
the exact domain where the Umegaki relative entropy is finite and agrees with
the totalized functional calculus `quantumRelativeEntropy`. The remaining
declarations (`Matrix.quantumSteinErrorRate`,
`Matrix.exists_quantumSteinError_eq_zero_of_not_ker_le`, and the full
extended-real Quantum Stein Lemma `Matrix.tendsto_quantumSteinErrorRate`) are
unconditional for arbitrary density matrices. See
`docs/paper-gaps/wolf_ch8_petz_reverse_and_stein_domain.tex`.

## Main definitions

* `Matrix.quantumSteinErrorRate` — extended-real per-copy error exponent in `EReal`.

## Main results

* `Matrix.exists_quantumSteinError_le_exp` — asymptotic Stein achievability.
* `Matrix.tendsto_neg_inv_mul_log_quantumSteinError` — Quantum Stein Lemma on `ker σ ⊆ ker ρ`.
* `Matrix.exists_quantumSteinError_eq_zero_of_not_ker_le` — exact vanishing outside
  `ker σ ⊆ ker ρ`.
* `Matrix.tendsto_quantumSteinErrorRate` — unconditional Quantum Stein Lemma in `EReal`
  (Wolf Eq. 8.50).
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder BigOperators Topology Kronecker Matrix.Norms.L2Operator
open Filter

noncomputable section

namespace Matrix

variable {m : Type} [Fintype m] [DecidableEq m]

/-! ### Achievability: Hiai–Petz pinching and Chebyshev block coding -/

omit [Fintype m] [DecidableEq m] in
private lemma piKronecker_split_equiv (k block r : ℕ) (A : Matrix m m ℂ) :
    let n : ℕ := k * block + r
    let e : Fin n ≃ (Fin k × Fin block) ⊕ Fin r :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))
    let φ : (Fin n → m) ≃ ((Fin k → Fin block → m) × (Fin r → m)) :=
      (Equiv.arrowCongr e (Equiv.refl m)).trans
        ((Equiv.sumArrowEquivProdArrow _ _ m).trans
          (Equiv.prodCongr (Equiv.curry _ _ m) (Equiv.refl _)))
    (piKronecker fun _ : Fin n ↦ A).submatrix φ.symm φ.symm =
      (piKronecker fun _ : Fin k ↦ piKronecker fun _ : Fin block ↦ A) ⊗ₖ
        (piKronecker fun _ : Fin r ↦ A) := by
  intro n e φ
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [submatrix_apply, piKronecker_apply, kroneckerMap_apply]
  rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun t _ ↦ Finset.prod_congr rfl fun s _ ↦ ?_
    simp [φ, e]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [φ, e]

/-- Achievability in the classical Stein lemma. If `p` is a distribution, `q ≥ 0` vanishes only
where `p` does, and `r < D(p ‖ q)`, then for all large `k` some set of sequences of length `k` has
`p`-probability at least `1 - ε` and `q`-weight at most `e^{-kr}`: the sequences `ω` with
`p(ωₜ) > 0` for all `t` and `∑ₜ log (p(ωₜ) / q(ωₜ)) ≥ k r`. -/
private lemma exists_classical_steinTest {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 ≤ q x) (hpq : ∀ x, q x = 0 → p x = 0)
    {r : ℝ} (hr : r < ∑ x, p x * (Real.log (p x) - Real.log (q x))) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∃ S : Finset (Fin k → α),
      1 - ∑ ω ∈ S, ∏ t, p (ω t) ≤ ε ∧ ∑ ω ∈ S, ∏ t, q (ω t) ≤ Real.exp (-((k : ℝ) * r)) := by
  classical
  let f : α → ℝ := fun x ↦ Real.log (p x) - Real.log (q x)
  let μ : ℝ := ∑ x, p x * f x
  let V : ℝ := ∑ x, p x * (f x - μ) ^ 2
  have hγ : 0 < μ - r := sub_pos.mpr hr
  refine ⟨max 1 (Nat.ceil (V / (ε * (μ - r) ^ 2))), fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := (le_max_left 1 _).trans hk
  let S : Finset (Fin k → α) := Finset.univ.filter fun ω ↦
    (∀ t, 0 < p (ω t)) ∧ (k : ℝ) * r ≤ ∑ t, f (ω t)
  have hprod : ∀ ω : Fin k → α, 0 ≤ ∏ t, p (ω t) := fun ω ↦
    Finset.prod_nonneg fun t _ ↦ hp (ω t)
  have htot := QuantumInfo.ClassicalChernoff.sum_prod_eq_one hp1 k
  refine ⟨S, ?_, ?_⟩
  · let bad : Finset (Fin k → α) :=
      Finset.univ.filter fun ω ↦ ∑ t, f (ω t) < (k : ℝ) * (μ - (μ - r))
    have hsub : ∑ ω ∈ Sᶜ, ∏ t, p (ω t) ≤ ∑ ω ∈ bad, ∏ t, p (ω t) := by
      rw [← Finset.sum_filter_ne_zero]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω hω ↦ ?_) fun ω _ _ ↦ hprod ω
      obtain ⟨hωS, hω0⟩ := Finset.mem_filter.mp hω
      have hpos : ∀ t, 0 < p (ω t) := fun t ↦
        (hp (ω t)).lt_of_ne' (Finset.prod_ne_zero_iff.mp hω0 t (Finset.mem_univ t))
      simp only [S, bad, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        sub_sub_cancel] at hωS ⊢
      exact not_le.mp fun hge ↦ hωS ⟨hpos, hge⟩
    have hcheb := QuantumInfo.ClassicalChernoff.chebyshev_tail_le hp hp1 f le_rfl hγ hk_pos
    have hV : V / ((k : ℝ) * (μ - r) ^ 2) ≤ ε := by
      have hk_ge : V / (ε * (μ - r) ^ 2) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hk)
      rw [div_le_iff₀ (mul_pos hε (sq_pos_of_pos hγ))] at hk_ge
      rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hk_pos) (sq_pos_of_pos hγ))]
      linarith
    have hadd := Finset.sum_add_sum_compl S (fun ω : Fin k → α ↦ ∏ t, p (ω t))
    linarith [hsub.trans (hcheb.trans hV)]
  · have hpoint : ∀ ω ∈ S, ∏ t, q (ω t) ≤ (∏ t, p (ω t)) * Real.exp (-((k : ℝ) * r)) := by
      intro ω hω
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      have hprod_eq : ∏ t, q (ω t) = (∏ t, p (ω t)) * Real.exp (-(∑ t, f (ω t))) := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        have hpt : 0 < p (ω t) := hω.1 t
        have hqt : 0 < q (ω t) := (hq (ω t)).lt_of_ne' fun hq0 ↦ hpt.ne' (hpq (ω t) hq0)
        simp only [f, neg_sub]
        rw [Real.exp_sub, Real.exp_log hqt, Real.exp_log hpt, mul_div_cancel₀ _ hpt.ne']
      rw [hprod_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hω.2)) (hprod ω)
    calc ∑ ω ∈ S, ∏ t, q (ω t)
        ≤ (∑ ω ∈ S, ∏ t, p (ω t)) * Real.exp (-((k : ℝ) * r)) :=
          (Finset.sum_le_sum hpoint).trans_eq (Finset.sum_mul ..).symm
      _ ≤ 1 * Real.exp (-((k : ℝ) * r)) :=
          mul_le_mul_of_nonneg_right
            (htot ▸ Finset.sum_le_univ_sum_of_nonneg hprod) (Real.exp_pos _).le
      _ = Real.exp (-((k : ℝ) * r)) := one_mul _

/-- If `ker σ ⊆ ker ρ`, then an outcome of the measurement in the columns of `U` which has
probability zero in `σ` has probability zero in `ρ`. -/
private lemma conj_apply_eq_zero_of_ker_le {α : Type*} [Fintype α] {ρ σ : Matrix α α ℂ}
    (hσ : σ.PosSemidef) (hker : ∀ v : α → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) (U : Matrix α α ℂ) {x : α}
    (hx : (Uᴴ * σ * U) x x = 0) : (Uᴴ * ρ * U) x x = 0 := by
  have hentry : ∀ A : Matrix α α ℂ, (Uᴴ * A * U) x x = star (U.col x) ⬝ᵥ A *ᵥ U.col x := fun A ↦ by
    rw [Matrix.mul_assoc]; rfl
  rw [hentry] at hx ⊢
  rw [hker _ (hσ.dotProduct_mulVec_zero_iff.mp hx), dotProduct_zero]

/-- The pinching `T(ρ)` of `ρ` by the spectral projections of `σ` commutes with `σ`. In a common
orthonormal eigenbasis `U` of the two, `ρ` and `σ` have outcome distributions `p` and `q` with
`D(T(ρ) ‖ σ) = D(p ‖ q)`. -/
private lemma exists_unitary_diag_spectralPinch {α : Type} [Fintype α] [DecidableEq α]
    {ρ σ : Matrix α α ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ∃ (U : unitaryGroup α ℂ) (p q : α → ℝ),
      (∀ x, ((U : Matrix α α ℂ)ᴴ * ρ * (U : Matrix α α ℂ)) x x = p x) ∧
      (∀ x, ((U : Matrix α α ℂ)ᴴ * σ * (U : Matrix α α ℂ)) x x = q x) ∧
      quantumRelativeEntropy (spectralPinch hσ.isHermitian ρ) σ =
        ∑ x, p x * (Real.log (p x) - Real.log (q x)) := by
  have hρT : (spectralPinch hσ.isHermitian ρ).PosSemidef :=
    (spectralPinch_isChannel hσ.isHermitian).map_posSemidef hρ
  obtain ⟨U, p, q, hUl, -, hρT_eq, hσ_eq⟩ := exists_unitary_diagonal_of_commute
    hρT.isHermitian hσ.isHermitian (spectralPinch_commute_self hσ.isHermitian ρ).eq
  have hdiag : ∀ d : α → ℂ, Uᴴ * (U * diagonal d * Uᴴ) * U = diagonal d := fun d ↦ by
    calc Uᴴ * (U * diagonal d * Uᴴ) * U = (Uᴴ * U) * diagonal d * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal d := by rw [hUl, Matrix.one_mul, Matrix.mul_one]
  refine ⟨⟨U, mem_unitaryGroup_iff'.mpr hUl⟩, p, q, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · let E : Matrix α α ℂ := U * diagonal (Pi.single x 1) * Uᴴ
    have hE_trace : ∀ A : Matrix α α ℂ, (A * E).trace = (Uᴴ * A * U) x x := fun A ↦ by
      calc (A * E).trace = (Uᴴ * A * U * diagonal (Pi.single x 1)).trace := by
            simp only [E, ← Matrix.mul_assoc]
            rw [trace_mul_comm]
            simp only [Matrix.mul_assoc]
        _ = (Uᴴ * A * U) x x := by simp [diagonal_single, trace_mul_single]
    have hE_comm : Commute E σ := by
      have hmul : ∀ d d' : α → ℂ, (U * diagonal d * Uᴴ) * (U * diagonal d' * Uᴴ) =
          U * (diagonal d * diagonal d') * Uᴴ := fun d d' ↦ by
        calc _ = U * diagonal d * (Uᴴ * U) * diagonal d' * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUl, Matrix.mul_one, Matrix.mul_assoc U]
      rw [hσ_eq]
      exact (hmul _ _).trans ((congrArg (U * · * Uᴴ) (commute_diagonal _ _).eq).trans
        (hmul _ _).symm)
    have hE_pinch : spectralPinch hσ.isHermitian E = E :=
      spectralPinch_fixed_of_commute hσ.isHermitian E fun μ _ ↦
        (hσ.isHermitian.commute_spectralProj hE_comm.symm μ).symm
    change (Uᴴ * ρ * U) x x = p x
    rw [← hE_trace ρ, spectralPinch_trace_fixed hσ.isHermitian ρ E hE_pinch, hE_trace, hρT_eq,
      hdiag, diagonal_apply_eq]
  · change (Uᴴ * σ * U) x x = q x
    rw [hσ_eq, hdiag, diagonal_apply_eq]
  · have hherm : ∀ d : α → ℝ, (diagonal (fun y ↦ (d y : ℂ))).IsHermitian := fun d ↦
      isHermitian_diagonal_iff.mpr fun y ↦ Complex.conj_ofReal _
    refine (congrArg₂ quantumRelativeEntropy hρT_eq hσ_eq).trans
      ((quantumRelativeEntropy_conj_unitary (hherm p) (hherm q)
        ⟨U, mem_unitaryGroup_iff'.mpr hUl⟩).trans ?_)
    rw [quantumRelativeEntropy, CFC.log, CFC.log,
      cfc_diagonal p Real.log ((Set.finite_range p).continuousOn _),
      cfc_diagonal q Real.log ((Set.finite_range q).continuousOn _),
      diagonal_sub, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- For a unitary `U` with columns `u_x` and a set `S` of outcome sequences, the projection `Q` onto
the span of the vectors `u_{ω₁} ⊗ ⋯ ⊗ u_{ω_k}` with `ω ∈ S` satisfies `0 ≤ Q ≤ 1` and
`tr[A^{⊗k} Q] = ∑_{ω ∈ S} ∏ₜ ⟨u_{ωₜ}|A|u_{ωₜ}⟩`. -/
private lemma exists_effect_trace_piKronecker_mul_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    (U : unitaryGroup α ℂ) {k : ℕ} (S : Finset (Fin k → α)) :
    ∃ Q : Matrix (Fin k → α) (Fin k → α) ℂ, Q.PosSemidef ∧ (1 - Q).PosSemidef ∧
      ∀ A : Matrix α α ℂ, ((piKronecker fun _ : Fin k ↦ A) * Q).trace =
        ∑ ω ∈ S, ∏ t, ((U : Matrix α α ℂ)ᴴ * A * (U : Matrix α α ℂ)) (ω t) (ω t) := by
  let V : Matrix (Fin k → α) (Fin k → α) ℂ := piKronecker fun _ : Fin k ↦ (U : Matrix α α ℂ)
  have hV : V * Vᴴ = 1 :=
    mem_unitaryGroup_iff.mp (piKronecker_mem_unitaryGroup fun _ : Fin k ↦ U.property)
  let χ : (Fin k → α) → ℂ := fun ω ↦ if ω ∈ S then 1 else 0
  have hχ : ∀ d : (Fin k → α) → ℂ, 0 ≤ d → (V * diagonal d * Vᴴ).PosSemidef := fun d hd ↦
    (posSemidef_diagonal_iff.mpr hd).mul_mul_conjTranspose_same V
  refine ⟨V * diagonal χ * Vᴴ, hχ χ fun ω ↦ ?_, ?_, fun A ↦ ?_⟩
  · simp only [χ, Pi.zero_apply]; split_ifs <;> simp
  · have h : 1 - V * diagonal χ * Vᴴ = V * diagonal (1 - χ) * Vᴴ := by
      have h1χ : diagonal (1 - χ) = 1 - diagonal χ := by rw [← diagonal_one, diagonal_sub]; rfl
      rw [h1χ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV]
    rw [h]
    refine hχ _ fun ω ↦ ?_
    simp only [χ, Pi.zero_apply, Pi.sub_apply, Pi.one_apply]; split_ifs <;> simp
  · calc ((piKronecker fun _ : Fin k ↦ A) * (V * diagonal χ * Vᴴ)).trace
        = (Vᴴ * (piKronecker fun _ : Fin k ↦ A) * V * diagonal χ).trace := by
          rw [← Matrix.mul_assoc, trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = ((piKronecker fun _ : Fin k ↦ (U : Matrix α α ℂ)ᴴ * A * (U : Matrix α α ℂ)) *
            diagonal χ).trace := by
          simp only [V, conjTranspose_piKronecker, piKronecker_mul]
      _ = _ := by simp [Matrix.trace, χ, piKronecker_apply]

/-- Stein achievability for the pinched pair: if `r < D(T(ρ) ‖ σ)`, with `T` the pinching by the
spectral projections of `σ`, then for all large `k` there is a test `0 ≤ Q ≤ 1` on `k` copies with
`1 - tr[ρ^{⊗k} Q] ≤ ε` and `tr[σ^{⊗k} Q] ≤ e^{-kr}`. -/
private lemma exists_effect_of_lt_quantumRelativeEntropy_spectralPinch
    {α : Type} [Fintype α] [DecidableEq α] {ρ σ : Matrix α α ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef)
    (hker : ∀ v : α → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) {r : ℝ}
    (hr : r < quantumRelativeEntropy (spectralPinch hσ.isHermitian ρ) σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∃ Q : Matrix (Fin k → α) (Fin k → α) ℂ,
      Q.PosSemidef ∧ (1 - Q).PosSemidef ∧
      1 - ((piKronecker fun _ : Fin k ↦ ρ) * Q).trace.re ≤ ε ∧
      ((piKronecker fun _ : Fin k ↦ σ) * Q).trace.re ≤ Real.exp (-((k : ℝ) * r)) := by
  obtain ⟨U, p, q, hp, hq, hD⟩ := exists_unitary_diag_spectralPinch hρ hσ
  have hnn : ∀ {A : Matrix α α ℂ} {d : α → ℝ}, A.PosSemidef →
      (∀ x, ((U : Matrix α α ℂ)ᴴ * A * (U : Matrix α α ℂ)) x x = d x) → ∀ x, 0 ≤ d x :=
    fun hA hd x ↦ Complex.zero_le_real.mp
      (hd x ▸ (hA.conjTranspose_mul_mul_same (U : Matrix α α ℂ)).diag_nonneg)
  have hp1 : ∑ x, p x = 1 := by
    have htr : ((U : Matrix α α ℂ)ᴴ * ρ * (U : Matrix α α ℂ)).trace = 1 := by
      rw [trace_mul_cycle, ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp U.property,
        Matrix.one_mul, hρ1]
    simp only [Matrix.trace, Matrix.diag, hp] at htr
    exact_mod_cast htr
  have hpq : ∀ x, q x = 0 → p x = 0 := fun x hx ↦ by
    have h := conj_apply_eq_zero_of_ker_le hσ hker (U : Matrix α α ℂ) (x := x) (by simp [hq, hx])
    simpa [hp] using h
  obtain ⟨K₀, hK₀⟩ := exists_classical_steinTest (hnn hρ hp) hp1 (hnn hσ hq) hpq (hD ▸ hr) hε
  refine ⟨K₀, fun k hk ↦ ?_⟩
  obtain ⟨S, hSp, hSq⟩ := hK₀ k hk
  obtain ⟨Q, hQ, h1Q, htr⟩ := exists_effect_trace_piKronecker_mul_eq_sum U S
  refine ⟨Q, hQ, h1Q, ?_, ?_⟩
  · rw [htr]; simp_rw [hp]; exact_mod_cast hSp
  · rw [htr]; simp_rw [hq]; exact_mod_cast hSq

/-- A test `Q` on `k` blocks of `block` copies extends by the identity on `r` further copies to a
test `P` on `n = k * block + r` copies, with `tr[A^{⊗n} P] = tr[(A^{⊗block})^{⊗k} Q] (tr A)^r`. -/
private lemma exists_effect_extend_blocks {k block r n : ℕ} (hn : k * block + r = n)
    {Q : Matrix (Fin k → Fin block → m) (Fin k → Fin block → m) ℂ}
    (hQ : Q.PosSemidef) (h1Q : (1 - Q).PosSemidef) :
    ∃ P : Matrix (Fin n → m) (Fin n → m) ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      ∀ A : Matrix m m ℂ, ((piKronecker fun _ : Fin n ↦ A) * P).trace =
        ((piKronecker fun _ : Fin k ↦ piKronecker fun _ : Fin block ↦ A) * Q).trace *
          A.trace ^ r := by
  subst hn
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin (k * block + r) → m) ≃ ((Fin k → Fin block → m) × (Fin r → m)),
      ∀ A : Matrix m m ℂ, (piKronecker fun _ : Fin (k * block + r) ↦ A).submatrix φ.symm φ.symm =
        (piKronecker fun _ : Fin k ↦ piKronecker fun _ : Fin block ↦ A) ⊗ₖ
          (piKronecker fun _ : Fin r ↦ A) :=
    ⟨_, fun A ↦ piKronecker_split_equiv k block r A⟩
  refine ⟨(Q ⊗ₖ (1 : Matrix (Fin r → m) (Fin r → m) ℂ)).submatrix φ φ,
    (hQ.kronecker PosSemidef.one).submatrix φ, ?_, fun A ↦ ?_⟩
  · have h : 1 - (Q ⊗ₖ (1 : Matrix (Fin r → m) (Fin r → m) ℂ)).submatrix φ φ =
        ((1 - Q) ⊗ₖ (1 : Matrix (Fin r → m) (Fin r → m) ℂ)).submatrix φ φ := by
      have hsub : (1 - Q) ⊗ₖ (1 : Matrix (Fin r → m) (Fin r → m) ℂ) = 1 - Q ⊗ₖ 1 := by
        rw [← one_kronecker_one]
        exact Matrix.ext fun x y ↦ sub_mul _ _ _
      rw [hsub]
      nth_rw 1 [← submatrix_one_equiv φ]
      rfl
    rw [h]
    exact (h1Q.kronecker PosSemidef.one).submatrix φ
  · rw [← trace_submatrix_equiv φ.symm, ← submatrix_mul_equiv _ _ _ φ.symm, hφ A,
      submatrix_submatrix]
    simp only [Equiv.self_comp_symm, submatrix_id_id]
    rw [← mul_kronecker_mul, Matrix.mul_one, trace_kronecker, trace_piKronecker (ν := Fin r),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Asymptotic Quantum Stein achievability:** on `ker σ ⊆ ker ρ`, for any
`ε ∈ (0, 1)` and `δ > 0`, eventually `β_n(ε) ≤ exp(-n (D(ρ ‖ σ) - δ))`. -/
theorem exists_quantumSteinError_le_exp {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (hsupp : ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      quantumSteinError n ρ σ ε ≤
        Real.exp (-((n : ℝ) * (quantumRelativeEntropy ρ σ - δ))) := by
  let D : ℝ := quantumRelativeEntropy ρ σ
  by_cases hDδ : D - δ ≤ 0
  · refine ⟨0, fun n _ ↦ ?_⟩
    have h1 : quantumSteinError n ρ σ ε ≤ 1 := quantumSteinError_le_one n ρ hσ hσ1 hε.1.le
    have h2 : (1 : ℝ) ≤ Real.exp (-((n : ℝ) * (D - δ))) := by
      rw [Real.one_le_exp_iff]
      nlinarith only [hDδ]
    exact h1.trans h2
  push Not at hDδ
  let η : ℝ := δ / 2
  have hη : 0 < η := half_pos hδ
  obtain ⟨block, hb_pos, hb_lt⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_hiai_petz hρ hρ1 hσ hsupp).eventually
      (lt_mem_nhds (by linarith : D - η < D)))).exists
  have hb_rpos : (0 : ℝ) < (block : ℝ) := Nat.cast_pos.mpr hb_pos
  rw [lt_inv_mul_iff₀ hb_rpos] at hb_lt
  have hρm := piKronecker_posSemidef (fun _ : Fin block ↦ ρ) (fun _ ↦ hρ)
  have hσm := piKronecker_posSemidef (fun _ : Fin block ↦ σ) (fun _ ↦ hσ)
  have hρm1 : (piKronecker fun _ : Fin block ↦ ρ).trace = 1 := by simp [trace_piKronecker, hρ1]
  obtain ⟨K₀, hK₀⟩ := exists_effect_of_lt_quantumRelativeEntropy_spectralPinch hρm hρm1 hσm
    (ker_piKronecker_le hρ hσ hsupp block) hb_lt hε.1
  refine ⟨max (K₀ * block) (Nat.ceil ((block : ℝ) * (D - η) / η)), fun n hn ↦ ?_⟩
  have hn_eq : n / block * block + n % block = n := Nat.div_add_mod' n block
  obtain ⟨Q, hQ, h1Q, hI, hII⟩ := hK₀ (n / block)
    ((Nat.le_div_iff_mul_le hb_pos).mpr ((le_max_left _ _).trans hn))
  obtain ⟨P, hP, h1P, htr⟩ := exists_effect_extend_blocks hn_eq hQ h1Q
  refine (quantumSteinError_le_of_effect hσ hP h1P ?_).trans ?_
  · rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, htr ρ, hρ1, one_pow, mul_one]
    simpa [trace_piKronecker, hρ1] using hI
  · rw [htr σ, hσ1, one_pow, mul_one]
    refine hII.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hn_cast : ((n / block : ℕ) : ℝ) * (block : ℝ) + ((n % block : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast hn_eq
    have hr_le : ((n % block : ℕ) : ℝ) ≤ (block : ℝ) := by
      exact_mod_cast (Nat.mod_lt n hb_pos).le
    have hn_big : (block : ℝ) * (D - η) / η ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    rw [div_le_iff₀ hη] at hn_big
    have hηδ : η + η = δ := add_halves δ
    have hD2 : 0 ≤ D - η := by linarith
    have hrD2 := mul_le_mul_of_nonneg_right hr_le hD2
    change (n : ℝ) * (D - δ) ≤ _
    rw [← hηδ]
    nlinarith

/-! ### Quantum Stein Lemma on `ker σ ⊆ ker ρ` and unconditional `EReal` form -/

/-- **Quantum Stein Lemma on `ker σ ⊆ ker ρ` (Wolf Equation (8.50), finite case).**
For density matrices `ρ, σ` with `ker σ ⊆ ker ρ` and any `ε ∈ (0, 1)`,
`-(1 / n) log β_n(ε) → D(ρ ‖ σ)` as `n → ∞`.

Wolf, Theorem "Quantum Stein Lemma", Equation (8.50),
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 632–639. -/
theorem tendsto_neg_inv_mul_log_quantumSteinError {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (hsupp : ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (quantumSteinError n ρ σ ε))
      atTop (𝓝 (quantumRelativeEntropy ρ σ)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  obtain ⟨N₁, hN₁⟩ := exists_quantumSteinError_ge_exp hρ hρ1 hσ hσ1 hsupp hε hδ2
  obtain ⟨N₂, hN₂⟩ := exists_quantumSteinError_le_exp hρ hρ1 hσ hσ1 hsupp hε hδ2
  let c : ℝ := (1 - ε) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith [hε.2]
  let N₃ : ℕ := Nat.ceil (2 * |Real.log c| / δ) + 1
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hN1_le : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hN2_le : N₂ ≤ n := (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hn
  have hN3_le : N₃ ≤ n := (((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hn
  have hge := hN₁ n hN1_le
  have hle := hN₂ n hN2_le
  have hβ_pos : 0 < quantumSteinError n ρ σ ε :=
    (mul_pos hc_pos (Real.exp_pos _)).trans_le hge
  have hlog_ge : Real.log c - (quantumRelativeEntropy ρ σ + δ / 2) * (n : ℝ) ≤
      Real.log (quantumSteinError n ρ σ ε) := by
    calc Real.log c - (quantumRelativeEntropy ρ σ + δ / 2) * (n : ℝ)
        = Real.log (c * Real.exp (-((quantumRelativeEntropy ρ σ + δ / 2) * (n : ℝ)))) := by
          rw [Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      _ ≤ Real.log (quantumSteinError n ρ σ ε) :=
          Real.log_le_log (mul_pos hc_pos (Real.exp_pos _)) hge
  have hlog_le : Real.log (quantumSteinError n ρ σ ε) ≤
      -((n : ℝ) * (quantumRelativeEntropy ρ σ - δ / 2)) := by
    calc Real.log (quantumSteinError n ρ σ ε)
        ≤ Real.log (Real.exp (-((n : ℝ) * (quantumRelativeEntropy ρ σ - δ / 2)))) :=
          Real.log_le_log hβ_pos hle
      _ = -((n : ℝ) * (quantumRelativeEntropy ρ σ - δ / 2)) := Real.log_exp _
  have hrem : |Real.log c| / (n : ℝ) < δ / 2 := by
    have hgt : 2 * |Real.log c| / δ < (n : ℝ) := by
      have hceil : 2 * |Real.log c| / δ ≤ (Nat.ceil (2 * |Real.log c| / δ) : ℝ) :=
        Nat.le_ceil _
      have hcast : (Nat.ceil (2 * |Real.log c| / δ) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast hN3_le
      linarith
    rw [div_lt_iff₀ hn_pos]
    rw [div_lt_iff₀ hδ] at hgt
    linarith
  have hinv_nn : 0 ≤ 1 / (n : ℝ) := by positivity
  have hup : -(1 / (n : ℝ)) * Real.log (quantumSteinError n ρ σ ε) <
      quantumRelativeEntropy ρ σ + δ := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hinv_nn
    have hcancel : (1 / (n : ℝ)) * (Real.log c -
        (quantumRelativeEntropy ρ σ + δ / 2) * (n : ℝ)) =
        Real.log c / (n : ℝ) - (quantumRelativeEntropy ρ σ + δ / 2) := by
      field_simp [hn_pos.ne']
    rw [hcancel] at hmul
    have habs : -(Real.log c / (n : ℝ)) ≤ |Real.log c| / (n : ℝ) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (neg_le_abs _) hn_pos.le
    linarith
  have hlow : quantumRelativeEntropy ρ σ - δ <
      -(1 / (n : ℝ)) * Real.log (quantumSteinError n ρ σ ε) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le hinv_nn
    have hcancel : (1 / (n : ℝ)) * (-((n : ℝ) * (quantumRelativeEntropy ρ σ - δ / 2))) =
        -(quantumRelativeEntropy ρ σ - δ / 2) := by
      field_simp [hn_pos.ne']
    rw [hcancel] at hmul
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- When `ker σ ⊄ ker ρ`, the minimum type-II error vanishes identically for all
sufficiently large `n`. -/
theorem exists_quantumSteinError_eq_zero_of_not_ker_le {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef)
    (hnot : ¬ ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, quantumSteinError n ρ σ ε = 0 := by
  push Not at hnot
  obtain ⟨v, hσv, hρv⟩ := hnot
  have hv_ne : v ≠ 0 := fun h0 ↦ hρv (by simp [h0])
  have hv_norm_pos : 0 < (star v ⬝ᵥ v).re := by
    have hre : (star v ⬝ᵥ v).re = ∑ i : m, Complex.normSq (v i) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    rw [hre]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi₀)
      (Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg (v i)) (Finset.mem_univ i₀))
  let c : ℝ := (Real.sqrt (star v ⬝ᵥ v).re)⁻¹
  let u : m → ℂ := (c : ℂ) • v
  have hu_unit : star u ⬝ᵥ u = 1 := by
    have him : (star v ⬝ᵥ v).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im]
    have hcoe : ((star v ⬝ᵥ v).re : ℂ) = star v ⬝ᵥ v := Complex.ext rfl him.symm
    have hc_sq : c * c * (star v ⬝ᵥ v).re = 1 := by
      have hsq := Real.sq_sqrt hv_norm_pos.le
      have hne := (Real.sqrt_pos.mpr hv_norm_pos).ne'
      simp only [c]; field_simp [hne]; linarith
    have hdot_u : star u ⬝ᵥ u = (c : ℂ) * (c : ℂ) * (star v ⬝ᵥ v) := by
      simp only [u, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
        Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    calc star u ⬝ᵥ u = (c : ℂ) * (c : ℂ) * (star v ⬝ᵥ v) := hdot_u
      _ = ((c * c * (star v ⬝ᵥ v).re : ℝ) : ℂ) := by rw [← hcoe]; push_cast; rfl
      _ = 1 := by rw [hc_sq, Complex.ofReal_one]
  have hσu : σ *ᵥ u = 0 := by simp [u, mulVec_smul, hσv]
  have hρu : ρ *ᵥ u ≠ 0 := by
    have hc_ne : (c : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hv_norm_pos).ne')
    intro h0
    apply hρv
    have h1 : (c : ℂ) • (ρ *ᵥ v) = 0 := by simpa [u, mulVec_smul] using h0
    exact (smul_eq_zero.mp h1).resolve_left hc_ne
  let P₁ : Matrix m m ℂ := Matrix.vecMulVec u (star u)
  have hP₁_herm : P₁ᴴ = P₁ := by
    ext i j
    simp [P₁, vecMulVec_apply, conjTranspose_apply, mul_comm]
  have hP₁_idem : P₁ * P₁ = P₁ := by
    ext i j
    simp only [P₁, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
    have h1 : ∑ k : m, u i * star (u k) * (u k * star (u j)) =
        u i * (star u ⬝ᵥ u) * star (u j) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, hu_unit, mul_one]
  let Q₁ : Matrix m m ℂ := 1 - P₁
  have hQ₁_herm : Q₁ᴴ = Q₁ := by simp [Q₁, hP₁_herm]
  have hQ₁_idem : Q₁ * Q₁ = Q₁ := by
    simp only [Q₁, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP₁_idem]
    abel
  have hQ₁_psd : Q₁.PosSemidef := by
    have h : Q₁ = Q₁ᴴ * Q₁ := by rw [hQ₁_herm, hQ₁_idem]
    rw [h]
    exact posSemidef_conjTranspose_mul_self Q₁
  have hσP₁ : σ * P₁ = 0 := by
    ext i j
    have h1 : (σ * P₁) i j = (σ *ᵥ u) i * star (u j) := by
      simp only [P₁, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, mulVec, dotProduct,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, hσu, Pi.zero_apply, zero_mul, Matrix.zero_apply]
  have hα_pos : 0 < (ρ * P₁).trace.re := by
    have htr : (ρ * P₁).trace = star u ⬝ᵥ (ρ *ᵥ u) := by
      simp only [P₁, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply,
        dotProduct, Pi.star_apply, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [htr]
    have hquad_nn : 0 ≤ star u ⬝ᵥ (ρ *ᵥ u) := hρ.dotProduct_mulVec_nonneg u
    have hnn : 0 ≤ (star u ⬝ᵥ (ρ *ᵥ u)).re := (Complex.nonneg_iff.mp hquad_nn).1
    refine lt_of_le_of_ne hnn fun h0 ↦ hρu ?_
    have him : (star u ⬝ᵥ (ρ *ᵥ u)).im = 0 := (Complex.nonneg_iff.mp hquad_nn).2.symm
    have hquad0 : star u ⬝ᵥ (ρ *ᵥ u) = 0 := Complex.ext h0.symm him
    have hR := hρ.cfc_sqrt_mul_self
    have hRh := hρ.cfc_sqrt_isHermitian
    let R : Matrix m m ℂ := hρ.isHermitian.cfc Real.sqrt
    have hRu_zero : R *ᵥ u = 0 := by
      have hdot : star (R *ᵥ u) ⬝ᵥ (R *ᵥ u) = 0 := by
        calc star (R *ᵥ u) ⬝ᵥ (R *ᵥ u)
            = (star u ᵥ* Rᴴ) ⬝ᵥ (R *ᵥ u) := by rw [star_mulVec]
          _ = star u ⬝ᵥ (Rᴴ *ᵥ (R *ᵥ u)) := (dotProduct_mulVec _ _ _).symm
          _ = star u ⬝ᵥ ((R * R) *ᵥ u) := by rw [hRh.eq, mulVec_mulVec]
          _ = star u ⬝ᵥ (ρ *ᵥ u) := by rw [hR]
          _ = 0 := hquad0
      ext i
      have hsum : ∑ j : m, Complex.normSq ((R *ᵥ u) j) = 0 := by
        have hre := congrArg Complex.re hdot
        rw [Complex.zero_re] at hre
        have hlhs :
            (star (R *ᵥ u) ⬝ᵥ (R *ᵥ u)).re = ∑ j : m, Complex.normSq ((R *ᵥ u) j) := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
        linarith
      have hle : Complex.normSq ((R *ᵥ u) i) ≤ 0 := by
        rw [← hsum]
        exact Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
    calc ρ *ᵥ u = (R * R) *ᵥ u := by rw [hR]
      _ = R *ᵥ (R *ᵥ u) := by rw [← mulVec_mulVec]
      _ = 0 := by rw [hRu_zero, mulVec_zero]
  let q : ℝ := (ρ * Q₁).trace.re
  have hq_nn : 0 ≤ q := hρ.re_trace_mul_nonneg hQ₁_psd
  have hq_lt1 : q < 1 := by
    have h1 : q = 1 - (ρ * P₁).trace.re := by
      simp only [q, Q₁, Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, hρ1,
        Complex.one_re]
    linarith
  have hpow : Tendsto (fun n : ℕ ↦ q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hpow.eventually (gt_mem_nhds hε))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  let Qn : Matrix (Fin n → m) (Fin n → m) ℂ := piKronecker fun _ : Fin n ↦ Q₁
  let Pn : Matrix (Fin n → m) (Fin n → m) ℂ := 1 - Qn
  have hQn_psd : Qn.PosSemidef :=
    piKronecker_posSemidef (fun _ : Fin n ↦ Q₁) (fun _ ↦ hQ₁_psd)
  have h1Pn_psd : (1 - Pn).PosSemidef := by simpa [Pn] using hQn_psd
  have hPn_psd : Pn.PosSemidef := by
    have hQn_h : Qnᴴ = Qn := by
      simp only [Qn, conjTranspose_piKronecker, hQ₁_herm]
    have hQn_id : Qn * Qn = Qn := by
      simp only [Qn, piKronecker_mul, hQ₁_idem]
    have hPn_eq : Pn = Pnᴴ * Pn := by
      simp only [Pn, conjTranspose_sub, conjTranspose_one, hQn_h,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hQn_id]
      abel
    rw [hPn_eq]
    exact posSemidef_conjTranspose_mul_self Pn
  have htypeI : ((piKronecker fun _ : Fin n ↦ ρ) * (1 - Pn)).trace.re ≤ ε := by
    have h1 : ((piKronecker fun _ : Fin n ↦ ρ) * (1 - Pn)).trace =
        ((ρ * Q₁).trace) ^ n := by
      simp only [Pn, sub_sub_cancel, Qn, piKronecker_mul, trace_piKronecker,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have him : (ρ * Q₁).trace.im = 0 :=
      (Complex.nonneg_iff.mp (hρ.trace_mul_nonneg hQ₁_psd)).2.symm
    have hcoe : (q : ℂ) = (ρ * Q₁).trace := Complex.ext rfl him.symm
    rw [h1, ← hcoe, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact (hN₀ n hn).le
  have htypeII : ((piKronecker fun _ : Fin n ↦ σ) * Pn).trace.re = 0 := by
    have hσQ₁ : σ * Q₁ = σ := by simp [Q₁, Matrix.mul_sub, hσP₁]
    have hmul : (piKronecker fun _ : Fin n ↦ σ) * Pn = 0 := by
      simp only [Pn, Matrix.mul_sub, Matrix.mul_one, Qn, piKronecker_mul, hσQ₁, sub_self]
    simp [hmul]
  have hle0 : quantumSteinError n ρ σ ε ≤ 0 := by
    rw [← htypeII]
    exact quantumSteinError_le_of_effect hσ hPn_psd h1Pn_psd htypeI
  exact le_antisymm hle0 (quantumSteinError_nonneg n ρ hσ ε)

/-- Per-copy Quantum Stein error exponent in `EReal`: `⊤` when `β_n(ε) ≤ 0` and
`-(1 / n) log β_n(ε)` when `β_n(ε) > 0`. -/
def quantumSteinErrorRate (n : ℕ) (ρ σ : Matrix m m ℂ) (ε : ℝ) : EReal :=
  if quantumSteinError n ρ σ ε ≤ 0 then ⊤
  else ((-(1 / (n : ℝ)) * Real.log (quantumSteinError n ρ σ ε) : ℝ) : EReal)

/-- **Full Quantum Stein Lemma (Wolf Equation (8.50), unconditional `EReal` form).**
For arbitrary density matrices `ρ, σ` (including singular states with `ker σ ⊄ ker ρ`)
and any `ε ∈ (0, 1)`, the per-copy type-II error exponent converges in `EReal` to
`extendedRelativeEntropy ρ σ`.

Wolf, Theorem "Quantum Stein Lemma", Equation (8.50),
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 632–639. -/
theorem tendsto_quantumSteinErrorRate {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ quantumSteinErrorRate n ρ σ ε)
      atTop (𝓝 (extendedRelativeEntropy ρ σ)) := by
  classical
  by_cases hsupp : ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0
  · have hlim : extendedRelativeEntropy ρ σ = (quantumRelativeEntropy ρ σ : EReal) := by
      unfold extendedRelativeEntropy
      exact ite_eq_left_iff.mpr fun h ↦ absurd hsupp h
    rw [hlim]
    have hreal := tendsto_neg_inv_mul_log_quantumSteinError hρ hρ1 hσ hσ1 hsupp hε
    have hcoe : Tendsto
        (fun n : ℕ ↦
          ((-(1 / (n : ℝ)) * Real.log (quantumSteinError n ρ σ ε) : ℝ) : EReal))
        atTop (𝓝 (quantumRelativeEntropy ρ σ : EReal)) :=
      ((EReal.continuous_coe_iff.mpr continuous_id).tendsto _).comp hreal
    obtain ⟨N₀, hN₀⟩ :=
      exists_quantumSteinError_ge_exp hρ hρ1 hσ hσ1 hsupp hε zero_lt_one
    refine hcoe.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hpos : 0 < quantumSteinError n ρ σ ε :=
      (mul_pos (by linarith [hε.2]) (Real.exp_pos _)).trans_le (hN₀ n hn)
    simp [quantumSteinErrorRate, not_le.mpr hpos]
  · have hlim : extendedRelativeEntropy ρ σ = ⊤ := by
      unfold extendedRelativeEntropy
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hsupp
    rw [hlim]
    obtain ⟨N₀, hN₀⟩ :=
      exists_quantumSteinError_eq_zero_of_not_ker_le hρ hρ1 hσ hsupp hε.1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    simp [quantumSteinErrorRate, hN₀ n hn]

end Matrix
