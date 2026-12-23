/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Positive.ClassicalChernoffConverse
public import QICLean.Entropy.Relative.HiaiPetz
public import QICLean.Entropy.Relative.QuantumSteinConverse
public import QICLean.Entropy.Relative.RootFidelityRelativeEntropy
public import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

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

private lemma diagonal_single_commute {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℂ) (x : α) :
    Commute (single x x (1 : ℂ)) (diagonal d) := by
  unfold Commute SemiconjBy
  ext i j
  simp only [Matrix.mul_apply, single_apply, diagonal_apply]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single x]
  · by_cases hix : x = i
    · subst hix
      by_cases hjx : x = j
      · subst hjx; simp
      · simp [hjx]
    · by_cases hjx : x = j
      · subst hjx; simp [hix, Ne.symm hix]
      · simp [hix, hjx]
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ x) h
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma trace_diagonal_mul_single {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℂ) (x : α) :
    (diagonal d * single x x 1).trace = d x := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, diagonal_apply, single_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ x) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ x) h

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

set_option linter.longDeclaration false in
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
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact h1.trans h2
  push Not at hDδ
  let η : ℝ := δ / 3
  have hη : 0 < η := by positivity
  have hhp := tendsto_hiai_petz hρ hρ1 hσ hσ1 hsupp
  have hhp_ev : ∀ᶠ b : ℕ in atTop,
      D - η < (b : ℝ)⁻¹ * quantumRelativeEntropy
        (spectralPinch (piKronecker_posSemidef (fun _ : Fin b ↦ σ) (fun _ ↦ hσ)).isHermitian
          (piKronecker (fun _ : Fin b ↦ ρ)))
        (piKronecker (fun _ : Fin b ↦ σ)) :=
    hhp.eventually (lt_mem_nhds (by linarith : D - η < D))
  obtain ⟨block, hb_ge, hb_lt⟩ := ((eventually_ge_atTop 1).and hhp_ev).exists
  have hb_pos : 0 < block := hb_ge
  have hb_rpos : (0 : ℝ) < (block : ℝ) := Nat.cast_pos.mpr hb_pos
  let α := Fin block → m
  let ρm : Matrix α α ℂ := piKronecker fun _ : Fin block ↦ ρ
  let σm : Matrix α α ℂ := piKronecker fun _ : Fin block ↦ σ
  have hρm : ρm.PosSemidef := piKronecker_posSemidef (fun _ : Fin block ↦ ρ) (fun _ ↦ hρ)
  have hσm : σm.PosSemidef := piKronecker_posSemidef (fun _ : Fin block ↦ σ) (fun _ ↦ hσ)
  let ρT : Matrix α α ℂ := spectralPinch hσm.isHermitian ρm
  have hρT_psd : ρT.PosSemidef := (spectralPinch_isChannel hσm.isHermitian).map_posSemidef hρm
  have hρT_tr : ρT.trace = 1 := by
    rw [(spectralPinch_isChannel hσm.isHermitian).tp]
    dsimp only [ρm]
    rw [trace_piKronecker]
    simp [hρ1]
  have hcomm : ρT * σm = σm * ρT := (spectralPinch_commute_self hσm.isHermitian ρm).eq
  obtain ⟨U, p, q, hUl, hUr, hρT_eq, hσm_eq⟩ :=
    exists_unitary_diagonal_of_commute hρT_psd.isHermitian hσm.isHermitian hcomm
  let Uu : Matrix.unitaryGroup α ℂ := ⟨U, by
    rw [Matrix.mem_unitaryGroup_iff']
    exact hUl⟩
  have hp_nn : ∀ x : α, 0 ≤ p x := fun x ↦ by
    have hdiag : (diagonal (fun y : α ↦ (p y : ℂ))).PosSemidef := by
      have h : diagonal (fun y : α ↦ (p y : ℂ)) = Uᴴ * ρT * U := by
        rw [hρT_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUl, Matrix.one_mul,
          Matrix.mul_assoc, hUl, Matrix.mul_one]
      rw [h]
      exact hρT_psd.conjTranspose_mul_mul_same U
    exact (Complex.nonneg_iff.mp ((posSemidef_diagonal_iff.mp hdiag) x)).1
  have hq_nn : ∀ x : α, 0 ≤ q x := fun x ↦ by
    have hdiag : (diagonal (fun y : α ↦ (q y : ℂ))).PosSemidef := by
      have h : diagonal (fun y : α ↦ (q y : ℂ)) = Uᴴ * σm * U := by
        rw [hσm_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUl, Matrix.one_mul,
          Matrix.mul_assoc, hUl, Matrix.mul_one]
      rw [h]
      exact hσm.conjTranspose_mul_mul_same U
    exact (Complex.nonneg_iff.mp ((posSemidef_diagonal_iff.mp hdiag) x)).1
  have hp_sum : ∑ x : α, p x = 1 := by
    have htr : ρT.trace = ∑ x : α, (p x : ℂ) := by
      rw [hρT_eq, trace_mul_cycle, hUl, Matrix.one_mul, trace_diagonal]
    have hre := congrArg Complex.re (hρT_tr.symm.trans htr)
    simpa [Complex.re_sum] using hre.symm
  let E : α → Matrix α α ℂ := fun x ↦ U * single x x 1 * Uᴴ
  have hE_comm_σm : ∀ x : α, Commute (E x) σm := fun x ↦ by
    unfold Commute SemiconjBy
    simp only [E, hσm_eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUl, Matrix.one_mul,
      ← Matrix.mul_assoc (single x x 1), (diagonal_single_commute _ x).eq,
      Matrix.mul_assoc (diagonal _), ← Matrix.mul_assoc Uᴴ U, hUl, Matrix.one_mul]
  have hE_pinch : ∀ x : α, spectralPinch hσm.isHermitian (E x) = E x := fun x ↦
    spectralPinch_fixed_of_commute hσm.isHermitian (E x) fun μ _ ↦
      (hσm.isHermitian.commute_spectralProj (hE_comm_σm x).symm μ).symm
  have htr_ρm_E : ∀ x : α, (ρm * E x).trace = (p x : ℂ) := fun x ↦ by
    rw [spectralPinch_trace_fixed hσm.isHermitian ρm (E x) (hE_pinch x)]
    change (ρT * E x).trace = (p x : ℂ)
    simp only [hρT_eq, E]
    calc (U * diagonal (fun y ↦ (p y : ℂ)) * Uᴴ * (U * single x x 1 * Uᴴ)).trace
        = (U * (diagonal (fun y ↦ (p y : ℂ)) * (Uᴴ * U) * single x x 1) * Uᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (diagonal (fun y ↦ (p y : ℂ)) * single x x 1).trace := by
          rw [trace_mul_cycle, hUl, Matrix.one_mul, Matrix.mul_one]
      _ = (p x : ℂ) := trace_diagonal_mul_single _ x
  have htr_σm_E : ∀ x : α, (σm * E x).trace = (q x : ℂ) := fun x ↦ by
    simp only [hσm_eq, E]
    calc (U * diagonal (fun y ↦ (q y : ℂ)) * Uᴴ * (U * single x x 1 * Uᴴ)).trace
        = (U * (diagonal (fun y ↦ (q y : ℂ)) * (Uᴴ * U) * single x x 1) * Uᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (diagonal (fun y ↦ (q y : ℂ)) * single x x 1).trace := by
          rw [trace_mul_cycle, hUl, Matrix.one_mul, Matrix.mul_one]
      _ = (q x : ℂ) := trace_diagonal_mul_single _ x
  have hpq_supp : ∀ x : α, q x = 0 → p x = 0 := fun x hqx ↦ by
    let ux : α → ℂ := fun i ↦ U i x
    have hσux : σm *ᵥ ux = 0 := by
      have h1 : σm * U = U * diagonal (fun y ↦ (q y : ℂ)) := by
        rw [hσm_eq, Matrix.mul_assoc, hUl, Matrix.mul_one]
      ext i
      have hi := congrFun (congrFun h1 i) x
      simpa [ux, mulVec, dotProduct, Matrix.mul_apply, diagonal_apply, hqx] using hi
    have hρux : ρm *ᵥ ux = 0 := ker_piKronecker_le hρ hσ hsupp block ux hσux
    have hE_ij : ∀ a b : α, E x a b = U a x * star (U b x) := fun a b ↦ by
      simp only [E, Matrix.mul_apply, single_apply, conjTranspose_apply]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ x) h
      · intro k _ hk
        refine mul_eq_zero_of_left (Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hk]) _
      · intro h; exact absurd (Finset.mem_univ x) h
    have hρmE : ρm * E x = 0 := by
      ext i j
      have h1 : (ρm * E x) i j = (ρm *ᵥ ux) i * star (U j x) := by
        simp only [Matrix.mul_apply, hE_ij, mulVec, dotProduct, ux, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1, hρux, Pi.zero_apply, zero_mul, Matrix.zero_apply]
    have hp0 := htr_ρm_E x
    rw [hρmE, trace_zero] at hp0
    exact Complex.ofReal_eq_zero.mp hp0.symm
  let f : α → ℝ := fun x ↦ Real.log (p x) - Real.log (q x)
  have hD_eq : quantumRelativeEntropy ρT σm = ∑ x : α, p x * f x := by
    rw [quantumRelativeEntropy_eq_trace_mul_log_sub]
    have hdiag_h : ∀ d : α → ℝ,
        (diagonal (fun y : α ↦ (d y : ℂ))).IsHermitian := fun d ↦
      isHermitian_diagonal_iff.mpr fun y ↦ Complex.conj_ofReal _
    have hlogρ : CFC.log ρT = U * diagonal (fun y ↦ (Real.log (p y) : ℂ)) * Uᴴ := by
      rw [hρT_eq, CFC.log, ← star_eq_conjTranspose, cfc_conj_unitary (hdiag_h p) Real.log Uu,
        star_eq_conjTranspose, cfc_diagonal p Real.log ((Set.finite_range _).continuousOn _)]
    have hlogσ : CFC.log σm = U * diagonal (fun y ↦ (Real.log (q y) : ℂ)) * Uᴴ := by
      rw [hσm_eq, CFC.log, ← star_eq_conjTranspose, cfc_conj_unitary (hdiag_h q) Real.log Uu,
        star_eq_conjTranspose, cfc_diagonal q Real.log ((Set.finite_range _).continuousOn _)]
    have htr_diag : ∀ g : α → ℝ,
        (ρT * (U * diagonal (fun y ↦ (g y : ℂ)) * Uᴴ)).trace.re = ∑ x : α, p x * g x := by
      intro g
      rw [hρT_eq]
      have hcyc : (U * diagonal (fun y ↦ (p y : ℂ)) * Uᴴ *
          (U * diagonal (fun y ↦ (g y : ℂ)) * Uᴴ)).trace =
          (diagonal (fun y ↦ ((p y * g y : ℝ) : ℂ))).trace := by
        calc _ = (U * (diagonal (fun y ↦ (p y : ℂ)) * (Uᴴ * U) *
                diagonal (fun y ↦ (g y : ℂ))) * Uᴴ).trace := by
              simp only [Matrix.mul_assoc]
          _ = (diagonal (fun y ↦ (p y : ℂ)) * diagonal (fun y ↦ (g y : ℂ))).trace := by
              rw [trace_mul_cycle, hUl, Matrix.one_mul, Matrix.mul_one]
          _ = _ := by rw [diagonal_mul_diagonal]; congr 1; ext i j; simp [diagonal_apply]
      rw [hcyc, trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Complex.ofReal_re _
    rw [hlogρ, hlogσ, htr_diag, htr_diag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by simp only [f]; ring
  have hmean_ge : (block : ℝ) * (D - η) ≤ ∑ x : α, p x * f x := by
    rw [← hD_eq]
    have hmul := mul_le_mul_of_nonneg_left hb_lt.le hb_rpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hb_rpos.ne', one_mul] at hmul
  let V : ℝ := ∑ x : α, p x * (f x - ∑ y : α, p y * f y) ^ 2
  let K₀ : ℕ := max 1 (Nat.ceil (V / (ε * ((block : ℝ) * η) ^ 2)))
  let N₀ : ℕ := max (K₀ * block) (Nat.ceil ((block : ℝ) * (D - 2 * η) / η))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  let k : ℕ := n / block
  let r : ℕ := n % block
  have hn_eq : k * block + r = n := by
    have h := Nat.div_add_mod' n block
    simpa [k, r] using h
  have hk_ge : K₀ ≤ k := (Nat.le_div_iff_mul_le hb_pos).mpr ((le_max_left _ _).trans hn)
  have hk_pos : 0 < k := lt_of_lt_of_le (le_max_left 1 _) hk_ge
  let r₀ : ℝ := (block : ℝ) * (D - 2 * η)
  let Ak : Finset (Fin k → α) := Finset.univ.filter fun ω : Fin k → α ↦
    (∀ t : Fin k, 0 < p (ω t)) ∧ (k : ℝ) * r₀ ≤ ∑ t : Fin k, f (ω t)
  let Uk : Matrix (Fin k → α) (Fin k → α) ℂ := piKronecker fun _ : Fin k ↦ U
  have hUk_r : Uk * Ukᴴ = 1 := by
    simp only [Uk, conjTranspose_piKronecker, piKronecker_mul, hUr, piKronecker_one]
  let Qk : Matrix (Fin k → α) (Fin k → α) ℂ :=
    Uk * diagonal (fun ω : Fin k → α ↦ if ω ∈ Ak then (1 : ℂ) else 0) * Ukᴴ
  have hQk_psd : Qk.PosSemidef := by
    have hd :
        (diagonal (fun ω : Fin k → α ↦ if ω ∈ Ak then (1 : ℂ) else 0)).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun ω ↦ by split_ifs <;> simp
    simpa [Qk, Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same Uk
  have h1Qk_psd : (1 - Qk).PosSemidef := by
    have h1 : 1 - Qk =
        Uk * diagonal (fun ω : Fin k → α ↦ if ω ∈ Ak then (0 : ℂ) else 1) * Ukᴴ := by
      have hdiag : (1 : Matrix (Fin k → α) (Fin k → α) ℂ) -
          diagonal (fun ω : Fin k → α ↦ if ω ∈ Ak then (1 : ℂ) else 0) =
          diagonal (fun ω : Fin k → α ↦ if ω ∈ Ak then (0 : ℂ) else 1) := by
        ext ω ω'
        by_cases h : ω = ω'
        · subst h; by_cases hA : ω ∈ Ak <;> simp [hA]
        · simp [h]
      calc 1 - Qk = Uk * 1 * Ukᴴ - Uk * diagonal _ * Ukᴴ := by rw [Matrix.mul_one, hUk_r]
        _ = Uk * (1 - diagonal _) * Ukᴴ := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = _ := by rw [hdiag]
    rw [h1]
    have hd :
        (diagonal (fun ω : Fin k → α ↦ if ω ∈ Ak then (0 : ℂ) else 1)).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun ω ↦ by split_ifs <;> simp
    simpa [Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same Uk
  have hQk_sum : Qk = ∑ ω ∈ Ak, piKronecker fun t : Fin k ↦ E (ω t) := by
    have hterm : ∀ ω : Fin k → α,
        piKronecker (fun t : Fin k ↦ E (ω t)) = Uk * single ω ω 1 * Ukᴴ := fun ω ↦ by
      have hsingle : piKronecker (fun t : Fin k ↦ single (ω t) (ω t) (1 : ℂ)) =
          single ω ω (1 : ℂ) := by
        ext x y
        simp only [piKronecker_apply, single_apply]
        by_cases hxy : ω = x ∧ ω = y
        · rcases hxy with ⟨rfl, rfl⟩; simp
        · simp only [hxy, ↓reduceIte]
          have hex : ∃ t : Fin k, ¬ (ω t = x t ∧ ω t = y t) := by
            by_contra hall; push Not at hall
            exact hxy ⟨funext fun t ↦ (hall t).1, funext fun t ↦ (hall t).2⟩
          obtain ⟨t, ht⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
      calc piKronecker (fun t : Fin k ↦ E (ω t))
          = (piKronecker fun _ : Fin k ↦ U) *
              (piKronecker fun t : Fin k ↦ single (ω t) (ω t) (1 : ℂ)) *
              (piKronecker fun _ : Fin k ↦ Uᴴ) := by
            simp only [E, piKronecker_mul]
        _ = Uk * single ω ω 1 * Ukᴴ := by
            rw [hsingle]
            simp only [Uk, conjTranspose_piKronecker]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
    dsimp only [Qk]
    congr 2
    ext x y
    simp only [Matrix.sum_apply, diagonal_apply, single_apply]
    by_cases hxy : x = y
    · subst hxy
      by_cases hx : x ∈ Ak
      · rw [Finset.sum_eq_single x]
        · simp [hx]
        · intro ω _ hωx; simp [hωx]
        · intro h; exact absurd hx h
      · simp only [hx, ↓reduceIte]
        exact (Finset.sum_eq_zero fun ω hω ↦ by
          have : ω ≠ x := fun h ↦ hx (h ▸ hω)
          simp [this]).symm
    · simp only [hxy, ↓reduceIte]
      exact (Finset.sum_eq_zero fun ω _ ↦ by
        have : ¬ (ω = x ∧ ω = y) := fun ⟨h1, h2⟩ ↦ hxy (h1.symm.trans h2)
        simp [this]).symm
  have htr_ρk : ((piKronecker fun _ : Fin k ↦ ρm) * Qk).trace =
      ∑ ω ∈ Ak, ((∏ t : Fin k, p (ω t) : ℝ) : ℂ) := by
    rw [hQk_sum, Finset.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [piKronecker_mul, trace_piKronecker]
    simp_rw [htr_ρm_E, Complex.ofReal_prod]
  have htr_σk : ((piKronecker fun _ : Fin k ↦ σm) * Qk).trace =
      ∑ ω ∈ Ak, ((∏ t : Fin k, q (ω t) : ℝ) : ℂ) := by
    rw [hQk_sum, Finset.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [piKronecker_mul, trace_piKronecker]
    simp_rw [htr_σm_E, Complex.ofReal_prod]
  let e_fin : Fin (k * block + r) ≃ Fin n := finCongr hn_eq
  let e : Fin (k * block + r) ≃ (Fin k × Fin block) ⊕ Fin r :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))
  let φ0 : (Fin (k * block + r) → m) ≃ ((Fin k → Fin block → m) × (Fin r → m)) :=
    (Equiv.arrowCongr e (Equiv.refl m)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ m).trans
        (Equiv.prodCongr (Equiv.curry _ _ m) (Equiv.refl _)))
  let φ : (Fin n → m) ≃ ((Fin k → Fin block → m) × (Fin r → m)) :=
    (Equiv.arrowCongr e_fin.symm (Equiv.refl m)).trans φ0
  let Pn : Matrix (Fin n → m) (Fin n → m) ℂ :=
    (Qk ⊗ₖ (1 : Matrix (Fin r → m) (Fin r → m) ℂ)).submatrix φ φ
  have hPn_psd : Pn.PosSemidef := (hQk_psd.kronecker PosSemidef.one).submatrix φ
  have h1Pn_eq : 1 - Pn =
      ((1 - Qk) ⊗ₖ (1 : Matrix (Fin r → m) (Fin r → m) ℂ)).submatrix φ φ := by
    ext x y
    simp only [Pn, Matrix.sub_apply, submatrix_apply, Matrix.one_apply, kroneckerMap_apply,
      sub_mul]
    by_cases h : x = y
    · subst h; simp
    · have hφ : φ x ≠ φ y := fun hEq ↦ h (φ.injective hEq)
      have hne : ¬ ((φ x).1 = (φ y).1 ∧ (φ x).2 = (φ y).2) := fun ⟨h1, h2⟩ ↦
        hφ (Prod.ext h1 h2)
      by_cases h1 : (φ x).1 = (φ y).1
      · have h2 : (φ x).2 ≠ (φ y).2 := fun h2 ↦ hne ⟨h1, h2⟩
        simp [h, h1, h2]
      · simp [h, h1]
  have h1Pn_psd : (1 - Pn).PosSemidef := by
    rw [h1Pn_eq]
    exact (h1Qk_psd.kronecker PosSemidef.one).submatrix φ
  have hsplit : ∀ A : Matrix m m ℂ,
      (piKronecker fun _ : Fin n ↦ A).submatrix φ.symm φ.symm =
        (piKronecker fun _ : Fin k ↦ piKronecker fun _ : Fin block ↦ A) ⊗ₖ
          (piKronecker fun _ : Fin r ↦ A) := fun A ↦ by
    have hbase := piKronecker_split_equiv k block r A
    have hcongr : (piKronecker fun _ : Fin n ↦ A).submatrix φ.symm φ.symm =
        (piKronecker fun _ : Fin (k * block + r) ↦ A).submatrix φ0.symm φ0.symm := by
      ext x y
      simp only [submatrix_apply, piKronecker_apply, φ]
      rw [← Equiv.prod_comp e_fin]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [e_fin]
    exact hcongr.trans hbase
  have htr_lift : ∀ (A : Matrix m m ℂ) (M : Matrix (Fin k → α) (Fin k → α) ℂ),
      ((piKronecker fun _ : Fin n ↦ A) *
        (M ⊗ₖ (1 : Matrix (Fin r → m) (Fin r → m) ℂ)).submatrix φ φ).trace =
        ((piKronecker fun _ : Fin k ↦ piKronecker fun _ : Fin block ↦ A) * M).trace *
          (A.trace ^ r) := fun A M ↦ by
    have hmul : ((piKronecker fun _ : Fin n ↦ A) *
        (M ⊗ₖ (1 : Matrix (Fin r → m) (Fin r → m) ℂ)).submatrix φ φ).submatrix
          φ.symm φ.symm =
        ((piKronecker fun _ : Fin n ↦ A).submatrix φ.symm φ.symm) *
          (M ⊗ₖ (1 : Matrix (Fin r → m) (Fin r → m) ℂ)) := by
      ext x y
      simp only [submatrix_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp φ.symm]
      simp
    rw [← trace_submatrix_equiv φ.symm, hmul, hsplit A, ← mul_kronecker_mul, Matrix.mul_one,
      trace_kronecker, trace_piKronecker, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htypeI : ((piKronecker fun _ : Fin n ↦ ρ) * (1 - Pn)).trace.re ≤ ε := by
    rw [h1Pn_eq, htr_lift ρ (1 - Qk), hρ1, one_pow, mul_one, Matrix.mul_sub, Matrix.mul_one,
      trace_sub, trace_piKronecker]
    have htr1 : (∏ _i : Fin k, ρm.trace) = 1 := by
      dsimp only [ρm]
      rw [trace_piKronecker]
      simp [hρ1]
    rw [htr1, htr_ρk, Complex.sub_re, Complex.one_re, Complex.re_sum]
    simp_rw [Complex.ofReal_re]
    have htot := QuantumInfo.ClassicalChernoff.sum_prod_eq_one hp_sum k
    have hcompl : 1 - ∑ ω ∈ Ak, ∏ t : Fin k, p (ω t) =
        ∑ ω ∈ Akᶜ, ∏ t : Fin k, p (ω t) := by
      have hadd := Finset.sum_add_sum_compl Ak (fun ω : Fin k → α ↦ ∏ t : Fin k, p (ω t))
      linarith
    rw [hcompl]
    let bad : Finset (Fin k → α) :=
      Finset.univ.filter fun ω : Fin k → α ↦
        ∑ t : Fin k, f (ω t) < (k : ℝ) * ((block : ℝ) * (D - η) - (block : ℝ) * η)
    have hsub_sum :
        ∑ ω ∈ Akᶜ, ∏ t : Fin k, p (ω t) ≤ ∑ ω ∈ bad, ∏ t : Fin k, p (ω t) := by
      have hsplit_c : ∑ ω ∈ Akᶜ, ∏ t : Fin k, p (ω t) =
          ∑ ω ∈ Akᶜ.filter (fun ω ↦ ∀ t : Fin k, 0 < p (ω t)),
            ∏ t : Fin k, p (ω t) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        split_ifs with hpos
        · rfl
        · push Not at hpos
          obtain ⟨t, ht⟩ := hpos
          exact Finset.prod_eq_zero (Finset.mem_univ t) (le_antisymm ht (hp_nn (ω t)))
      rw [hsplit_c]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ ↦
        Finset.prod_nonneg fun t _ ↦ hp_nn (ω t))
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and, Ak, bad] at hω ⊢
      have hlt : ∑ t : Fin k, f (ω t) < (k : ℝ) * r₀ :=
        not_le.mp fun hge ↦ hω.1 ⟨hω.2, hge⟩
      have hr0_eq : r₀ = (block : ℝ) * (D - η) - (block : ℝ) * η := by ring
      rwa [← hr0_eq]
    have hcheb := QuantumInfo.ClassicalChernoff.chebyshev_tail_le hp_nn hp_sum f hmean_ge
      (mul_pos hb_rpos hη) hk_pos
    have hcheb_le : V / ((k : ℝ) * ((block : ℝ) * η) ^ 2) ≤ ε := by
      have hk_r : V / (ε * ((block : ℝ) * η) ^ 2) ≤ (k : ℝ) := by
        have h1 : (Nat.ceil (V / (ε * ((block : ℝ) * η) ^ 2)) : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (le_max_right _ _).trans hk_ge
        exact (Nat.le_ceil _).trans h1
      have hden_pos : 0 < (k : ℝ) * ((block : ℝ) * η) ^ 2 :=
        mul_pos (Nat.cast_pos.mpr hk_pos) (sq_pos_of_pos (mul_pos hb_rpos hη))
      rw [div_le_iff₀ hden_pos]
      have h1 := (div_le_iff₀ (mul_pos hε.1 (sq_pos_of_pos (mul_pos hb_rpos hη)))).mp hk_r
      linarith
    exact hsub_sum.trans (hcheb.trans hcheb_le)
  have htypeII : ((piKronecker fun _ : Fin n ↦ σ) * Pn).trace.re ≤
      Real.exp (-((n : ℝ) * (D - δ))) := by
    rw [htr_lift σ Qk, hσ1, one_pow, mul_one, htr_σk, Complex.re_sum]
    simp_rw [Complex.ofReal_re]
    have hpoint : ∀ ω ∈ Ak,
        ∏ t : Fin k, q (ω t) ≤ (∏ t : Fin k, p (ω t)) * Real.exp (-((k : ℝ) * r₀)) := by
      intro ω hω
      simp only [Ak, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      have hprod_eq : ∏ t : Fin k, q (ω t) =
          (∏ t : Fin k, p (ω t)) * Real.exp (-(∑ t : Fin k, f (ω t))) := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        have hpt : 0 < p (ω t) := hω.1 t
        have hqt : 0 < q (ω t) := lt_of_le_of_ne (hq_nn (ω t)) fun hq0 ↦
          hpt.ne' (hpq_supp (ω t) hq0.symm)
        simp only [f, neg_sub]
        rw [Real.exp_sub, Real.exp_log hqt, Real.exp_log hpt, mul_div_cancel₀ _ hpt.ne']
      rw [hprod_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hω.2))
        (Finset.prod_nonneg fun t _ ↦ hp_nn (ω t))
    have hsum_q : ∑ ω ∈ Ak, ∏ t : Fin k, q (ω t) ≤ Real.exp (-((k : ℝ) * r₀)) := by
      calc ∑ ω ∈ Ak, ∏ t : Fin k, q (ω t)
          ≤ ∑ ω ∈ Ak, (∏ t : Fin k, p (ω t)) * Real.exp (-((k : ℝ) * r₀)) :=
            Finset.sum_le_sum hpoint
        _ = (∑ ω ∈ Ak, ∏ t : Fin k, p (ω t)) * Real.exp (-((k : ℝ) * r₀)) :=
            (Finset.sum_mul ..).symm
        _ ≤ 1 * Real.exp (-((k : ℝ) * r₀)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            rw [← QuantumInfo.ClassicalChernoff.sum_prod_eq_one hp_sum k]
            exact Finset.sum_le_univ_sum_of_nonneg fun ω ↦
              Finset.prod_nonneg fun t _ ↦ hp_nn (ω t)
        _ = Real.exp (-((k : ℝ) * r₀)) := one_mul _
    have hexp_le : Real.exp (-((k : ℝ) * r₀)) ≤ Real.exp (-((n : ℝ) * (D - δ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hn_cast : (k : ℝ) * (block : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
      have hr_le : (r : ℝ) ≤ (block : ℝ) := by exact_mod_cast (Nat.mod_lt n hb_pos).le
      have hn_big : (block : ℝ) * (D - 2 * η) / η ≤ (n : ℝ) := by
        have h1 : (Nat.ceil ((block : ℝ) * (D - 2 * η) / η) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (le_max_right _ _).trans hn
        exact (Nat.le_ceil _).trans h1
      have hηn : (block : ℝ) * (D - 2 * η) ≤ (n : ℝ) * η := (div_le_iff₀ hη).mp hn_big
      have hD2 : 0 ≤ D - 2 * η := by dsimp only [η]; linarith
      have hrD2 : (r : ℝ) * (D - 2 * η) ≤ (block : ℝ) * (D - 2 * η) :=
        mul_le_mul_of_nonneg_right hr_le hD2
      have h3η : D - δ = D - 3 * η := by simp only [η]; ring
      rw [h3η]
      simp only [r₀]
      nlinarith
    exact hsum_q.trans hexp_le
  exact (quantumSteinError_le_of_effect hσ hPn_psd h1Pn_psd htypeI).trans htypeII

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
