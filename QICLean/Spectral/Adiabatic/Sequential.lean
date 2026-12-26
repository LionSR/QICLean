/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.LinearEvolution
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Errors of a sequence of adiabatic evolutions

A state is evolved with `N` Hamiltonian paths one after the other. If each path carries the
vector `Φₙ` to `Φₙ₊₁` up to a phase and an error `η`, then the whole sequence carries `Φ₀` to
`Φ_N` up to a phase and an error `N η`. Together with two elementary estimates on the choice of the
constants this is the error analysis of the sequence of Schrödinger equations in Ge, Molnár and
Cirac, arXiv:1508.00570v2, main text, Eqs. (7)–(12).

## Main results

* `Adiabatic.exists_phase_norm_sequential_sub_le` — accumulation of the errors.
* `Adiabatic.log_rpow_le_of_error` — the runtime for an error `ε / (2N)` is `O(log^{1+α}(N/ε))`.
* `Adiabatic.exists_localization_constant` — the localization radius `χ τ`.
-/

@[expose] public section

open Set

namespace Adiabatic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Accumulation of errors.** The `n`-th evolution starts where the previous one ends. -/
theorem exists_phase_norm_sequential_sub_le [CompleteSpace E] {G : ℕ → ℝ → E →L[ℂ] E} {τ η : ℝ}
    {N : ℕ}
    (hG : ∀ n < N, ContinuousOn (G n) (Icc 0 1))
    (hsymm : ∀ n < N, ∀ s ∈ Icc (0 : ℝ) 1, (G n s : E →ₗ[ℂ] E).IsSymmetric)
    {Φ : ℕ → E}
    (hstep : ∀ n < N, ∀ χ : ℝ → E, χ 0 = Φ n →
      (∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt χ (-Complex.I • (τ : ℂ) • G n s (χ s)) (Icc 0 1) s) →
      ∃ θ : ℝ, ‖χ 1 - Complex.exp (θ * Complex.I) • Φ (n + 1)‖ ≤ η)
    {ψ : ℕ → ℝ → E} (hψ0 : ψ 0 0 = Φ 0) (hnext : ∀ n < N, ψ (n + 1) 0 = ψ n 1)
    (hψ : ∀ n < N, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (ψ n) (-Complex.I • (τ : ℂ) • G n s (ψ n s)) (Icc 0 1) s) :
    ∀ n ≤ N, ∃ θ : ℝ, ‖ψ n 0 - Complex.exp (θ * Complex.I) • Φ n‖ ≤ n * η := by
  intro n hn
  induction n with
  | zero => exact ⟨0, by simp [hψ0]⟩
  | succ n ih =>
    have hn' : n < N := hn
    obtain ⟨θ, hθ⟩ := ih hn'.le
    have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hsm : ∀ s ∈ Icc (0 : ℝ) 1, (((τ : ℂ) • G n s : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric := by
      intro s hs x y
      have h1 := hsymm n hn' s hs x y
      simp only [ContinuousLinearMap.coe_coe] at h1
      change inner ℂ ((τ : ℂ) • G n s x) y = inner ℂ x ((τ : ℂ) • G n s y)
      rw [inner_smul_left, inner_smul_right, h1, Complex.conj_ofReal]
    -- the exact evolution of `Φ n`
    obtain ⟨χ, hχ0, hχ⟩ := LinearEvolution.exists_solution zero_le_one
      (T := fun s ↦ ContinuousLinearMap.restrictScalars ℝ (-Complex.I • (τ : ℂ) • G n s))
      ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).continuous.comp_continuousOn
        (((hG n hn').const_smul (τ : ℂ)).const_smul (-Complex.I))) (Φ n)
    obtain ⟨θ', hθ'⟩ := hstep n hn' χ hχ0 hχ
    refine ⟨θ + θ', ?_⟩
    set e := Complex.exp (θ * Complex.I)
    have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hdiff := LinearEvolution.norm_eq_of_selfAdjoint (h := fun s ↦ (τ : ℂ) • G n s) hsm
      (x := fun s ↦ ψ n s - e • χ s) (fun s hs ↦ by
        refine ((hψ n hn' s hs).fun_sub ((hχ s hs).fun_const_smul e)).congr_deriv ?_
        change _ - e • (-Complex.I • (τ : ℂ) • G n s (χ s)) =
          -Complex.I • ((τ : ℂ) • G n s (ψ n s - e • χ s))
        rw [map_sub, map_smul]
        module) h11
    have hexp : Complex.exp (((θ + θ' : ℝ) : ℂ) * Complex.I) =
        e * Complex.exp (θ' * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [hnext n hn', hexp, mul_smul]
    calc _ = ‖(ψ n 1 - e • χ 1) + e • (χ 1 - Complex.exp (θ' * Complex.I) • Φ (n + 1))‖ := by
          congr 1; rw [smul_sub]; abel
      _ ≤ n * η + 1 * η := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [hdiff, hχ0]; exact hθ
          · rw [norm_smul, he]; gcongr
      _ = _ := by push_cast; ring

/-- The logarithm in the runtime for the error `ε / (2N)` per step. -/
theorem log_rpow_le_of_error {A α : ℝ} (hA : 1 ≤ A) (hα : 0 ≤ α) {N : ℕ} (hN : 1 ≤ N) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log (A / (ε / (2 * N))) ^ (1 + α) ≤
      (1 + Real.log (2 * A)) ^ (1 + α) * (1 + Real.log (N / ε)) ^ (1 + α) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNε : 1 ≤ N / ε := (one_le_div hε).mpr (hε1.trans hN')
  have h1 : 0 ≤ Real.log (N / ε) := Real.log_nonneg hNε
  have h2 : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have h3 : A / (ε / (2 * N)) = 2 * A * (N / ε) := by field_simp
  rw [h3, Real.log_mul (by positivity) (by positivity), ← Real.mul_rpow (by positivity)
    (by positivity)]
  gcongr
  nlinarith

/-- **The localization constant.** For a rate `v`, a prefactor `A` and runtimes
`τ ≥ C (1 + log(N/ε))`, a localization radius `χ τ` with a constant `χ` makes the localization
error per step at most `ε / (2N)`. -/
theorem exists_localization_constant {A v C : ℝ} (hA : 0 ≤ A) (hC : 0 < C) :
    ∃ χ : ℝ, 0 < χ ∧ ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ τ : ℝ,
      C * (1 + Real.log (N / ε)) ≤ τ → ∀ r : ℝ, χ * τ ≤ r →
        A * N * τ ^ 2 * Real.exp (v * τ - r) ≤ ε / (2 * N) := by
  set B := Real.log (4 * A + 1) with hB
  have hB0 : 0 ≤ B := Real.log_nonneg (by linarith)
  refine ⟨|v| + 1 + (B + 2) / C, by positivity, fun N hN ε hε hε1 τ hτ r hr ↦ ?_⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNε : 1 ≤ N / ε := (one_le_div hε).mpr (hε1.trans hN')
  have hL : 0 ≤ Real.log (N / ε) := Real.log_nonneg hNε
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN'
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  have h1 : τ ^ 2 ≤ 2 * Real.exp τ := by
    have := Real.pow_div_factorial_le_exp τ hτ0.le 2
    norm_num at this; linarith
  have h2 : B + 2 * (1 + Real.log (N / ε)) ≤ (B + 2) / C * τ := by
    calc B + 2 * (1 + Real.log (N / ε)) ≤ (B + 2) * (1 + Real.log (N / ε)) := by nlinarith
      _ = (B + 2) / C * (C * (1 + Real.log (N / ε))) := by field_simp
      _ ≤ _ := by gcongr
  have h3 : Real.log (N ^ 2 / ε) ≤ 2 * (1 + Real.log (N / ε)) := by
    have hlε : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
    rw [Real.log_div (by positivity) hε.ne', Real.log_div (by positivity) hε.ne', Real.log_pow]
    push_cast; linarith
  have h4 : v * τ - r + τ ≤ -(B + Real.log (N ^ 2 / ε)) := by
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self v) hτ0.le]
  calc A * N * τ ^ 2 * Real.exp (v * τ - r) ≤
        A * N * (2 * Real.exp τ) * Real.exp (v * τ - r) := by gcongr
    _ = 2 * A * N * Real.exp (v * τ - r + τ) := by rw [Real.exp_add]; ring
    _ ≤ 2 * A * N * Real.exp (-(B + Real.log (N ^ 2 / ε))) := by gcongr
    _ = 2 * A * N * ((4 * A + 1)⁻¹ * (ε / N ^ 2)) := by
        rw [Real.exp_neg, Real.exp_add, hB, Real.exp_log (by positivity),
          Real.exp_log (by positivity), mul_inv, inv_div]
    _ = (4 * A / (4 * A + 1)) * (ε / (2 * N)) := by field_simp; ring
    _ ≤ 1 * (ε / (2 * N)) := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = _ := one_mul _

end Adiabatic
