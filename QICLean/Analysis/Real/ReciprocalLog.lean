/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.LogRatioSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rational approximants to the reciprocal logarithm

For transmission probability `p` write `z=(1-p)/(1+p)`. The leading
term `1/(2z)` and corrections through `z^(2n-1)` have error exactly
`z^(2n+1)` times a continuous function of `p`.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Real

/-- Reciprocal log approximation with `n` finite corrections. -/
noncomputable def reciprocalLogApprox (n : ℕ) (p : ℝ) : ℝ :=
  kaluzaPolynomial oddMoment n (logCoordinate p ^ 2) / (2 * logCoordinate p)

/-- The normalized error, extended continuously at zero and one. -/
noncomputable def reciprocalLogError (n : ℕ) (p : ℝ) : ℝ :=
  kaluzaTail oddMoment n (logCoordinate p ^ 2) / 2

/-- Exact truncation formula with no smallness requirement beyond `0 < p < 1`. -/
theorem reciprocalLogApprox_sub_inv {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    reciprocalLogApprox n p - (-log p)⁻¹ =
      logCoordinate p ^ (2 * n + 1) * reciprocalLogError n p := by
  have hz := logCoordinate_mem_Ioo hp
  have hx : logCoordinate p ^ 2 ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sq_nonneg _, pow_lt_one₀ hz.1.le hz.2 (by decide)⟩
  rw [inv_neg_log_eq_oddMoment hp, reciprocalLogApprox, ← sub_div,
    oddMoment_logConvex.kaluzaPolynomial_sub_inv hx, reciprocalLogError,
    ← pow_mul, show 2 * (n + 1) = 2 * n + 1 + 1 by omega, pow_succ]
  have hn := hz.1.ne'
  field_simp

/-- Adding one correction reduces the approximation by an explicit odd power. -/
theorem reciprocalLogApprox_sub_succ {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    reciprocalLogApprox n p - reciprocalLogApprox (n + 1) p =
      logCoordinate p ^ (2 * n + 1) * (kaluzaCoeff oddMoment n / 2) := by
  unfold reciprocalLogApprox kaluzaPolynomial
  rw [sum_range_succ, ← sub_div, pow_succ _ (2 * n), pow_mul]
  have hn := (logCoordinate_mem_Ioo hp).1.ne'
  field_simp
  ring

/-- The leading term includes the universal half-unit correction. -/
theorem reciprocalLogApprox_zero {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    reciprocalLogApprox 0 p = 1 / (1 - p) - 1 / 2 := by
  have hn := (sub_pos.mpr hp.2).ne'
  have hd : 1 + p ≠ 0 := (add_pos one_pos hp.1).ne'
  simp only [reciprocalLogApprox, kaluzaPolynomial, range_zero, sum_empty,
    mul_zero, sub_zero, logCoordinate]
  field_simp
  ring

/-- Two corrections suffice for fifth-order accuracy. -/
theorem reciprocalLogApprox_two {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    reciprocalLogApprox 2 p = 1 / (1 - p) - 1 / 2 -
      logCoordinate p / 6 - 2 * logCoordinate p ^ 3 / 45 := by
  obtain ⟨hc, hd, _⟩ := oddMoment_kaluza_first
  have h₀ := reciprocalLogApprox_sub_succ hp 0
  have h₁ := reciprocalLogApprox_sub_succ hp 1
  rw [reciprocalLogApprox_zero hp, hc] at h₀
  rw [hd] at h₁
  norm_num at h₀ h₁ ⊢
  linarith

end Real
