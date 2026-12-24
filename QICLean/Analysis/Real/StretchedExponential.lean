/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Sums of powers against stretched exponentials

For `0 < α ≤ 1` and `ε > 0` the function `e^{-ε k^α}` of a natural number `k` is smaller than every
power of `1/(k + 1)`, and the sums `∑_k (k + 1)^q e^{-ε k^α}` are bounded.

## Main results

* `Real.exists_pow_mul_exp_neg_rpow_le`: `(k + 1)^q e^{-ε k^α} ≤ M`.
* `Real.exists_sum_range_pow_mul_exp_neg_rpow_le`: the partial sums are bounded.
* `Real.exists_pow_mul_exp_neg_rpow_le_exp`: a power is absorbed by any loss in the rate.
-/

@[expose] public section

namespace Real

/-- `∑_{d < n} 1/(d + 1)² ≤ 2`. -/
theorem sum_range_one_div_add_one_sq_le (n : ℕ) :
    ∑ d ∈ Finset.range n, 1 / ((d : ℝ) + 1) ^ 2 ≤ 2 := by
  have h : ∑ d ∈ Finset.range n, 1 / ((d : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have h1 : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
          rw [div_sub_div _ _ hn'.ne' (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
  exact h.trans (sub_le_self _ (by positivity))

/-- `(k + 1)^q e^{-ε k^α}` is bounded for `0 < α ≤ 1` and `ε > 0`. -/
theorem exists_pow_mul_exp_neg_rpow_le {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) (hα1 : α ≤ 1)
    (q : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ((k : ℝ) + 1) ^ q * exp (-(ε * (k : ℝ) ^ α)) ≤ M := by
  set m := ⌈(q : ℝ) / α⌉₊ with hm
  refine ⟨exp ε * (m.factorial / ε ^ m), by positivity, fun k ↦ ?_⟩
  set u : ℝ := ((k : ℝ) + 1) ^ α with hu
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by simp
  have hu1 : 1 ≤ u := one_le_rpow hk1 hα.le
  have hpow : ((k : ℝ) + 1) ^ q ≤ u ^ m := by
    rw [← rpow_natCast, ← rpow_natCast, hu, ← rpow_mul (by positivity)]
    refine rpow_le_rpow_of_exponent_le hk1 ?_
    have h := Nat.le_ceil ((q : ℝ) / α)
    rwa [div_le_iff₀ hα, mul_comm] at h
  have hexp : exp (-(ε * (k : ℝ) ^ α)) ≤ exp ε * exp (-(ε * u)) := by
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have h : u ≤ (k : ℝ) ^ α + 1 := by
      simpa using rpow_add_le_add_rpow (Nat.cast_nonneg k) zero_le_one hα.le hα1
    nlinarith
  have hfac := pow_div_factorial_le_exp (x := ε * u) (by positivity) m
  have hum : u ^ m * exp (-(ε * u)) ≤ m.factorial / ε ^ m := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
    rw [div_le_iff₀ (by positivity), mul_pow] at hfac
    linarith
  calc _ ≤ u ^ m * (exp ε * exp (-(ε * u))) := by gcongr
    _ = exp ε * (u ^ m * exp (-(ε * u))) := by ring
    _ ≤ _ := by gcongr

/-- The partial sums of `(k + 1)^q e^{-ε k^α}` are bounded for `0 < α ≤ 1` and `ε > 0`. -/
theorem exists_sum_range_pow_mul_exp_neg_rpow_le {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hα1 : α ≤ 1) (q : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
      ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ q * exp (-(ε * (k : ℝ) ^ α)) ≤ M := by
  obtain ⟨M, hM, h⟩ := exists_pow_mul_exp_neg_rpow_le hε hα hα1 (q + 2)
  refine ⟨M * 2, by positivity, fun n ↦ ?_⟩
  calc _ ≤ ∑ k ∈ Finset.range n, M * (1 / ((k : ℝ) + 1) ^ 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        refine le_of_eq_of_le ?_ (h k)
        ring
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        gcongr
        exact sum_range_one_div_add_one_sq_le n

/-- A power is absorbed by any loss in the rate: `(k + 1)^q e^{-c k^α} ≤ M e^{-c' k^α}` for
`c' < c`. -/
theorem exists_pow_mul_exp_neg_rpow_le_exp {c c' α : ℝ} (hc : c' < c) (hα : 0 < α) (hα1 : α ≤ 1)
    (q : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ((k : ℝ) + 1) ^ q * exp (-(c * (k : ℝ) ^ α)) ≤
      M * exp (-(c' * (k : ℝ) ^ α)) := by
  obtain ⟨M, hM, h⟩ := exists_pow_mul_exp_neg_rpow_le (sub_pos.mpr hc) hα hα1 q
  refine ⟨M, hM, fun k ↦ ?_⟩
  calc _ = ((k : ℝ) + 1) ^ q * exp (-((c - c') * (k : ℝ) ^ α)) * exp (-(c' * (k : ℝ) ^ α)) := by
        rw [mul_assoc, ← exp_add]
        ring_nf
    _ ≤ _ := by gcongr; exact h k

end Real
