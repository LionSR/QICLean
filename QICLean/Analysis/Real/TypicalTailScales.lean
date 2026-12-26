/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Ring.Star

/-!
# The typical spectral width for a logarithmic cut budget

For a cut budget at most `C * n * (log n)^12`, the exponent of the marginal-tail
estimate at width `n^(3/5)` is at least a constant times `n^(1/10) / (log n)^6`.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, `08-scanner.tex`, lines 405–414, at commit
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
This auxiliary numerical result derives neither the geometric budget bound
nor the spectral tail estimate for an actual Hamiltonian.

Independently formalized; no upstream Lean proof text reused.
-/

@[expose] public section

namespace Entropy

/-- The logarithmic cut budget gives the sharper exponent with denominator
`(log n)^6`. This is the scalar estimate used in the tail calculation of
OpenAI's area-law manuscript, `08-scanner.tex`, lines 405–414, specialized
to the twelfth logarithmic power. No geometric budget bound is asserted. -/
theorem typicalWidth_div_sqrt_log_pow_twelve_budget_ge {θ C B n : ℝ}
    (hθ : 0 ≤ θ) (hC : 0 < C) (hB : 0 < B) (hn : 1 < n)
    (hBn : B ≤ C * n * (Real.log n) ^ 12) :
    (32 * Real.sqrt ((1 + θ) * C))⁻¹ * n ^ ((1 : ℝ) / 10) / (Real.log n) ^ 6 ≤
      n ^ ((3 : ℝ) / 5) / (32 * Real.sqrt ((1 + θ) * B)) := by
  have hθ1 : 0 < 1 + θ := by linarith
  have hn0 : 0 < n := lt_trans zero_lt_one hn
  have hlog : 0 < Real.log n := Real.log_pos hn
  have hsqrtlog : Real.sqrt ((Real.log n) ^ 12) = (Real.log n) ^ 6 := by
    rw [show (12 : ℕ) = 6 * 2 from rfl, pow_mul, Real.sqrt_sq (by positivity)]
  have hdenom : 32 * Real.sqrt ((1 + θ) * B) ≤
      (32 * Real.sqrt ((1 + θ) * C)) * Real.sqrt n * (Real.log n) ^ 6 := by
    calc
      _ ≤ 32 * Real.sqrt ((1 + θ) * (C * n * (Real.log n) ^ 12)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left hBn hθ1.le)) (by norm_num)
      _ = _ := by
        rw [show (1 + θ) * (C * n * (Real.log n) ^ 12) =
          ((1 + θ) * C * n) * (Real.log n) ^ 12 by ring,
          Real.sqrt_mul (by positivity : 0 ≤ (1 + θ) * C * n),
          Real.sqrt_mul (mul_nonneg hθ1.le hC.le), hsqrtlog]
        ring
  have hsplit : n ^ ((3 : ℝ) / 5) = n ^ ((1 : ℝ) / 10) * Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]
    norm_num
  have hdpos : 0 < 32 * Real.sqrt ((1 + θ) * B) := by positivity
  have hspos : 0 < Real.sqrt n := by positivity
  have hcpos : 0 < 32 * Real.sqrt ((1 + θ) * C) := by positivity
  calc
    _ = n ^ ((3 : ℝ) / 5) /
        ((32 * Real.sqrt ((1 + θ) * C)) * Real.sqrt n * (Real.log n) ^ 6) := by
      rw [hsplit]
      field_simp [hspos.ne', hcpos.ne', hlog.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (Real.rpow_nonneg hn0.le _) hdpos hdenom

end Entropy
