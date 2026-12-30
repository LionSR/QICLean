/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Positive.QuantumChernoff
public import QICLean.Analysis.TraceInequality.WeightedFidelity
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Lower bounds on testing error from root fidelity

Both the square-root expression and the simpler multiplicative lower
bound hold for every prior and singular states as well.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}
  (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (ht : ρ.trace = 1) (hu : σ.trace = 1)
  {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)

include hρ hσ ht hu hp

/-- The two-outcome decision error obeys a quadratic constraint. -/
theorem rootFidelity_sq_le_error_mul_success :
    p * (1 - p) * rootFidelity ρ σ ^ 2 ≤
      optimalHypothesisTestError p ρ σ * (1 - optimalHypothesisTestError p ρ σ) := by
  rw [optimalHypothesisTestError_eq hρ.isHermitian hσ.isHermitian ht hu,
    ← traceNorm_eq_re_trace_abs]
  linarith only [traceNorm_weighted_sub_sq_le hρ hσ ht hu hp]

/-- Lower bound for arbitrary prior in terms of any lower bound on fidelity. -/
theorem le_optimalHypothesisTestError_of_le_rootFidelity {b : ℝ}
    (hb : 0 ≤ b) (hf : b ≤ rootFidelity ρ σ) :
    (1 - √(1 - 4 * p * (1 - p) * b ^ 2)) / 2 ≤ optimalHypothesisTestError p ρ σ := by
  have h := traceNorm_weighted_sub_sq_le hρ hσ ht hu hp
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hf 2)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hp.1) (sub_nonneg.mpr hp.2))
  rw [optimalHypothesisTestError_eq hρ.isHermitian hσ.isHermitian ht hu,
    ← traceNorm_eq_re_trace_abs]
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (Real.le_sqrt_of_sq_le (h.trans (sub_le_sub_left he 1))) _) (by norm_num)

/-- A multiplicative lower bound useful for products. -/
theorem mul_rootFidelity_sq_le_optimalHypothesisTestError :
    p * (1 - p) * rootFidelity ρ σ ^ 2 ≤ optimalHypothesisTestError p ρ σ := by
  linarith only [rootFidelity_sq_le_error_mul_success hρ hσ ht hu hp,
    sq_nonneg (optimalHypothesisTestError p ρ σ)]

end Matrix
