/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.Specht
public import QICLean.Entropy.Relative.SymmetricPinsker
import QICLean.Entropy.Relative.OptimalPinsker
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# Converting an entropy balance to response bounds

Both a change in the Gibbs parameters and replacement by the product
of the marginals have a symmetric entropy balance. The test observable
in that balance is defined up to scalar addition.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A ρ σ : Matrix n n ℂ}
local notation "Mat" => Matrix n n ℂ

/-- Scalar multiples of the identity make no contribution to an
expectation difference at equal mass. -/
theorem trace_sub_smul_one_mul_sub (ht : ρ.trace = σ.trace) (A : Mat) (c : ℝ) :
    ((A - c • (1 : Mat)) * (ρ - σ)).trace = (A * (ρ - σ)).trace := by
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, trace_sub,
    ht, sub_self, smul_zero, sub_zero]

/-- A shift-independent bound for an expectation difference. -/
theorem abs_re_trace_mul_sub_le (ht : ρ.trace = σ.trace) (A : Mat) (c : ℝ) :
    |(A * (ρ - σ)).trace.re| ≤ ‖A - c • (1 : Mat)‖ * traceNorm (ρ - σ) := by
  rw [← trace_sub_smul_one_mul_sub ht A c, trace_mul_comm]
  exact (Complex.abs_re_le_norm _).trans (norm_trace_mul_le_l2_opNorm_mul_traceNorm _ _)

variable (hr : ρ.PosDef) (ht : ρ.trace = 1) (hs : σ.PosDef) (hu : σ.trace = 1)
  (he : quantumRelativeEntropy ρ σ + quantumRelativeEntropy σ ρ ≤ (A * (ρ - σ)).trace.re)

include hr ht hs hu he

/-- Centering a balance at any scalar gives a nonlinear bound on the state change. -/
theorem traceNorm_sub_le_tanh_of_balance (c : ℝ) :
    traceNorm (ρ - σ) ≤ 2 * Real.tanh (‖A - c • (1 : Mat)‖ / 2) := by
  apply traceNorm_sub_le_tanh_of_quantumRelativeEntropy_sum_le
    hr.posSemidef ht hs.posSemidef hu (hs.ker_le_any _) (hr.ker_le_any _) (norm_nonneg _)
  exact he.trans ((le_abs_self _).trans (abs_re_trace_mul_sub_le (ht.trans hu.symm) A c))

/-- The strength of the same balance controls each directed entropy through
the centered operator norm, under no commutativity assumption. -/
theorem quantumRelativeEntropy_le_logSpecht_of_balance (hA : A.IsHermitian) (c : ℝ) :
    quantumRelativeEntropy ρ σ ≤ Real.logSpecht (2 * ‖A - c • (1 : Mat)‖) := by
  have h := hA.sub (isHermitian_one.smul (IsSelfAdjoint.all c))
  have hl := trace_change_sub_relativeEntropy_le_logSpecht_of_norm h.neg
    hs.posSemidef hu hr ht (norm_neg _).le
  rw [← neg_sub ρ σ, neg_mul_neg, trace_sub_smul_one_mul_sub (ht.trans hu.symm)] at hl
  linarith only [he, hl]

end Matrix
