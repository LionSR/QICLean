/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.GoldenThompson
public import QICLean.Analysis.Exponential.TraceSplitting
import QICLean.Analysis.Exponential.TraceExponentialPerturbation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Quantitative Golden–Thompson inequality

The logarithmic gap is quadratic in the commutator. Only the spectral
width of the smaller piece enters the coefficient. In particular the
estimate applies uniformly as the other system grows.
-/

@[expose] public section

open NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B H K : Matrix n n ℂ}
local notation "Mat" => Matrix n n ℂ

omit [Nonempty n] in
/-- Symmetry of the logarithmic gap. -/
theorem goldenThompsonGap_comm (A B : Mat) : goldenThompsonGap A B = goldenThompsonGap B A := by
  rw [goldenThompsonGap, goldenThompsonGap, trace_mul_comm, add_comm]

/-- Adding arbitrary scalar shifts to the exponents leaves the gap unchanged. -/
theorem goldenThompsonGap_add_smul_one (hA : A.IsHermitian) (hB : B.IsHermitian) (c d : ℝ) :
    goldenThompsonGap (A + c • 1) (B + d • 1) = goldenThompsonGap A B := by
  have hp := (Complex.pos_iff.mp (hA.add hB).posDef_exp.trace_pos).1
  have hq := lt_of_lt_of_le hp (hA.goldenThompson hB)
  rw [goldenThompsonGap, goldenThompsonGap, add_add_add_comm A, ← add_smul, exp_add_smul_one,
    exp_add_smul_one, exp_add_smul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Real.exp_add, trace_smul, trace_smul, Complex.real_smul, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Real.log_mul (Real.exp_pos _).ne' hq.ne',
    Real.log_mul (Real.exp_pos _).ne' hp.ne']
  ring

/-- Relative trace error gives a logarithmic bound with no ambient dimension.
Any enclosing spectral interval of the first exponent suffices. -/
theorem goldenThompsonGap_le_log_of_width (hA : A.IsHermitian) (hB : B.IsHermitian)
    {a b : ℝ} (ha : A ≤ a • (1 : Mat)) (hb : b • (1 : Mat) ≤ A) :
    goldenThompsonGap A B ≤
      Real.log (1 + ‖A * B - B * A‖ ^ 2 * ((2 + 3 * Real.exp (a - b)) / 120)) := by
  have hp := (Complex.pos_iff.mp (hA.add hB).posDef_exp.trace_pos).1
  have hq := lt_of_lt_of_le hp (hA.goldenThompson hB)
  rw [goldenThompsonGap, ← Real.log_div hq.ne' hp.ne']
  refine Real.log_le_log (div_pos hq hp) ((div_le_iff₀ hp).mpr ?_)
  rw [add_mul, one_mul, add_comm, ← sub_le_iff_le_add]
  exact (le_abs_self _).trans (abs_re_trace_exp_mul_sub_exp_add_le_width hA hB ha hb)

private theorem log_le_left (hA : A.IsHermitian) (hB : B.IsHermitian) :
    goldenThompsonGap A B ≤
      Real.log (1 + ‖A * B - B * A‖ ^ 2 * ((2 + 3 * Real.exp (2 * ‖A‖)) / 120)) := by
  have ha : A ≤ ‖A‖ • (1 : Mat) := by
    simpa [Algebra.algebraMap_eq_smul_one] using hA.isSelfAdjoint.le_algebraMap_norm_self
  have hb : -‖A‖ • (1 : Mat) ≤ A := by
    rw [neg_smul, neg_le]
    simpa [Algebra.algebraMap_eq_smul_one] using hA.neg.isSelfAdjoint.le_algebraMap_norm_self
  simpa only [sub_neg_eq_add, two_mul] using goldenThompsonGap_le_log_of_width hA hB ha hb

/-- The prefactor sees the smaller of the two operator norms. -/
theorem goldenThompsonGap_le_log (hA : A.IsHermitian) (hB : B.IsHermitian) :
    goldenThompsonGap A B ≤
      Real.log (1 + ‖A * B - B * A‖ ^ 2 * ((2 + 3 * Real.exp (2 * min ‖A‖ ‖B‖)) / 120)) := by
  rcases le_total ‖A‖ ‖B‖ with h | h
  · rw [min_eq_left h]
    exact log_le_left hA hB
  rw [min_eq_right h, goldenThompsonGap_comm, norm_sub_rev]
  exact log_le_left hB hA

/-- **Squared commutator bound.** For small exponents the prefactor tends to `1/24`. -/
theorem goldenThompsonGap_le (hA : A.IsHermitian) (hB : B.IsHermitian) :
    goldenThompsonGap A B ≤
      ‖A * B - B * A‖ ^ 2 * ((2 + 3 * Real.exp (2 * min ‖A‖ ‖B‖)) / 120) := by
  refine (goldenThompsonGap_le_log hA hB).trans ?_
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)

/-- **Fourth-order temperature scaling** for Hermitian Hamiltonians. -/
theorem goldenThompsonGap_neg_smul_le (hA : A.IsHermitian) (hB : B.IsHermitian) (β : ℝ) :
    goldenThompsonGap ((-β) • A) ((-β) • B) ≤
      β ^ 4 * ‖A * B - B * A‖ ^ 2 *
        ((2 + 3 * Real.exp (2 * |β| * min ‖A‖ ‖B‖)) / 120) := by
  have h := goldenThompsonGap_le (hA.smul (IsSelfAdjoint.all (-β)))
    (hB.smul (IsSelfAdjoint.all (-β)))
  have he : (-β) • A * (-β) • B - (-β) • B * (-β) • A = β ^ 2 • (A * B - B * A) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg, sq, smul_sub]
  rw [he, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_sq,
    ← mul_min_of_nonneg _ _ (abs_nonneg _), mul_pow, ← pow_mul] at h
  simpa only [mul_assoc] using h

open Filter Topology

private theorem log_diff_limit {f g : ℝ → ℝ} {d c : ℝ} (hd : 0 < d)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (hf0 : f 0 = d) (hg0 : g 0 = d)
    (ht : Tendsto (fun t ↦ (f t - g t) / t ^ 4) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun t ↦ (Real.log (f t) - Real.log (g t)) / t ^ 4)
      (𝓝[≠] 0) (𝓝 (c / d)) := by
  have hf' := tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ) hf.tendsto
  have hg' := tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ) hg.tendsto
  rw [hf0] at hf'
  rw [hg0] at hg'
  have hq := hf'.div hg' hd.ne'
  rw [div_self hd.ne'] at hq
  have h1 := Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)
  have hs : ContinuousAt (dslope Real.log 1) 1 := continuousAt_dslope_same.mpr h1.differentiableAt
  have hd' := hs.tendsto.comp hq
  rw [dslope_same, h1.deriv, inv_one] at hd'
  have hu := (ht.div hg' hd.ne').mul hd'
  rw [mul_one] at hu
  refine hu.congr' ?_
  filter_upwards [hf'.eventually (lt_mem_nhds hd), hg'.eventually (lt_mem_nhds hd)] with t hf' hg'
  change 0 < f t at hf'
  change 0 < g t at hg'
  have he := sub_smul_dslope Real.log 1 (f t / g t)
  rw [smul_eq_mul, Real.log_div hf'.ne' hg'.ne', Real.log_one, sub_zero] at he
  change (f t - g t) / t ^ 4 / g t * dslope Real.log 1 (f t / g t) = _
  rw [← he, show (f t - g t) / t ^ 4 / g t = (f t / g t - 1) / t ^ 4 by
    rw [div_right_comm, sub_div, div_self hg'.ne']]
  ring

/-- **Exact leading coefficient of the logarithmic gap.** This replaces
the operator-norm square by its normalized Hilbert–Schmidt counterpart
in the high-temperature limit. -/
theorem tendsto_goldenThompsonGap_div_fourth (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Tendsto (fun t : ℝ ↦ goldenThompsonGap (t • A) (t • B) / t ^ 4) (𝓝[≠] 0)
      (𝓝 (((A * B - B * A)ᴴ * (A * B - B * A)).trace.re / (24 * Fintype.card n))) := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  simp only [goldenThompsonGap, ← smul_add]
  rw [show ((A * B - B * A)ᴴ * (A * B - B * A)).trace.re / (24 * Fintype.card n) =
      ((A * B - B * A)ᴴ * (A * B - B * A)).trace.re / 24 / Fintype.card n by
    rw [div_div]]
  refine log_diff_limit (d := Fintype.card n) (by positivity) ?_ ?_ (by simp) (by simp)
    (tendsto_trace_exp_gap_div_fourth hA hB)
  · apply Continuous.continuousAt
    exact Complex.continuous_re.comp (Continuous.matrix_trace (by fun_prop))
  apply Continuous.continuousAt
  exact Complex.continuous_re.comp (Continuous.matrix_trace (by fun_prop))

end Matrix
