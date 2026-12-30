/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.Kaluza
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Convergent reciprocal power series

The Cauchy product of the two positive series is the shift of
the original series. This gives the reciprocal at every nonnegative
argument below one, including zero without a limiting argument.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Real

/-- Power series with real coefficients. -/
noncomputable def momentSeries (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑' i, a i * x ^ i

namespace IsDecreasingLogConvex

variable {a : ℕ → ℝ} (ha : IsDecreasingLogConvex a) {x : ℝ}
include ha

/-- Convergence of the original series from comparison with a geometric sum. -/
theorem summable_moment (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Summable fun n : ℕ => a n * x ^ n := by
  apply (summable_geometric_of_lt_one hx.1 hx.2).of_nonneg_of_le
  · exact fun n => mul_nonneg (ha.pos n).le (pow_nonneg hx.1 n)
  · exact fun n => mul_le_of_le_one_left (pow_nonneg hx.1 n)
      ((ha.antitone (Nat.zero_le n)).trans_eq ha.initial)

/-- The reciprocal correction series converges even at one. -/
theorem summable_kaluza_moment (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Summable fun n : ℕ => kaluzaCoeff a n * x ^ n :=
  ha.summable_kaluza.of_nonneg_of_le
    (fun n => mul_nonneg (ha.kaluza_nonneg n) (pow_nonneg hx.1 n))
    (fun n => mul_le_of_le_one_right (ha.kaluza_nonneg n) (pow_le_one₀ hx.1 hx.2))

/-- The constant term alone gives a unit lower bound. -/
theorem one_le_momentSeries (hx : x ∈ Set.Ico (0 : ℝ) 1) : 1 ≤ momentSeries a x := by
  have h := (ha.summable_moment hx).le_tsum 0
    (fun n _ => mul_nonneg (ha.pos n).le (pow_nonneg hx.1 n))
  simpa only [momentSeries, ha.initial, pow_zero, mul_one] using h

/-- Cauchy product of the correction and original series. -/
theorem kaluza_moment_mul (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    momentSeries (kaluzaCoeff a) x * momentSeries a x =
      ∑' n : ℕ, a (n + 1) * x ^ n := by
  rw [momentSeries, momentSeries, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (ha.summable_kaluza_moment ⟨hx.1, hx.2.le⟩).norm (ha.summable_moment hx).norm]
  refine tsum_congr fun n => ?_
  rw [← ha.kaluza_convolution n, Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

/-- Inverting a normalized series by a positive-coefficient correction. -/
theorem inv_momentSeries (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (momentSeries a x)⁻¹ = 1 - x * momentSeries (kaluzaCoeff a) x := by
  apply inv_eq_of_mul_eq_one_right
  have h : momentSeries a x = 1 + x * (momentSeries (kaluzaCoeff a) x * momentSeries a x) := by
    rw [ha.kaluza_moment_mul hx, momentSeries, (ha.summable_moment hx).tsum_eq_zero_add,
      ha.initial, pow_zero, mul_one, ← tsum_mul_left]
    congr 1
    exact tsum_congr fun n => by rw [pow_succ]; ring
  linarith only [h]

end IsDecreasingLogConvex

end Real
