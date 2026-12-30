/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.KaluzaConvolution
public import QICLean.Analysis.Real.KaluzaMass
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous remainders for the reciprocal expansion

After extracting the first omitted power, the remainder increases
from the first omitted coefficient to the remaining mass. The whole
closed interval is attained by the continuous extension.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Real

/-- Coefficient of the first omitted power, including all higher-order
terms. It has well-defined values at both endpoints. -/
noncomputable def kaluzaTail (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  momentSeries (fun i => kaluzaCoeff a (i + n)) x

namespace IsDecreasingLogConvex

variable {a : ℕ → ℝ} (ha : IsDecreasingLogConvex a) {x : ℝ}
include ha

/-- Summability of every shifted tail throughout the closed unit interval. -/
theorem summable_kaluzaTail (n : ℕ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Summable fun i : ℕ => kaluzaCoeff a (i + n) * x ^ i :=
  ((summable_nat_add_iff n).mpr ha.summable_kaluza).of_nonneg_of_le
    (fun i => mul_nonneg (ha.kaluza_nonneg (i + n)) (pow_nonneg hx.1 i))
    (fun i => mul_le_of_le_one_right (ha.kaluza_nonneg (i + n)) (pow_le_one₀ hx.1 hx.2))

/-- Continuity up to both endpoints by a summable majorant. -/
theorem continuousOn_kaluzaTail (n : ℕ) :
    ContinuousOn (kaluzaTail a n) (Set.Icc (0 : ℝ) 1) := by
  unfold kaluzaTail momentSeries
  apply continuousOn_tsum (fun i => by fun_prop)
    ((summable_nat_add_iff n).mpr ha.summable_kaluza)
  intro i y hy
  have hi := ha.kaluza_nonneg (i + n)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hi (pow_nonneg hy.1 i))]
  exact mul_le_of_le_one_right hi (pow_le_one₀ hy.1 hy.2)

/-- All coefficients of the tail are nonnegative. -/
theorem monotoneOn_kaluzaTail (n : ℕ) :
    MonotoneOn (kaluzaTail a n) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy h
  exact (ha.summable_kaluzaTail n hx).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 h i) (ha.kaluza_nonneg _))
    (ha.summable_kaluzaTail n hy)

/-- The value at zero is the first omitted coefficient. -/
theorem kaluzaTail_zero (n : ℕ) : kaluzaTail a n 0 = kaluzaCoeff a n := by
  have hx : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  rw [kaluzaTail, momentSeries, (ha.summable_kaluzaTail n hx).tsum_eq_zero_add]
  simp

/-- The value at one is exactly the unspent mass. -/
theorem kaluzaTail_one (n : ℕ) :
    kaluzaTail a n 1 = (∑' i, kaluzaCoeff a i) - ∑ i ∈ range n, kaluzaCoeff a i := by
  rw [kaluzaTail, momentSeries, ← ha.summable_kaluza.sum_add_tsum_nat_add n]
  simp

/-- The normalized remainder attains precisely the interval between
the first omitted term and the entire remaining mass. -/
theorem image_kaluzaTail (n : ℕ) :
    kaluzaTail a n '' Set.Icc (0 : ℝ) 1 =
      Set.Icc (kaluzaCoeff a n) ((∑' i, kaluzaCoeff a i) - ∑ i ∈ range n, kaluzaCoeff a i) := by
  rw [← ha.kaluzaTail_zero, ← ha.kaluzaTail_one]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨ha.monotoneOn_kaluzaTail n (Set.left_mem_Icc.mpr zero_le_one) hx hx.1,
      ha.monotoneOn_kaluzaTail n hx (Set.right_mem_Icc.mpr zero_le_one) hx.2⟩
  · exact intermediate_value_Icc zero_le_one (ha.continuousOn_kaluzaTail n)

end IsDecreasingLogConvex

end Real
