/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Kaluza's sign criterion and a finite mass bound

For a normalized, positive, decreasing log-convex sequence `a` the
coefficients of the reciprocal series are nonpositive after the
constant term. Their absolute values have total mass at most one.
The proof uses the recurrence directly and needs no analytic inversion.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Real

/-- Positive decreasing log-convex data starting at one. The last
condition compares the ratios of consecutive terms without dividing. -/
structure IsDecreasingLogConvex (a : ℕ → ℝ) : Prop where
  /-- Unit constant term. -/
  initial : a 0 = 1
  /-- All denominators in the ratio test are positive. -/
  pos : ∀ i, 0 < a i
  /-- The coefficients do not increase. -/
  antitone : Antitone a
  /-- Successive ratios do not decrease. -/
  ratio : ∀ {i j}, i ≤ j → a (i + 1) * a j ≤ a i * a (j + 1)

/-- Negatives of the nonconstant reciprocal coefficients, starting at
the coefficient of degree one. -/
noncomputable def kaluzaCoeff (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  a (n + 1) - ∑ i ∈ range n, (if _h : i < n then kaluzaCoeff a i else 0) * a (n - i)
termination_by n

variable {a : ℕ → ℝ}

/-- Triangular recurrence without the termination guard. -/
theorem kaluzaCoeff_eq (a : ℕ → ℝ) (n : ℕ) :
    kaluzaCoeff a n = a (n + 1) - ∑ i ∈ range n, kaluzaCoeff a i * a (n - i) := by
  rw [kaluzaCoeff]
  congr 1
  exact sum_congr rfl fun i hi => by rw [dite_eq_left (mem_range.mp hi)]

/-- The reciprocal recurrence in convolution form. -/
theorem IsDecreasingLogConvex.kaluza_convolution (ha : IsDecreasingLogConvex a)
    (n : ℕ) :
    ∑ i ∈ range (n + 1), kaluzaCoeff a i * a (n - i) = a (n + 1) := by
  rw [sum_range_succ, Nat.sub_self, ha.initial, mul_one, kaluzaCoeff_eq a n, add_sub_cancel]

/-- Kaluza's sign criterion. -/
theorem IsDecreasingLogConvex.kaluza_nonneg (ha : IsDecreasingLogConvex a)
    (n : ℕ) : 0 ≤ kaluzaCoeff a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [kaluzaCoeff_eq, sub_nonneg]
    cases n with
    | zero => simpa using (ha.pos 1).le
    | succ n =>
      apply le_of_mul_le_mul_right _ (ha.pos (n + 1))
      rw [sum_mul]
      calc
        _ ≤ ∑ i ∈ range (n + 1),
            kaluzaCoeff a i * a (n - i) * a (n + 1 + 1) := by
          refine sum_le_sum fun i hi => ?_
          have hin := mem_range.mp hi
          rw [show n + 1 - i = n - i + 1 by omega, mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (ha.ratio (by omega)) (ih i hin)
        _ = _ := by rw [← sum_mul, ha.kaluza_convolution, mul_comm]

/-- Every partial sum of absolute reciprocal coefficients is at most one. -/
theorem IsDecreasingLogConvex.kaluza_sum_le_one (ha : IsDecreasingLogConvex a)
    (n : ℕ) : ∑ i ∈ range n, kaluzaCoeff a i ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    apply le_of_mul_le_mul_right _ (ha.pos (n + 1))
    rw [one_mul, sum_mul]
    calc
      _ ≤ ∑ i ∈ range (n + 1), kaluzaCoeff a i * a (n - i) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha.antitone (by omega))
          (ha.kaluza_nonneg i)
      _ = _ := ha.kaluza_convolution n

/-- The absolute reciprocal coefficients are summable up to the endpoint. -/
theorem IsDecreasingLogConvex.summable_kaluza (ha : IsDecreasingLogConvex a) :
    Summable (kaluzaCoeff a) :=
  summable_of_sum_range_le ha.kaluza_nonneg ha.kaluza_sum_le_one

/-- Uniform mass bound for all terms together. -/
theorem IsDecreasingLogConvex.kaluza_tsum_le_one (ha : IsDecreasingLogConvex a) :
    ∑' i, kaluzaCoeff a i ≤ 1 :=
  Real.tsum_le_of_sum_range_le ha.kaluza_nonneg ha.kaluza_sum_le_one

end Real
