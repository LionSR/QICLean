/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.Kaluza
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith

/-!
# Total mass of the reciprocal coefficients

The finite triangular convolution shows that the mass is exactly one
whenever the original series diverges at one. A convergent original
series leaves precisely the reciprocal of its sum.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Real

namespace IsDecreasingLogConvex

variable {a : ℕ → ℝ} (ha : IsDecreasingLogConvex a)
include ha

/-- Finite renewal identity obtained by summing the triangular recursion. -/
theorem kaluza_partial_convolution (n : ℕ) :
    ∑ k ∈ range n, a (k + 1) =
      ∑ i ∈ range n, kaluzaCoeff a i * ∑ j ∈ range (n - i), a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, ← ha.kaluza_convolution n, sum_range_succ _ n,
      sum_range_succ (fun i => kaluzaCoeff a i * ∑ j ∈ range (n + 1 - i), a j) n,
      ← add_assoc, ← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show n + 1 - i = n - i + 1 by omega, sum_range_succ, mul_add]
    · simp

/-- If the correction has mass strictly below one then all partial
sums of the original sequence satisfy the same finite upper bound. -/
theorem summable_of_kaluza_tsum_lt_one (h : ∑' i, kaluzaCoeff a i < 1) : Summable a := by
  refine summable_of_sum_range_le (c := 1 / (1 - ∑' i, kaluzaCoeff a i))
    (fun i => (ha.pos i).le) fun n => ?_
  have hnn : 0 ≤ ∑ i ∈ range n, a i := sum_nonneg fun i _ => (ha.pos i).le
  have hpart : ∑ i ∈ range n, kaluzaCoeff a i ≤ ∑' i, kaluzaCoeff a i :=
    ha.summable_kaluza.sum_le_tsum _ fun i _ => ha.kaluza_nonneg i
  have hs : ∑ i ∈ range (n + 1), a i ≤
      (∑' i, kaluzaCoeff a i) * (∑ i ∈ range n, a i) + 1 := by
    rw [sum_range_succ', ha.initial, ha.kaluza_partial_convolution]
    refine add_le_add_left ?_ _
    apply le_trans _ (mul_le_mul_of_nonneg_right hpart hnn)
    rw [sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ha.kaluza_nonneg i)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
      fun j _ _ => (ha.pos j).le
  rw [sum_range_succ] at hs
  rw [le_div_iff₀ (sub_pos.mpr h)]
  linarith only [hs, ha.pos n]

/-- A divergent original series gives total mass one. -/
theorem kaluza_tsum_eq_one (h : ¬ Summable a) : ∑' i, kaluzaCoeff a i = 1 :=
  ha.kaluza_tsum_le_one.eq_of_not_lt fun ht => h (ha.summable_of_kaluza_tsum_lt_one ht)

/-- The endpoint reciprocal identity when the original sum is finite. -/
theorem one_sub_kaluza_tsum (h : Summable a) :
    1 - ∑' i, kaluzaCoeff a i = (∑' i, a i)⁻¹ := by
  have ht := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha.summable_kaluza.norm h.norm
  simp only [ha.kaluza_convolution] at ht
  have hs := h.tsum_eq_zero_add
  rw [ha.initial] at hs
  apply eq_inv_of_mul_eq_one_left
  rw [sub_mul, one_mul, ht]
  linarith only [hs]

end IsDecreasingLogConvex

end Real
