/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.RelativeLogBounds
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform geometric precision by dyadic range reduction

The integer exponent can be certified by comparing against two
consecutive powers of two. The remaining expression uses only
rational operations, including at powers of two.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Real

variable {x : ℝ}

/-- An exponent for the dyadic reduction of `x ≥ 1`. -/
noncomputable def dyadicExponent (x : ℝ) : ℕ :=
  if hx : 1 ≤ x then (exists_nat_pow_near hx one_lt_two).choose else 0

/-- The defining comparisons for the exponent. -/
theorem dyadicExponent_spec (hx : 1 ≤ x) :
    (2 : ℝ) ^ dyadicExponent x ≤ x ∧ x < 2 ^ (dyadicExponent x + 1) := by
  rw [dyadicExponent, dite_eq_left hx]
  exact (exists_nat_pow_near hx one_lt_two).choose_spec

/-- Certify the integer exponent without taking logarithms. -/
theorem dyadicExponent_eq {m : ℕ} (hl : (2 : ℝ) ^ m ≤ x) (hu : x < 2 ^ (m + 1)) :
    dyadicExponent x = m := by
  obtain ⟨ha, hb⟩ := dyadicExponent_spec ((one_le_pow₀ one_le_two).trans hl)
  have hd := (pow_lt_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).mp (ha.trans_lt hu)
  have he := (pow_lt_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).mp (hl.trans_lt hb)
  omega

/-- Guaranteed fraction of the logarithm kept by the finite lower bound. -/
noncomputable def logPrecision (n : ℕ) : ℝ := 1 - (1 / 9 : ℝ) ^ (n + 1)

/-- All finite orders have strictly positive precision below one. -/
theorem logPrecision_mem (n : ℕ) : logPrecision n ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)), sub_lt_self _ (by positivity)⟩

/-- The uniform precision tends to one. -/
theorem tendsto_logPrecision : Tendsto logPrecision atTop (𝓝 1) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 9 by norm_num) (by norm_num)).mul_const (1 / 9)
  unfold logPrecision
  simpa only [pow_succ, zero_mul, sub_zero] using ht.const_sub 1

/-- Lower approximation to `log x`, using one precomputable constant and one
argument reduced to the interval `[1/2,1]`. -/
noncomputable def dyadicLogApprox (n : ℕ) (x : ℝ) : ℝ :=
  (dyadicExponent x : ℝ) * negLogApprox n (1 / 2) +
    negLogApprox n (2 ^ dyadicExponent x / x)

/-- The error bound holds uniformly over the unbounded ray starting at one. -/
theorem dyadicLogApprox_bounds (hx : 1 ≤ x) (n : ℕ) :
    dyadicLogApprox n x ∈ Set.Icc (logPrecision n * log x) (log x) := by
  let m := dyadicExponent x
  have hx₀ := zero_lt_one.trans_le hx
  obtain ⟨hl, hu⟩ := dyadicExponent_spec hx
  have hw : (2 : ℝ) ^ m / x ∈ Set.Icc (1 / 2) 1 := by
    rw [pow_succ] at hu
    exact ⟨(le_div_iff₀ hx₀).mpr (by dsimp [m]; linarith), (div_le_one hx₀).mpr hl⟩
  have he : log x = (m : ℝ) * (-log (1 / 2)) + (-log (2 ^ m / x)) := by
    rw [one_div, log_inv, log_div (by positivity) hx₀.ne', log_pow]
    ring
  have hb := negLogApprox_half_bounds (show (1 / 2 : ℝ) ∈ Set.Icc (1 / 2) 1 from
    ⟨le_rfl, by norm_num⟩) n
  have hq := negLogApprox_half_bounds hw n
  rw [he, mul_add, mul_left_comm _ (m : ℝ)]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg m)) hq.1,
    add_le_add (mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg m)) hq.2⟩

/-- Strict positivity for `x > 1` at all orders. -/
theorem dyadicLogApprox_pos (hx : 1 < x) (n : ℕ) : 0 < dyadicLogApprox n x :=
  (mul_pos (logPrecision_mem n).1 (log_pos hx)).trans_le (dyadicLogApprox_bounds hx.le n).1

end Real
