/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity

/-!
# A regularized base for the low-density count

Multiplying the local dimension by the fixed integer `⌈e^100⌉` gives a base of
the natural count whose logarithm is at least `100` and exceeds the logarithm of
the local dimension by at most `101`. This scalar estimate supports ALVV,
arXiv:1602.08828v2, Proposition `prop:albootstrap-ld`, lines 1107–1128, with the
fixed bandwidth of Assumption (LD), lines 281–284.
-/

@[expose] public section

namespace Real

/-- Multiplying the local dimension by one fixed integer gives the count
regularity used in the dyadic argument, with only an additive constant
in its logarithm. Auxiliary to ALVV, arXiv:1602.08828v2,
Proposition `prop:albootstrap-ld`, lines 1112–1128. -/
theorem regularized_filter_count_base_bounds (q : ℕ) (hq : 2 ≤ q) :
    let M : ℕ := ⌈exp 100⌉₊
    let m := q * M
    q ≤ m ∧ 2 ≤ m ∧ 100 ≤ log (m : ℝ) ∧
      log (m : ℝ) ≤ log (q : ℝ) + 101 := by
  intro M m
  have hexp : 0 < exp (100 : ℝ) := exp_pos _
  have hexp1 : 1 ≤ exp (100 : ℝ) := by
    simpa only [exp_zero] using exp_le_exp.mpr (by norm_num : (0 : ℝ) ≤ 100)
  have hMlow : exp (100 : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
  have hM1R : (1 : ℝ) ≤ M := hexp1.trans hMlow
  have hM1 : 1 ≤ M := by exact_mod_cast hM1R
  have hMpos : (0 : ℝ) < M := zero_lt_one.trans_le hM1R
  have hMup : (M : ℝ) ≤ 2 * exp (100 : ℝ) :=
    (Nat.ceil_lt_add_one hexp.le).le.trans (by linarith only [hexp1])
  have hqm : q ≤ m := by
    simpa only [mul_one] using Nat.mul_le_mul_left q hM1
  have hm : 2 ≤ m := hq.trans hqm
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) hq)
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  have hlogq : 0 ≤ log (q : ℝ) := log_nonneg hq1
  have hlogM : 100 ≤ log (M : ℝ) := by
    simpa only [log_exp] using log_le_log hexp hMlow
  have hlogMup : log (M : ℝ) ≤ 101 := by
    have hlog2 : log (2 : ℝ) ≤ 1 := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
        log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    calc
      log (M : ℝ) ≤ log (2 * exp (100 : ℝ)) := log_le_log hMpos hMup
      _ = log 2 + 100 := by rw [log_mul (by norm_num) hexp.ne', log_exp]
      _ ≤ 101 := by linarith only [hlog2]
  have hlogm : log (m : ℝ) = log (q : ℝ) + log (M : ℝ) := by
    simp only [m, Nat.cast_mul, log_mul hqpos.ne' hMpos.ne']
  refine ⟨hqm, hm, ?_, ?_⟩
  · rw [hlogm]
    linarith only [hlogq, hlogM]
  · rw [hlogm]
    linarith only [hlogMup]

end Real
