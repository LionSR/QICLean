/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Taylor bounds for the entropy function at one

A geometric expansion of the resolvent is a finite identity even
outside its disk of convergence. The integral remainder has a fixed
sign after extracting the first missing power. Its uniform bound is
attained at eigenvalue zero.
-/

@[expose] public section

namespace Real

open Set Finset MeasureTheory

/-- The polynomial of degree `k+1` for `η(1+x) = -(1+x) log(1+x)`. -/
noncomputable def entropyTaylor (k : ℕ) (x : ℝ) : ℝ :=
  -x - ∑ i ∈ range k, (-x) ^ (i + 2) / ((i + 1 : ℝ) * (i + 2))

private theorem entropyTaylor_succ (k : ℕ) (x : ℝ) :
    entropyTaylor (k + 1) x = entropyTaylor k x - (-x) ^ (k + 2) /
      ((k + 1 : ℝ) * (k + 2)) := by
  rw [entropyTaylor, sum_range_succ, entropyTaylor, sub_add_eq_sub_sub]

private noncomputable def remainder (k : ℕ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 - s) * s ^ k / (1 + s * x)

private theorem denom_pos {x s : ℝ} (hx : -1 < x) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < 1 + s * x := by
  rcases hs.1.eq_or_lt with h | h
  · simp [← h]
  nlinarith [hs.2, mul_pos h (show 0 < 1 + x by linarith)]

private theorem integrable_remainder {x : ℝ} (hx : -1 < x) (k : ℕ) :
    IntervalIntegrable (fun s : ℝ ↦ (1 - s) * s ^ k / (1 + s * x)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hs ↦ (denom_pos hx hs).ne'

private theorem remainder_mem {x : ℝ} (hx : -1 < x) (k : ℕ) :
    remainder k x ∈ Icc 0 (1 / (k + 1 : ℝ)) := by
  constructor
  · refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (pow_nonneg hs.1 _))
      (denom_pos hx hs).le
  calc
    remainder k x ≤ ∫ s in (0 : ℝ)..1, s ^ k := by
      refine intervalIntegral.integral_mono_on zero_le_one (integrable_remainder hx k)
        ((continuous_id.pow k).intervalIntegrable _ _) fun s hs ↦ ?_
      rw [div_le_iff₀ (denom_pos hx hs), mul_comm (1 - s)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [hs.1]) (pow_nonneg hs.1 _)
    _ = _ := by simp [integral_pow]

private theorem remainder_succ {x : ℝ} (hx : -1 < x) (k : ℕ) :
    remainder k x + x * remainder (k + 1) x = 1 / ((k + 1 : ℝ) * (k + 2)) := by
  rw [remainder, remainder, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (integrable_remainder hx _)
      ((integrable_remainder hx _).const_mul _)]
  calc
    _ = ∫ s in (0 : ℝ)..1, s ^ k - s ^ (k + 1) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hn := (denom_pos hx hs).ne'
      field_simp
      ring
    _ = _ := by
      have hc (i : ℕ) : Continuous (fun s : ℝ ↦ s ^ i) := by fun_prop
      rw [intervalIntegral.integral_sub ((hc k).intervalIntegrable _ _)
        ((hc (k + 1)).intervalIntegrable _ _), integral_pow, integral_pow]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

private theorem negMulLog_remainder {x : ℝ} (hx : -1 < x) (k : ℕ) :
    negMulLog (1 + x) = entropyTaylor k x - (-x) ^ (k + 2) * remainder k x := by
  induction k with
  | zero =>
    have hd (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun t : ℝ ↦ (1 + x) * log (1 + t * x) - t * x)
          (x ^ 2 * ((1 - s) * s ^ 0 / (1 + s * x))) s := by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hn := (denom_pos hx hs).ne'
      have h := (hasDerivAt_id' s).mul_const x
      refine (((h.const_add 1).log hn).const_mul (1 + x) |>.fun_sub h).congr_deriv ?_
      change (1 + x) * (1 * x / (1 + s * x)) - 1 * x = _
      rw [← mul_div_assoc, ← mul_div_assoc, eq_div_iff hn, sub_mul, div_mul_cancel₀ _ hn]
      ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((integrable_remainder hx 0).const_mul _)
    rw [intervalIntegral.integral_const_mul] at h
    simp only [zero_mul, one_mul, add_zero, log_one, mul_zero, sub_zero] at h
    rw [negMulLog_eq_neg]
    simp only [entropyTaylor, sum_range_zero, sub_zero, remainder]
    linarith
  | succ k ih =>
    have h := remainder_succ hx k
    rw [ih, entropyTaylor_succ, div_eq_mul_one_div _ ((k + 1 : ℝ) * (k + 2)), ← h,
      show k + 1 + 2 = k + 2 + 1 by omega, pow_succ _ (k + 2)]
    ring

/-- Sharpness at the singular endpoint. -/
theorem entropyTaylor_neg_one (k : ℕ) : entropyTaylor k (-1) = 1 / (k + 1 : ℝ) := by
  induction k with
  | zero => simp [entropyTaylor]
  | succ k ih =>
    rw [entropyTaylor_succ, ih]
    simp only [neg_neg, one_pow, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- The first omitted power times a nonnegative coefficient gives
the exact error on the whole positive half-line. -/
theorem negMulLog_eq_entropyTaylor_sub {x : ℝ} (hx : 0 ≤ 1 + x) (k : ℕ) :
    ∃ r ∈ Icc (0 : ℝ) (1 / (k + 1 : ℝ)),
      negMulLog (1 + x) = entropyTaylor k x - (-x) ^ (k + 2) * r := by
  rcases (show -1 ≤ x by linarith).eq_or_lt with he | he
  · refine ⟨_, ⟨by positivity, le_rfl⟩, ?_⟩
    simp [← he, entropyTaylor_neg_one]
  exact ⟨_, remainder_mem he k, negMulLog_remainder he k⟩

/-- The optimal uniform coefficient `1/(k+1)` includes a zero eigenvalue. -/
theorem abs_negMulLog_sub_entropyTaylor_le {x : ℝ} (hx : 0 ≤ 1 + x) (k : ℕ) :
    |negMulLog (1 + x) - entropyTaylor k x| ≤ |x| ^ (k + 2) / (k + 1 : ℝ) := by
  obtain ⟨r, hr, h⟩ := negMulLog_eq_entropyTaylor_sub hx k
  rw [h, sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, abs_pow, abs_neg,
    abs_of_nonneg hr.1, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hr.2 (by positivity)

end Real
