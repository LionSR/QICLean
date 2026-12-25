/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import QICLean.Init.EmptyIndex

/-!
# Probability vectors with four entries and integer Shannon entropy

If the Shannon entropy in bits of a probability vector with four entries is an integer, then the
vector is uniform or the sum of the squares of its entries is at least `1 / 2`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace StringNet

/-- The Shannon entropy in bits. -/
noncomputable def entropyBits {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  (∑ a, Real.negMulLog (p a)) / Real.log 2

/-- The logarithm of the sum of the squares is at least the negative entropy. -/
theorem sum_mul_log_le_log_sum_sq {n : ℕ} {p : Fin n → ℝ} (h0 : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) :
    ∑ a, p a * Real.log (p a) ≤ Real.log (∑ a, p a ^ 2) := by
  set C := ∑ a, p a ^ 2 with hC
  have hpos : 0 < C := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ ↦ sq_nonneg _) fun h ↦ ?_
    have h2 : ∀ a, p a = 0 := fun a ↦
      pow_eq_zero_iff two_ne_zero |>.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun a _ ↦ sq_nonneg (p a)).mp h.symm a (Finset.mem_univ a))
    simp [h2] at h1
  have h2 (a : Fin n) : p a * Real.log (p a) ≤ p a ^ 2 / C - p a + p a * Real.log C := by
    rcases (h0 a).eq_or_lt with h | h
    · simp [← h]
    · have h3 := Real.log_le_sub_one_of_pos (div_pos h hpos)
      rw [Real.log_div h.ne' hpos.ne'] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 h.le
      calc p a * Real.log (p a) = p a * (Real.log (p a) - Real.log C) + p a * Real.log C := by ring
        _ ≤ p a * (p a / C - 1) + p a * Real.log C := by gcongr
        _ = _ := by ring
  refine (Finset.sum_le_sum fun a _ ↦ h2 a).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, h1, ← hC,
    div_self hpos.ne']
  ring

/-- If the entropy of a probability vector with four entries is an integer number of bits, then the
vector is uniform or the sum of its squares is at least `1 / 2`. -/
theorem uniform_or_half_le_sum_sq {p : Fin 4 → ℝ} (h0 : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) {k : ℕ}
    (hk : entropyBits p = k) : (∀ a, p a = 1 / 4) ∨ 1 / 2 ≤ ∑ a, p a ^ 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hH : ∑ a, p a * Real.log (p a) = -(k * Real.log 2) := by
    rw [entropyBits, div_eq_iff hlog.ne'] at hk
    rw [← hk, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Real.negMulLog]; ring
  rcases le_or_gt k 1 with hk1 | hk1
  · right
    have h2 := sum_mul_log_le_log_sum_sq h0 h1
    have hk1' : (k : ℝ) ≤ 1 := by exact_mod_cast hk1
    have h3 : Real.log (1 / 2) ≤ Real.log (∑ a, p a ^ 2) := by
      rw [one_div, Real.log_inv]
      nlinarith
    by_contra! h4
    have hpos : 0 < ∑ a, p a ^ 2 := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ ↦ sq_nonneg _) fun h ↦ ?_
      have h5 : ∀ a, p a = 0 := fun a ↦
        pow_eq_zero_iff two_ne_zero |>.mp ((Finset.sum_eq_zero_iff_of_nonneg
          fun a _ ↦ sq_nonneg (p a)).mp h.symm a (Finset.mem_univ a))
      simp [h5] at h1
    exact absurd (Real.log_lt_log hpos h4) (not_lt.mpr h3)
  · left
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk1
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    -- `p log (4 p) ≥ p - 1/4`, with equality only at `1/4`
    have h2 (a : Fin 4) : 0 ≤ p a * Real.log (p a) + p a * Real.log 4 - p a + 1 / 4 ∧
        (p a * Real.log (p a) + p a * Real.log 4 - p a + 1 / 4 = 0 → p a = 1 / 4) := by
      rcases (h0 a).eq_or_lt with h | h
      · rw [← h]
        norm_num
      · have hx : 0 < (4 * p a)⁻¹ := by positivity
        have he : Real.log (4 * p a)⁻¹ = -Real.log 4 - Real.log (p a) := by
          rw [Real.log_inv, Real.log_mul (by norm_num) h.ne']
          ring
        have h5 : p a * ((4 * p a)⁻¹ - 1) = 1 / 4 - p a := by
          field_simp
        constructor
        · have h3 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) h.le
          rw [he, h5] at h3
          linarith
        · intro h4
          by_contra hne
          have h6 : (4 * p a)⁻¹ ≠ 1 := fun h7 ↦ hne (by
            rw [inv_eq_one] at h7
            linarith)
          have h3 := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hx h6) h
          rw [he, h5] at h3
          linarith
    have h3 : ∑ a, (p a * Real.log (p a) + p a * Real.log 4 - p a + 1 / 4) ≤ 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        h1, hH, hlog4]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith
    intro a
    exact (h2 a).2 ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ (h2 a).1).mp
      (le_antisymm h3 (Finset.sum_nonneg fun a _ ↦ (h2 a).1)) a (Finset.mem_univ a))

end StringNet
