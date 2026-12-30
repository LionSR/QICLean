/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.FixedCycle

/-!
# Strict ordering beyond the critical region

The tangent to the power-mean denominator pays for the entire
odd correction outside a linear window of lengths. This makes
the longest available ring optimal at high orders and the shortest
available ring optimal at sufficiently large girth.
-/

@[expose] public section

namespace Real

variable {p j k n : ℕ}

private theorem compare_loss (hp : 2 ≤ p) (hj : 2 ≤ j)
    (hs : cycleRatio p ^ (n + 1) - 1 < (j - (p : ℝ)) * cycleSlope n p) :
    cycleExcess j (n + 1) < cycleLoss p (n + 1) := by
  have h₀ : 0 < p := by omega
  have ht := cycleDenom_tangent h₀ (by omega : 0 < j) n
  refine lt_of_lt_of_le ?_ (cycleLoss_lower hp (Nat.succ_pos n))
  exact one_div_lt_one_div_of_lt (add_pos_of_pos_of_nonneg (cycleDenom_pos h₀ _)
    (sub_nonneg.mpr (one_le_pow₀ (cycleRatio_ge_one p))))
    ((add_lt_add_right hs _).trans_le ht)

/-- Beyond twice the half-length plus two, every shorter ring has
strictly smaller loss, even with its mean-length upper bound. -/
theorem shorter_cycle_lt (hj : 2 ≤ j) (hp : j < p) (hk : 2 * p + 2 < k) :
    cycleExcess j k < cycleLoss p k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h : cycleRatio p < n / (p : ℝ) - 1 := by
    rw [cycleRatio, lt_sub_iff_add_lt, lt_div_iff₀ hp']
    field_simp
    linarith only [show 2 * (p : ℝ) + 1 < n by exact_mod_cast (show 2 * p + 1 < n by omega)]
  have hh : cycleRatio p ^ (n + 1) - 1 < -cycleSlope n p := by
    have h₁ := mul_lt_mul_of_pos_right h (pow_pos (cycleRatio_pos p) n)
    rw [pow_succ]
    change _ < -(1 + (1 - n / (p : ℝ)) * cycleRatio p ^ n)
    linarith only [h₁]
  have hs : 0 < -cycleSlope n p :=
    lt_of_le_of_lt (sub_nonneg.mpr (one_le_pow₀ (cycleRatio_ge_one _))) hh
  have hd : 1 ≤ (p : ℝ) - j := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast hp
  refine compare_loss (by omega) hj (hh.trans_le ?_)
  rw [show (j - (p : ℝ)) * cycleSlope n p = (p - (j : ℝ)) * (-cycleSlope n p) by ring]
  exact le_mul_of_one_le_left hs.le hd

private theorem slope_pow_bound (hp : 2 ≤ p) (hk : 3 * (n + 1) ≤ 2 * p) :
    (n + 1 : ℝ) / p * cycleRatio p ^ n < 2 := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h₁ : (n + 1 : ℝ) / p ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hp' (by norm_num)]
    linarith only [show 3 * (n + 1 : ℝ) ≤ 2 * p by exact_mod_cast hk]
  have h₂ : 1 / 3 < 1 + (n : ℝ) * ((cycleRatio p)⁻¹ - 1) := by
    have he : (cycleRatio p)⁻¹ - 1 = -(1 / ((p : ℝ) + 1)) := by
      unfold cycleRatio
      field_simp
      ring
    rw [he]
    field_simp
    linarith only [show 3 * (n + 1 : ℝ) ≤ 2 * p by exact_mod_cast hk]
  have h₃ := h₂.trans_le (one_add_mul_le_pow (by linarith [inv_pos.mpr (cycleRatio_pos p)]) n)
  rw [add_sub_cancel, inv_pow, ← one_div] at h₃
  have h₄ := (one_div_lt_one_div (by norm_num : (0 : ℝ) < 3)
    (pow_pos (cycleRatio_pos p) n)).mp h₃
  exact (mul_le_mul_of_nonneg_right h₁ (pow_pos (cycleRatio_pos p) n).le).trans_lt
    (by linarith only [h₄])

/-- If the shortest allowed half-length is at least three halves
of the order, no longer ring can match its excess. -/
theorem longer_cycle_lt (hp : 2 ≤ p) (hj : p < j) (hk : 0 < k) (hs : 3 * k ≤ 2 * p) :
    cycleExcess j k < cycleLoss p k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have ht := slope_pow_bound hp hs
  have hh : cycleRatio p ^ (n + 1) - 1 < cycleSlope n p := by
    rw [pow_succ]
    unfold cycleSlope cycleRatio at *
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]
  have h₀ : 0 < cycleSlope n p :=
    lt_of_le_of_lt (sub_nonneg.mpr (one_le_pow₀ (cycleRatio_ge_one _))) hh
  have hd : 1 ≤ (j : ℝ) - p := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast hj
  exact compare_loss hp (by omega) (hh.trans_le (le_mul_of_one_le_left h₀.le hd))

end Real
