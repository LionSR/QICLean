/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CappedCycles

/-!
# Uniform bounds with the correct fixed-size exponent

The sharp odd correction to the reciprocal is at most
`h^k-1` where `h=1+1/p`. In particular the relative difference
between the simple bound and the exact coefficient is at most `1/p`.
-/

@[expose] public section

namespace Real

variable {p k m : ℕ}

/-- Inverse exponential base for the gap on a fixed ring. -/
noncomputable def cycleRatio (p : ℕ) : ℝ := 1 + 1 / (p : ℝ)

theorem cycleRatio_ge_one (p : ℕ) : 1 ≤ cycleRatio p := le_add_of_nonneg_right (by positivity)

theorem cycleRatio_gt_one (hp : 0 < p) : 1 < cycleRatio p := lt_add_of_pos_right _ (by positivity)

theorem cycleRatio_pos (p : ℕ) : 0 < cycleRatio p := zero_lt_one.trans_le (cycleRatio_ge_one _)

/-- Denominator in the power-mean estimate. -/
noncomputable def cycleDenom (p k : ℕ) : ℝ := p * (1 + cycleRatio p ^ k)

theorem cycleDenom_pos (hp : 0 < p) (k : ℕ) : 0 < cycleDenom p k := by
  have := cycleRatio_pos p
  unfold cycleDenom
  positivity

theorem cycleExcess_eq (p k : ℕ) : cycleExcess p k = 1 / cycleDenom p k := rfl

private theorem odd_bound (hm : 0 < m) (hk : 0 < k) :
    1 / (cycleDenom (2 * m + 1) k + (cycleRatio (2 * m + 1) ^ k - 1)) ≤
      cycleLoss (2 * m + 1) k := by
  obtain ⟨q⟩ := exists_oddSlopes hm hk
  let h := cycleRatio (2 * m + 1)
  have hh : 1 ≤ h := cycleRatio_ge_one _
  have ht : (m + 1 : ℝ) * h + m * h = 2 * m + 2 := by
    unfold h cycleRatio
    push_cast
    field_simp
    ring
  have hb := (q.calibrate (zero_le_one.trans hh) (zero_le_one.trans hh) ht).2
  rw [max_eq_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (sub_nonneg.mpr (one_le_pow₀ hh)))] at hb
  rw [cycleLoss_odd hm hk q]
  refine one_div_le_one_div_of_le (mul_pos zero_lt_two q.matched_pos) ?_
  unfold cycleDenom OddSlopes.matched
  change _ ≤ (((2 * m + 1 : ℕ) : ℝ) * (1 + h ^ k) + (h ^ k - 1))
  push_cast
  linarith only [hb]

/-- The cost of imbalance is no larger than one excess jump. -/
theorem cycleLoss_lower (hp : 2 ≤ p) (hk : 0 < k) :
    1 / (cycleDenom p k + (cycleRatio p ^ k - 1)) ≤ cycleLoss p k := by
  let m := p / 2
  have hm : 0 < m := by unfold m; omega
  by_cases he : p = 2 * m + 1
  · rw [he]
    exact odd_bound hm hk
  rw [show p = 2 * m by unfold m at *; omega, cycleLoss_even hm hk, cycleExcess_eq]
  exact one_div_le_one_div_of_le (cycleDenom_pos (by omega) _)
    (le_add_of_nonneg_right (sub_nonneg.mpr (one_le_pow₀ (cycleRatio_ge_one _))))

theorem cycleLoss_sandwich (hp : 2 ≤ p) (hk : 0 < k) :
    1 / ((p + 1 : ℝ) * (1 + cycleRatio p ^ k)) ≤ cycleLoss p k ∧
    cycleLoss p k ≤ 1 / (p * (1 + cycleRatio p ^ k)) := by
  have hd := cycleDenom_pos (by omega : 0 < p) k
  have hh : 0 ≤ cycleRatio p ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (cycleRatio_ge_one _))
  refine ⟨le_trans ?_ (cycleLoss_lower hp hk), cycleLoss_le p k⟩
  refine one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg hd hh) ?_
  unfold cycleDenom
  linarith

end Real
