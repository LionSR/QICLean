/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.FixedCycle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A trial pair with fixed ratio

When the kth power of the ratio of the trial heights is (m+1)/m,
the two excess powers differ by exactly one. Normalizing by the
mean height thus makes the error exponentially small.
-/

@[expose] public section

namespace Real

variable {k m : ℕ}

/-- Ratio of the mean height to the smaller trial height. -/
noncomputable def slopeMean (m k : ℕ) : ℝ :=
  1 + m / (2 * (m : ℝ) + 1) * (exp (log (cycleRatio m) / k) - 1)

theorem slopeMean_pos (m k : ℕ) : 0 < slopeMean m k := by
  have hl := log_nonneg (cycleRatio_ge_one m)
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity)
    (sub_nonneg.mpr (one_le_exp (by positivity))))

private theorem trial_heights (hm : 0 < m) (hk : 0 < k) :
    let h := cycleRatio (2 * m + 1)
    let z := slopeMean m k
    ∃ v : ℝ, 0 ≤ v ∧
      (m + 1 : ℝ) * (h / z) + m * v = 2 * m + 2 ∧
      m * v ^ k = (m + 1 : ℝ) * (h / z) ^ k := by
  intro h z
  let r := exp (log (cycleRatio m) / k)
  have hr : 0 < r := exp_pos _
  have hh : 0 < h := cycleRatio_pos _
  have hz : 0 < z := slopeMean_pos _ _
  refine ⟨h / z * r, by positivity, ?_, ?_⟩
  · have he : (m + 1 : ℝ) + m * r = (2 * m + 1) * z := by
      change _ = (2 * m + 1 : ℝ) * (1 + m / (2 * (m : ℝ) + 1) * (r - 1))
      field_simp
      ring
    calc
      _ = ((m + 1 : ℝ) + m * r) * (h / z) := by ring
      _ = (2 * m + 1 : ℝ) * h := by rw [he, mul_assoc, mul_div_cancel₀ _ hz.ne']
      _ = _ := by unfold h cycleRatio; push_cast; field_simp; ring
  have hs : (m : ℝ) * r ^ k = m + 1 := by
    unfold r
    rw [← exp_natCast_mul, mul_div_cancel₀ _ (by positivity : (k : ℝ) ≠ 0),
      exp_log (cycleRatio_pos _), cycleRatio, mul_add, mul_one, mul_div_cancel₀ _ (by positivity)]
  rw [mul_pow, mul_comm ((h / z) ^ k), ← mul_assoc, hs]

/-- The normalized matching value lies in an interval of width
exactly `1/h^k`. -/
theorem OddSlopes.scaled_matched (q : OddSlopes m k) (hm : 0 < m) (hk : 0 < k) :
    let h := cycleRatio (2 * m + 1)
    let z := slopeMean m k
    (m + 1 : ℝ) / z ^ k + m / h ^ k ≤ q.matched / h ^ k ∧
      q.matched / h ^ k ≤ (m + 1 : ℝ) / z ^ k + (m + 1 : ℝ) / h ^ k := by
  intro h z
  have hh : 0 < h := cycleRatio_pos _
  have hz : 0 < z := slopeMean_pos _ _
  obtain ⟨v, hv, ht, he⟩ := trial_heights hm hk
  change (m : ℝ) * v ^ k = (m + 1 : ℝ) * (h / z) ^ k at he
  obtain ⟨hl, hr⟩ := q.calibrate (by positivity : 0 ≤ h / z) hv ht
  have hx : (m + 1 : ℝ) * ((h / z) ^ k - 1) ≤ m * (v ^ k - 1) := by linarith only [he]
  rw [min_eq_left hx] at hl
  rw [max_eq_right hx] at hr
  have hf : ((m + 1 : ℝ) / z ^ k) * h ^ k = (m + 1 : ℝ) * (h / z) ^ k := by
    rw [div_pow]
    ring
  unfold matched
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> rw [add_mul, hf, div_mul_cancel₀ _ (by positivity)] <;>
    linarith only [he, hl, hr]

end Real
