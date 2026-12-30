/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.EffectiveField

/-!
# Global bounds for a scaled polarization

The cubic correction in concavity of `tanh` couples the fourth and second
moments. Keeping this correction is what gives the sharp constant in
the global sixth-order bound on the entropy relaxation.
-/

@[expose] public section

namespace Real

variable {a t : ℝ}

/-- Nonnegativity on the positive half-line. -/
theorem tanh_nonneg (ht : 0 ≤ t) : 0 ≤ tanh t := by
  simpa using strictMono_tanh.monotone ht

private theorem subsolution {u : ℝ} (hu : u ^ 2 < 1) (ha : a ^ 2 ≤ 1) :
    (1 - u ^ 2) * (1 + (1 - a ^ 2) * u ^ 2) ≤
      1 - (a * (u + (1 - a ^ 2) * u ^ 3 / 3)) ^ 2 := by
  have hq := sub_nonneg.mpr ha
  have hh : a ^ 2 * (1 - a ^ 2) * u ^ 2 ≤ 1 :=
    (mul_le_of_le_one_left (sq_nonneg u)
      ((mul_le_of_le_one_left hq ha).trans (sub_le_self _ (sq_nonneg _)))).trans hu.le
  have hp : 0 ≤ 1 - 2 / 3 * a ^ 2 - a ^ 2 * (1 - a ^ 2) * u ^ 2 / 9 := by linarith
  apply sub_nonneg.mp
  convert mul_nonneg (mul_nonneg hq (show 0 ≤ u ^ 4 by positivity)) hp using 1
  ring

/-- Cubic strengthening of `a tanh t ≤ tanh (a t)`, uniform in `t ≥ 0`. -/
theorem mul_tanh_add_cube_le (ha : 0 ≤ a) (ha' : a ^ 2 ≤ 1) (ht : 0 ≤ t) :
    a * (tanh t + (1 - a ^ 2) * tanh t ^ 3 / 3) ≤ tanh (a * t) := by
  let r (s : ℝ) := a * (tanh s + (1 - a ^ 2) * tanh s ^ 3 / 3)
  have hr (s : ℝ) : r s ∈ Set.Ioo (-1) 1 := by
    have h : 0 < 1 - r s ^ 2 :=
      lt_of_lt_of_le (mul_pos (sub_pos.mpr (tanh_sq_lt_one s))
        (by have := sub_nonneg.mpr ha'; positivity)) (subsolution (tanh_sq_lt_one s) ha')
    constructor <;> nlinarith
  have hd (s : ℝ) : HasDerivAt r
      (a * ((1 - tanh s ^ 2) * (1 + (1 - a ^ 2) * tanh s ^ 2))) s := by
    convert ((hasDerivAt_tanh s).fun_add
      ((((hasDerivAt_tanh s).fun_pow 3).const_mul (1 - a ^ 2)).div_const 3)).const_mul a using 1
    ring
  have h : artanh (r t) ≤ a * t := by
    refine sub_nonneg.mp (nonneg_of_hasDerivAt_Icc (f := fun s ↦ a * s - artanh (r s)) ht
      (by simp [r]) (fun s ↦ ((hasDerivAt_id' s).const_mul a).fun_sub
        ((hasDerivAt_artanh (hr s)).comp s (hd s))) ?_)
    intro s _ _
    have hs : 0 < 1 - r s ^ 2 := by nlinarith [(hr s).1, (hr s).2]
    rw [mul_one, sub_nonneg, one_div, inv_mul_le_iff₀ hs, mul_comm _ a]
    exact mul_le_mul_of_nonneg_left (subsolution (tanh_sq_lt_one s) ha') ha
  simpa only [tanh_artanh (hr t)] using strictMono_tanh.monotone h

/-- The integral of the fourth power of the polarization from zero to `t`. -/
noncomputable def tanhFourthIntegral (t : ℝ) := t - tanh t - tanh t ^ 3 / 3

@[simp]
theorem tanhFourthIntegral_zero : tanhFourthIntegral 0 = 0 := by simp [tanhFourthIntegral]

/-- Derivative of the fourth moment. -/
theorem hasDerivAt_tanhFourthIntegral (t : ℝ) :
    HasDerivAt tanhFourthIntegral (tanh t ^ 4) t := by
  convert ((hasDerivAt_id' t).fun_sub (hasDerivAt_tanh t)).fun_sub
    (((hasDerivAt_tanh t).fun_pow 3).div_const 3) using 1
  · rfl
  ring

/-- A line from the origin under the concave polarization controls the integral. -/
theorem le_tanhFourthIntegral (ht : 0 ≤ t) : t * tanh t ^ 4 / 5 ≤ tanhFourthIntegral t := by
  have hc (s : ℝ) (hs : 0 ≤ s) : s * (1 - tanh s ^ 2) ≤ tanh s := by
    refine sub_nonneg.mp (nonneg_of_hasDerivAt_Icc
      (f := fun v ↦ tanh v - v * (1 - tanh v ^ 2)) hs (by simp)
      (fun v ↦ (hasDerivAt_tanh v).fun_sub ((hasDerivAt_id' v).fun_mul
        (((hasDerivAt_tanh v).fun_pow 2).const_sub 1))) ?_)
    intro v hv _
    convert mul_nonneg (mul_nonneg (show 0 ≤ 2 * v by positivity) (tanh_nonneg hv))
      (sub_nonneg.mpr (tanh_sq_lt_one v).le) using 1
    ring
  refine sub_nonneg.mp (nonneg_of_hasDerivAt_Icc
    (f := fun s ↦ tanhFourthIntegral s - s * tanh s ^ 4 / 5) ht (by simp)
    (fun s ↦ (hasDerivAt_tanhFourthIntegral s).fun_sub
      (((hasDerivAt_id' s).fun_mul ((hasDerivAt_tanh s).fun_pow 4)).div_const 5)) ?_)
  intro s hs _
  convert mul_nonneg (show 0 ≤ 4 * tanh s ^ 3 / 5 by have := tanh_nonneg hs; positivity)
    (sub_nonneg.mpr (hc s hs)) using 1
  ring

/-- A joint upper bound on the second and fourth integrated moments. -/
theorem sub_tanh_add_fourth_le (ht : 0 ≤ t) :
    t - tanh t + 2 / 3 * tanhFourthIntegral t ≤ t ^ 3 / 3 := by
  refine sub_nonneg.mp (nonneg_of_hasDerivAt_Icc
    (f := fun s ↦ s ^ 3 / 3 - (s - tanh s + 2 / 3 * tanhFourthIntegral s)) ht (by simp)
    (fun s ↦ (((hasDerivAt_id' s).fun_pow 3).div_const 3).fun_sub
      (((hasDerivAt_id' s).fun_sub (hasDerivAt_tanh s)).fun_add
        ((hasDerivAt_tanhFourthIntegral s).const_mul (2 / 3)))) ?_)
  intro s hs _
  have hu := tanh_nonneg hs
  have h : tanh s + tanh s ^ 3 / 3 ≤ s := by
    have := (show 0 ≤ s * tanh s ^ 4 / 5 by positivity).trans (le_tanhFourthIntegral hs)
    unfold tanhFourthIntegral at this
    linarith
  norm_num
  linarith [pow_le_pow_left₀ (by positivity) h 2, show 0 ≤ tanh s ^ 6 by positivity]

private theorem sq_tanh_scaled (ha : a ^ 2 ≤ 1) (ht : 0 ≤ t) :
    a ^ 2 * tanh t ^ 2 + 2 / 3 * a ^ 2 * (1 - a ^ 2) * tanh t ^ 4 ≤ tanh (a * t) ^ 2 := by
  have h := mul_tanh_add_cube_le (abs_nonneg a) (by rwa [sq_abs] : |a| ^ 2 ≤ 1) ht
  rw [sq_abs] at h
  have hu := tanh_nonneg ht
  have hq := sub_nonneg.mpr ha
  have hs := pow_le_pow_left₀ (by positivity) h 2
  have he : tanh (|a| * t) ^ 2 = tanh (a * t) ^ 2 := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, neg_mul, tanh_neg, neg_sq]
  rw [mul_pow, sq_abs, he] at hs
  linarith [show 0 ≤ a ^ 2 * (1 - a ^ 2) ^ 2 * tanh t ^ 6 by positivity]

/-- An upper bound for the change of polarization under rescaling, with
the correction from cubic concavity retained. -/
theorem scaled_tanh_gap_le (ha : a ^ 2 ≤ 1) (ht : 0 ≤ t) :
    a * (tanh (a * t) - a * tanh t) ≤
      a ^ 2 * (1 - a ^ 2) * (t - tanh t - 2 / 3 * a ^ 2 * tanhFourthIntegral t) := by
  refine sub_nonneg.mp (nonneg_of_hasDerivAt_Icc
    (f := fun s ↦ a ^ 2 * (1 - a ^ 2) * (s - tanh s - 2 / 3 * a ^ 2 * tanhFourthIntegral s) -
      a * (tanh (a * s) - a * tanh s)) ht (by simp)
    (fun s ↦ ((((hasDerivAt_id' s).fun_sub (hasDerivAt_tanh s)).fun_sub
      ((hasDerivAt_tanhFourthIntegral s).const_mul (2 / 3 * a ^ 2))).const_mul
        (a ^ 2 * (1 - a ^ 2))).fun_sub
          ((((hasDerivAt_tanh _).comp s ((hasDerivAt_id' s).const_mul a)).fun_sub
            ((hasDerivAt_tanh s).const_mul a)).const_mul a)) ?_)
  intro s hs _
  linarith [mul_le_mul_of_nonneg_left (sq_tanh_scaled ha hs) (sq_nonneg a)]

/-- Corresponding lower bound for the field shift, from the first two
terms of a geometric expansion of the derivative. -/
theorem le_scaled_effectiveField_gap (ha : a ^ 2 ≤ 1) (ht : 0 ≤ t) :
    a ^ 2 * (1 - a ^ 2) * (t - tanh t + a ^ 2 * tanhFourthIntegral t) ≤
      a * (a * t - effectiveField a t) := by
  refine sub_nonneg.mp (nonneg_of_hasDerivAt_Icc
    (f := fun s ↦ a * (a * s - effectiveField a s) -
      a ^ 2 * (1 - a ^ 2) * (s - tanh s + a ^ 2 * tanhFourthIntegral s)) ht (by simp)
    (fun s ↦ ((hasDerivAt_sub_effectiveField ha s).const_mul a).fun_sub
      ((((hasDerivAt_id' s).fun_sub (hasDerivAt_tanh s)).fun_add
        ((hasDerivAt_tanhFourthIntegral s).const_mul (a ^ 2))).const_mul
          (a ^ 2 * (1 - a ^ 2)))) ?_)
  intro s _ _
  have hp : 0 < 1 - (a * tanh s) ^ 2 := by
    rw [sub_pos, mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) ha).trans_lt (tanh_sq_lt_one s)
  rw [sub_nonneg, ← mul_div_assoc, le_div_iff₀ hp]
  linarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a ^ 6 * tanh s ^ 6 by positivity)]

end Real
