/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differences of sine weights

For the weights `a m = sin (m * t) / m`, compare `a m - a (m+2)` with either adjacent
weight. The sharp bound on `(sin x - x cos x) / (x² sin x)` at `π/2` keeps the resulting
constant below `2/3` after rescaling by the mesh.
-/

public section

open Set

namespace Real

private theorem nonneg_of_deriv {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (h0 : 0 ≤ f 0) {x : ℝ} (hx : 0 ≤ x) (hg : ∀ y ∈ Icc 0 x, 0 ≤ g y) : 0 ≤ f x := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
    (fun y _ ↦ (h y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (h y).hasDerivWithinAt) (fun y hy ↦ hg y (interior_subset hy))
  exact h0.trans (hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx)

private theorem sin_sub_mul_cos_deriv (x : ℝ) :
    HasDerivAt (fun y ↦ sin y - y * cos y) (x * sin x) x := by
  convert (hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x)) using 1
  ring

private theorem sin_sub_mul_cos_nonneg {x : ℝ} (hx : 0 ≤ x) (hxπ : x ≤ π) :
    0 ≤ sin x - x * cos x :=
  nonneg_of_deriv sin_sub_mul_cos_deriv (by simp) hx fun y hy ↦
    mul_nonneg hy.1 (sin_nonneg_of_nonneg_of_le_pi hy.1 (hy.2.trans hxπ))

private theorem sinc_deriv_numerator {x : ℝ} (hx : 0 ≤ x) (hxπ : x ≤ π / 2) :
    0 ≤ x ^ 2 + x * sin x * cos x - 2 * sin x ^ 2 := by
  have h₁ (y : ℝ) : HasDerivAt
      (fun z ↦ 2 * z + z * cos (2 * z) - 3 * sin z * cos z)
      (4 * sin y * (sin y - y * cos y)) y := by
    have h := hasDerivAt_id' y
    convert ((h.const_mul 2).add (h.mul (h.const_mul 2).cos)).sub
      (((hasDerivAt_sin y).const_mul 3).mul (hasDerivAt_cos y)) using 1
    rw [sin_two_mul, cos_two_mul']
    nlinarith [sin_sq_add_cos_sq y]
  have h₂ (y : ℝ) : HasDerivAt
      (fun z ↦ z ^ 2 + z * sin z * cos z - 2 * sin z ^ 2)
      (2 * y + y * cos (2 * y) - 3 * sin y * cos y) y := by
    have h := hasDerivAt_id' y
    convert ((h.pow 2).add ((h.mul (hasDerivAt_sin y)).mul (hasDerivAt_cos y))).sub
      (((hasDerivAt_sin y).pow 2).const_mul 2) using 1
    rw [cos_two_mul']
    norm_num
    ring
  refine nonneg_of_deriv h₂ (by simp) hx fun y hy ↦
    nonneg_of_deriv h₁ (by simp) hy.1 fun z hz ↦ ?_
  have hzπ : z ≤ π := by linarith [hy.2, hz.2, pi_pos]
  exact mul_nonneg (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi hz.1 hzπ))
    (sin_sub_mul_cos_nonneg hz.1 hzπ)

/-- Sharp upper bound for the negative logarithmic derivative of `sin x / x` divided by `x`
on `[0, π/2]`, after clearing the denominators. -/
theorem sin_sub_mul_cos_le {x : ℝ} (hx : 0 ≤ x) (hxπ : x ≤ π / 2) :
    sin x - x * cos x ≤ 4 / π ^ 2 * x ^ 2 * sin x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  let f (y : ℝ) := (sin y - y * cos y) / (y ^ 2 * sin y)
  have hp (y : ℝ) (hy : y ∈ Ioc 0 (π / 2)) : 0 < sin y :=
    sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, pi_pos])
  have hd (y : ℝ) (hy : y ∈ Ioc 0 (π / 2)) : HasDerivAt f
      (y * (y ^ 2 + y * sin y * cos y - 2 * sin y ^ 2) / (y ^ 2 * sin y) ^ 2) y := by
    have hy0 := hy.1
    have hs := hp y hy
    convert (sin_sub_mul_cos_deriv y).div (((hasDerivAt_id' y).pow 2).mul
      (hasDerivAt_sin y)) (by change y ^ 2 * sin y ≠ 0; positivity) using 1
    norm_num
    congr 1
    linear_combination -y ^ 3 * sin_sq_add_cos_sq y
  have hm : MonotoneOn f (Ioc 0 (π / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
      (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hd y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy ↦ by
        obtain ⟨hy0, hyp⟩ := mem_Ioc.mp (interior_subset hy)
        exact div_nonneg (mul_nonneg hy0.le (sinc_deriv_numerator hy0.le hyp)) (sq_nonneg _))
  have h := hm ⟨hx, hxπ⟩ ⟨by positivity, le_rfl⟩ hxπ
  have hs := hp x ⟨hx, hxπ⟩
  simp only [f, sin_pi_div_two, cos_pi_div_two, mul_zero, sub_zero, mul_one] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  have hπ := pi_pos
  field_simp
  linarith

private theorem sin_mul_div_deriv {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun u ↦ sin (a * u) / a) (cos (a * x)) x := by
  convert ((hasDerivAt_id' x).const_mul a).sin.div_const a using 1
  field_simp

/-- The sampled sine weights decrease on the positive half-wave. -/
theorem sin_mul_div_antitone {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 ≤ t)
    (hbt : b * t ≤ π) : sin (b * t) / b ≤ sin (a * t) / a := by
  have hb := ha.trans_le hab
  refine sub_nonneg.mp (nonneg_of_deriv (fun x ↦ (sin_mul_div_deriv ha x).sub
    (sin_mul_div_deriv hb x)) (by simp) ht fun y hy ↦ ?_)
  have h := mul_le_mul_of_nonneg_right hab hy.1
  have h' := (mul_le_mul_of_nonneg_left hy.2 hb.le).trans hbt
  exact sub_nonneg.mpr (antitoneOn_cos ⟨mul_nonneg ha.le hy.1, h.trans h'⟩
    ⟨mul_nonneg hb.le hy.1, h'⟩ h)

private theorem sin_weight_diff {m t r c : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (hr : 0 < r)
    (hc : 0 ≤ c) (htπ : t ≤ π) (hrt : r * t ≤ π / 2)
    (hb : ∀ u ∈ Icc 0 t, sin ((m + 1) * u) ≤ c * sin (r * u)) :
    sin (m * t) / m - sin ((m + 2) * t) / (m + 2) ≤ 8 * t ^ 2 / π ^ 2 * c * sin (r * t) := by
  have hd (x : ℝ) : HasDerivAt
      (fun y ↦ 2 * c / r ^ 2 * (sin (r * y) - r * y * cos (r * y)) -
        (sin (m * y) / m - sin ((m + 2) * y) / (m + 2)))
      (2 * c * x * sin (r * x) - 2 * sin ((m + 1) * x) * sin x) x := by
    have h := (sin_sub_mul_cos_deriv (r * x)).comp x ((hasDerivAt_id' x).const_mul r)
    convert (h.const_mul (2 * c / r ^ 2)).sub ((sin_mul_div_deriv hm x).sub
      (sin_mul_div_deriv (show 0 < m + 2 by positivity) x)) using 1
    · rfl
    rw [cos_sub_cos, show (m * x + (m + 2) * x) / 2 = (m + 1) * x by ring,
      show (m * x - (m + 2) * x) / 2 = -x by ring, sin_neg]
    field_simp
  have hi : sin (m * t) / m - sin ((m + 2) * t) / (m + 2) ≤
      2 * c / r ^ 2 * (sin (r * t) - r * t * cos (r * t)) := by
    refine sub_nonneg.mp (nonneg_of_deriv hd (by simp) ht fun y hy ↦ sub_nonneg.mpr ?_)
    have hyπ : r * y ≤ π := (mul_le_mul_of_nonneg_left hy.2 hr.le).trans
      (hrt.trans (by linarith [pi_pos]))
    have hys := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hr.le hy.1) hyπ
    have hy' : y ≤ π := hy.2.trans htπ
    calc
      _ ≤ 2 * (c * sin (r * y)) * y := by
        gcongr
        · exact sin_nonneg_of_nonneg_of_le_pi hy.1 hy'
        · exact hb y hy
        · exact sin_le hy.1
      _ = _ := by ring
  have hp := sin_sub_mul_cos_le (mul_nonneg hr.le ht) hrt
  exact hi.trans ((mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * c / r ^ 2 by positivity)).trans_eq
    (by field_simp; ring))

/-- The sine of a half-step is at least three halves divided by the number of sites. -/
theorem sin_half_step_lower {n t : ℝ} (hn : 3 ≤ n) (ht : n * t = π / 2) :
    3 ≤ 2 * n * sin t := by
  have hn0 : 0 < n := by linarith
  have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_right (by rw [ht]; positivity) hn0
  have h := sin_mul_div_antitone (show 0 < (3 : ℝ) by norm_num) hn
    (show 0 ≤ t / 3 by positivity) (by linarith [pi_pos])
  rw [show n * (t / 3) = π / 6 by linarith, sin_pi_div_six, show 3 * (t / 3) = t by ring] at h
  field_simp at h
  linarith

private theorem sin_half_step_four {n t : ℝ} (hn : 4 ≤ n) (ht : n * t = π / 2) :
    32 / 21 ≤ n * sin t := by
  have hn0 : 0 < n := by linarith
  have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_right (by rw [ht]; positivity) hn0
  have h := sin_mul_div_antitone (show 0 < (4 : ℝ) by norm_num) hn
    (show 0 ≤ t / 4 by positivity) (by linarith [pi_pos])
  rw [show n * (t / 4) = π / 8 by linarith, show 4 * (t / 4) = t by ring] at h
  field_simp at h
  have hh : (π / 8) ^ 3 ≤ (3.15 / 8 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith [pi_lt_d2]) 3
  linarith only [h, hh, pi_gt_d2, sin_ge_sub_cube (show 0 ≤ π / 8 by positivity)]

/-- Bounds for the change in `sin (m t) / m` over a step of two, measured relative to
either end. They apply up to the first maximum of `sin` with `t = π / (2 n)`. -/
theorem sin_weight_step_bounds {m n t : ℝ} (hm : 1 ≤ m) (hn : m + 2 ≤ n)
    (hn4 : 4 ≤ n) (ht : n * t = π / 2) :
    let d := sin (m * t) / m - sin ((m + 2) * t) / (m + 2)
    d ≤ 21 / 16 * sin t * (m + 1) / n * (sin (m * t) / m) ∧
    d ≤ 21 / 16 * sin t * (m + 2) / n * (sin ((m + 2) * t) / (m + 2)) := by
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_right (by rw [ht]; positivity) hn0
  have hs : (m + 2) * t ≤ π / 2 := (mul_le_mul_of_nonneg_right hn ht0).trans_eq ht
  have htπ : t ≤ π := by nlinarith [pi_pos]
  have hmπ : m * t ≤ π / 2 := by linarith [mul_nonneg (show 0 ≤ (2 : ℝ) by norm_num) ht0]
  have hmesh : 8 * t ^ 2 / π ^ 2 ≤ 21 / 16 * sin t / n := by
    have h := sin_half_step_four hn4 ht
    calc
      _ = 2 / n ^ 2 := by field_simp; nlinarith [congrArg (fun y : ℝ ↦ y ^ 2) ht]
      _ ≤ _ := by field_simp; linarith
  constructor
  · refine (sin_weight_diff hm0 ht0 hm0 (show 0 ≤ (m + 1) / m by positivity) htπ hmπ ?_).trans ?_
    · intro u hu
      have h := sin_mul_div_antitone hm0 (by linarith : m ≤ m + 1) hu.1
        (by nlinarith [pi_pos, hu.2])
      field_simp at h ⊢
      linarith
    · have hp := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hm0.le ht0)
        (by linarith [pi_pos] : m * t ≤ π)
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmesh
        (show 0 ≤ (m + 1) / m by positivity)) hp).trans_eq
      ring
  · refine (sin_weight_diff hm0 ht0 (show 0 < m + 2 by positivity) zero_le_one htπ hs ?_).trans ?_
    · intro u hu
      rw [one_mul]
      have hu0 := hu.1
      have hle : (m + 2) * u ≤ π / 2 := (mul_le_mul_of_nonneg_left hu.2 (by positivity)).trans hs
      apply monotoneOn_sin <;> first | constructor <;> nlinarith [pi_pos] | nlinarith
    · have hp := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ (m + 2) * t by positivity)
        (by linarith [pi_pos])
      rw [mul_one]
      exact (mul_le_mul_of_nonneg_right hmesh hp).trans_eq (by field_simp)

end Real
