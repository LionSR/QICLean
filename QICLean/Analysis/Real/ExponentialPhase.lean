/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import QICLean.Analysis.Real.ExponentialTangent
import QICLean.Init.EmptyIndex
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Phase errors controlled by the tangent error of the exponential

Write `y = x - t`. A phase difference is bounded by both two and the
length of the corresponding arc. Applying these estimates separately to
the quadratic and linear terms in the error gives bounds uniform in `x`.
The exponential weights at the two endpoints give different constants.
-/

@[expose] public section

namespace Real

private theorem exp_tangent_error_lb_pos {y : ℝ} (hy : 0 ≤ y) :
    y ^ 2 * exp y ≤ (2 + y) * (exp y * (y - 1) + 1) := by
  let f := fun x : ℝ ↦ exp x * (x - 2) + (2 + x)
  have hd (x : ℝ) : HasDerivAt f (exp x * (x - 1) + 1) x := by
    refine (((hasDerivAt_exp x).fun_mul ((hasDerivAt_id' x).sub_const 2)).fun_add
      ((hasDerivAt_id' x).const_add 2)).congr_deriv ?_
    ring
  have hn (x : ℝ) : 0 ≤ exp x * (x - 1) + 1 := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h
    linarith
  have hf : Monotone f := monotone_of_hasDerivAt_nonneg hd hn
  have h := hf hy
  dsimp only [f] at h
  rw [exp_zero] at h
  linarith

/-- Two lower bounds on the tangent error, with the exponential weights
at the point of tangency and at the point of evaluation respectively. -/
theorem exp_tangent_error_lower_bounds (y : ℝ) :
    let d := exp y * (y - 1) + 1
    y ^ 2 * exp y ≤ (2 + |y|) * d ∧ y ^ 2 ≤ (2 + 2 * |y| + y ^ 2) * d := by
  let d := exp y * (y - 1) + 1
  have hd : 0 ≤ d := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-y)) (exp_pos y).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h
    dsimp only [d]
    linarith
  rcases le_total 0 y with hy | hy
  · have hh := exp_tangent_error_lb_pos hy
    rw [abs_of_nonneg hy]
    refine ⟨hh, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (show 2 + y ≤ 2 * exp y by
      linarith [add_one_le_exp y]) (sq_nonneg y)
    have h2 : y ^ 2 ≤ 2 * d := by
      apply le_of_mul_le_mul_left _ (show 0 < 2 + y by linarith)
      dsimp only [d]
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right (by nlinarith) hd)
  · have hh := quadratic_le_exp_of_nonneg (neg_nonneg.mpr hy)
    have hr := mul_le_mul_of_nonneg_right hh (exp_pos y).le
    rw [← exp_add, neg_add_cancel, exp_zero] at hr
    rw [abs_of_nonpos hy]
    constructor
    · have h1 : y ^ 2 * exp y ≤ 2 * d := by
        dsimp only [d]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hd)
    · have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * (1 - y) by linarith)
      linarith

/-- A nonnegative error bounded both by a constant and by the distance
to the comparison point, with the two exponential weights. -/
theorem sq_le_exp_tangent_error_of_le {x t L M z : ℝ} (hL : 0 ≤ L)
    (hz : 0 ≤ z) (hl : z ≤ L * |x - t|) (hm : z ≤ M) :
    let d := exp x * x - (1 + t) * exp x + exp t
    z ^ 2 * exp x ≤ (2 * L ^ 2 + L * M) * d ∧
    z ^ 2 * exp t ≤ (2 * L ^ 2 + 2 * L * M + M ^ 2) * d := by
  let y := x - t
  let d := exp x * x - (1 + t) * exp x + exp t
  have hd : 0 ≤ d := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (t - x)) (exp_pos x).le
    rw [← exp_add, sub_add_cancel] at h
    dsimp only [d]
    linarith
  have he : exp y * exp t = exp x := by rw [← exp_add, sub_add_cancel]
  have h0 : (exp y * (y - 1) + 1) * exp t = d := by
    rw [add_mul, mul_right_comm (exp y), he]
    dsimp only [d, y]
    ring
  obtain ⟨h1, h2⟩ := exp_tangent_error_lower_bounds y
  have h3 := mul_le_mul_of_nonneg_right h1 (exp_pos t).le
  have h4 := mul_le_mul_of_nonneg_right h2 (exp_pos t).le
  rw [mul_assoc, he, mul_assoc, h0] at h3
  rw [mul_assoc (2 + 2 * |y| + y ^ 2), h0] at h4
  have hz1 : z ^ 2 ≤ L ^ 2 * y ^ 2 := by
    simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ hz hl 2
  have hz2 : z ^ 2 ≤ L * M * |y| := by
    rw [mul_right_comm, sq]
    exact mul_le_mul hl hm hz (mul_nonneg hL (abs_nonneg _))
  have hz3 : z ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hz hm 2
  have ha := mul_le_mul_of_nonneg_right hz1 hd
  have hb := mul_le_mul_of_nonneg_right hz2 (mul_nonneg (abs_nonneg y) hd)
  rw [mul_assoc (L * M), ← mul_assoc |y|, ← sq, sq_abs] at hb
  by_cases hy : y = 0
  · have hh : z = 0 := le_antisymm (by simpa only [show x - t = 0 from hy,
      abs_zero, mul_zero] using hl) hz
    have hM := hz.trans hm
    change z ^ 2 * exp x ≤ (2 * L ^ 2 + L * M) * d ∧ _
    rw [hh]
    change _ ∧ 0 ^ 2 * exp t ≤ (2 * L ^ 2 + 2 * L * M + M ^ 2) * d
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact ⟨by positivity, by positivity⟩
  have hy2 := sq_pos_of_ne_zero hy
  constructor
  · apply le_of_mul_le_mul_left _ hy2
    change _ ≤ y ^ 2 * ((2 * L ^ 2 + L * M) * d)
    linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg z), ha, hb]
  · apply le_of_mul_le_mul_left _ hy2
    change _ ≤ y ^ 2 * ((2 * L ^ 2 + 2 * L * M + M ^ 2) * d)
    linarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg z), ha, hb,
      mul_le_mul_of_nonneg_right hz3 (mul_nonneg hy2.le hd)]


/-- The chord between the phases is bounded by the arc length and by
the diameter of the unit circle. -/
theorem norm_exp_mul_I_sub_le (u x t : ℝ) :
    let z := ‖Complex.exp (u * Complex.I * x) - Complex.exp (u * Complex.I * t)‖
    z ≤ |u| * |x - t| ∧ z ≤ 2 := by
  have he (v : ℝ) : ‖Complex.exp (u * Complex.I * v)‖ = 1 := by
    rw [show (u * Complex.I * v) = ((u * v : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  constructor
  · have hh : Complex.exp (u * Complex.I * x) - Complex.exp (u * Complex.I * t) =
        (Complex.exp (Complex.I * (↑(u * (x - t)) : ℂ)) - 1) * Complex.exp (u * Complex.I * t) := by
      rw [sub_mul, one_mul, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hh, norm_mul, he, mul_one]
    simpa only [Real.norm_eq_abs, abs_mul] using
      (norm_exp_I_mul_ofReal_sub_one_le (x := u * (x - t)))
  · refine (norm_sub_le _ _).trans ?_
    rw [he, he]
    norm_num


/-- Necessary constants for uniform phase estimates. At every positive
time the forward constant must exceed `4u/π` and the backward constant
must exceed four. These obstructions occur on the two opposite sides of
the comparison energy. -/
theorem phase_tangent_constants_gt {u c b : ℝ} (hu : 0 < u)
    (h : ∀ x : ℝ, let z := ‖Complex.exp (u * Complex.I * x) - 1‖ ^ 2
                   let d := exp x * (x - 1) + 1
                   z * exp x ≤ c * d ∧ z ≤ b * d) :
    4 * u / π < c ∧ 4 < b := by
  let y := π / u
  have hy : 0 < y := div_pos pi_pos hu
  have he : u * Complex.I * y = (π : ℂ) * Complex.I := by
    dsimp only [y]
    push_cast
    rw [mul_right_comm, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hu.ne')]
  have hz : ‖(-1 : ℂ) - 1‖ ^ 2 = 4 := by
    rw [show (-1 : ℂ) - 1 = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  have hf := (h y).1
  have hb := (h (-y)).2
  rw [he, Complex.exp_pi_mul_I, hz] at hf
  rw [Complex.ofReal_neg, mul_neg, he, Complex.exp_neg_pi_mul_I, hz] at hb
  have hn (x : ℝ) : 0 ≤ exp x * (x - 1) + 1 := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add, neg_add_cancel, exp_zero] at hh
    linarith
  constructor
  · have hh : 4 / y < c := by
      by_contra! hle
      have hk := hf.trans (mul_le_mul_of_nonneg_right hle (hn y))
      rw [div_mul_eq_mul_div, le_div_iff₀ hy] at hk
      linarith [one_lt_exp_iff.mpr hy]
    rwa [show 4 * u / π = 4 / y by dsimp only [y]; rw [div_div_eq_mul_div]]
  · by_contra! hle
    have hk := hb.trans (mul_le_mul_of_nonneg_right hle (hn (-y)))
    linarith [mul_neg_of_pos_of_neg (exp_pos (-y)) (show -y - 1 < 0 by linarith)]


open Filter Topology in
/-- The leading quadratic coefficient is necessary for either weight.
The same assertion holds with any weight continuous at zero with value one. -/
theorem two_mul_sq_le_phase_tangent_constant {u c : ℝ} (hc : 0 ≤ c)
    {w : ℝ → ℝ} (hw : ContinuousAt w 0) (h0 : w 0 = 1)
    (h : ∀ x : ℝ, ‖Complex.exp (u * Complex.I * x) - 1‖ ^ 2 * w x ≤
      c * (exp x * (x - 1) + 1)) :
    2 * u ^ 2 ≤ c := by
  let z := fun x : ℝ ↦ Complex.exp (u * Complex.I * x) - 1
  have hd : HasDerivAt (fun x : ℝ ↦ Complex.exp (u * Complex.I * x))
      (u * Complex.I) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul (u * Complex.I)).cexp)
  have hl : Tendsto (fun x : ℝ ↦ ‖x⁻¹ • z x‖ ^ 2) (𝓝[≠] 0) (𝓝 (u ^ 2)) := by
    simpa [z, norm_mul, sq_abs] using hd.tendsto_slope_zero.norm.pow 2
  have hr : Tendsto (fun x : ℝ ↦ c * ((1 / 3) * exp x + 1 / 6)) (𝓝[≠] 0) (𝓝 (c / 2)) := by
    have hh : ContinuousAt (fun x : ℝ ↦ c * ((1 / 3) * exp x + 1 / 6)) 0 := by fun_prop
    rw [show c / 2 = c * ((1 / 3) * exp 0 + 1 / 6) by rw [exp_zero]; ring]
    exact hh.continuousWithinAt
  have hw' : Tendsto w (𝓝[≠] 0) (𝓝 1) := h0 ▸ hw.continuousWithinAt
  have he : u ^ 2 * 1 ≤ c / 2 := by
    apply le_of_tendsto_of_tendsto (hl.mul hw') hr
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    have h1 := exp_tangent_error_le x 0
    rw [exp_zero, add_zero, one_mul, sub_zero] at h1
    have h2 := h x
    rw [mul_sub, mul_one] at h2
    change ‖x⁻¹ • z x‖ ^ 2 * w x ≤ _
    rw [norm_smul, mul_pow, norm_inv, norm_eq_abs, inv_pow, sq_abs, mul_assoc,
      inv_mul_le_iff₀ (sq_pos_of_ne_zero hx')]
    dsimp only [z]
    linarith only [h2, mul_le_mul_of_nonneg_left h1 hc]
  linarith


end Real
