/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.UpperRectangle
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Bounding an analytic value by its odd part on a segment

Folding the integral of the divided difference leaves only the jump across the
origin. The bound is stated for a majorant on the open half-segment, so an
apparent singularity at zero needs no separate continuity argument.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral Real
open scoped Interval

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {a b : ℝ} {f : ℂ → E}

omit [CompleteSpace E] in
/-- The real part of the contour sees only the odd component. -/
theorem norm_dslope_segment_le (ha : 0 < a)
    (hf : ∀ z : ℂ, |z.re| ≤ a → DifferentiableAt ℂ f z) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 a)
    (h : ∀ t ∈ Ioc 0 a, ‖f t - f (-↑t)‖ / t ≤ g t) :
    ‖∫ x : ℝ in -a..a, dslope f 0 x‖ ≤ ∫ t in 0..a, g t := by
  let d (t : ℝ) := dslope f 0 t
  have hc : ContinuousOn d (Icc (-a) a) := by
    intro t ht
    have hD : DifferentiableAt ℂ f (t : ℂ) := hf _ (abs_le.mpr ht)
    have hs : ContinuousAt (dslope f 0) (t : ℂ) := by
      rcases eq_or_ne (t : ℂ) 0 with he | he
      · rw [he] at hD ⊢
        exact continuousAt_dslope_same.mpr hD
      exact (continuousAt_dslope_of_ne he).mpr hD.continuousAt
    exact (hs.comp continuous_ofReal.continuousAt).continuousWithinAt
  have hl : IntervalIntegrable d volume (-a) 0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (neg_nonpos.mpr ha.le)]
    exact hc.mono (Icc_subset_Icc_right ha.le)
  have hr : IntervalIntegrable d volume 0 a := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha.le]
    exact hc.mono (Icc_subset_Icc_left (neg_nonpos.mpr ha.le))
  have he : (∫ t in 0..a, d (-t)) = ∫ t in -a..0, d t := by
    rw [integral_comp_neg, neg_zero]
  have hn : IntervalIntegrable (fun t ↦ d (-t)) volume 0 a := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha.le]
    refine hc.comp continuous_neg.continuousOn ?_
    exact fun t ht ↦ ⟨neg_le_neg ht.2, (neg_nonpos.mpr ht.1).trans ha.le⟩
  rw [← integral_add_adjacent_intervals hl hr, ← he, add_comm,
    ← intervalIntegral.integral_add hr hn]
  refine intervalIntegral.norm_integral_le_of_norm_le ha.le
    (Filter.Eventually.of_forall fun t ht ↦ ?_) hg
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
  have hd : d t + d (-t) = (t : ℂ)⁻¹ • (f t - f (-↑t)) := by
    unfold d
    rw [ofReal_neg, dslope_of_ne _ ht', dslope_of_ne _ (neg_ne_zero.mpr ht'),
      slope_def_module, slope_def_module, sub_zero, sub_zero, inv_neg, neg_smul,
      ← sub_eq_add_neg, ← smul_sub, sub_sub_sub_cancel_right]
  rw [hd, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg ht.1.le, inv_mul_eq_div]
  exact h t ht

/-- Half-plane contour estimate, with separate controls on the sides and top. -/
theorem norm_cauchy_upperEdges_le (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ z : ℂ, |z.re| ≤ a → DifferentiableAt ℂ f z)
    {g k : ℝ → ℝ} {H : ℝ}
    (hg : IntervalIntegrable g volume 0 a)
    (hk : IntervalIntegrable k volume 0 b)
    (hj : ∀ t ∈ Ioc 0 a, ‖f t - f (-↑t)‖ / t ≤ g t)
    (ht : ∀ x : ℝ, |x| ≤ a → ‖f (x + b * I)‖ ≤ H * b)
    (hs : ∀ x : ℝ, |x| = a → ∀ y ∈ Ioc 0 b, ‖f (x + y * I)‖ ≤ k y * a) :
    π * ‖f 0‖ ≤ (∫ t in 0..a, g t) + H * (2 * a) + 2 * ∫ y in 0..b, k y := by
  have ht' : ‖∫ x : ℝ in -a..a, ((x : ℂ) + b * I)⁻¹ • f (x + b * I)‖ ≤ H * (2 * a) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -a) (b := a) (C := H) fun x hx ↦ ?_).trans_eq ?_
    · rw [uIoc_of_le (neg_le_self ha.le)] at hx
      replace hx := Ioc_subset_Icc_self hx
      have he : b ≤ ‖(x : ℂ) + b * I‖ := by simpa using im_le_norm ((x : ℂ) + b * I)
      rw [norm_smul, norm_inv, inv_mul_eq_div, div_le_iff₀ (hb.trans_le he)]
      have hH := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (ht x (abs_le.mpr hx))) hb
      exact (ht x (abs_le.mpr hx)).trans (mul_le_mul_of_nonneg_left he hH)
    rw [sub_neg_eq_add, abs_of_nonneg (by positivity : 0 ≤ a + a)]
    ring
  have hs' (x : ℝ) (hx : |x| = a) :
      ‖∫ y : ℝ in 0..b, ((x : ℂ) + y * I)⁻¹ • f (x + y * I)‖ ≤ ∫ y in 0..b, k y := by
    refine intervalIntegral.norm_integral_le_of_norm_le hb.le
      (Filter.Eventually.of_forall fun y hy ↦ ?_) hk
    have he : a ≤ ‖(x : ℂ) + y * I‖ := by
      simpa [hx] using abs_re_le_norm ((x : ℂ) + y * I)
    rw [norm_smul, norm_inv, inv_mul_eq_div, div_le_iff₀ (ha.trans_le he)]
    have hn := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hs x hx y hy)) ha
    exact (hs x hx y hy).trans (mul_le_mul_of_nonneg_left he hn)
  have hL := hs' (-a) (by simp [abs_of_pos ha])
  rw [ofReal_neg] at hL
  have hM := congrArg norm (cauchy_upperEdges ha hb hf)
  rw [norm_smul, norm_mul, norm_real, Real.norm_of_nonneg pi_pos.le, norm_I, mul_one] at hM
  rw [hM]
  refine (norm_add_le _ _).trans ?_
  have hj' := norm_dslope_segment_le ha hf hg hj
  unfold upperEdges
  refine (add_le_add hj' ((norm_sub_le _ _).trans
    (add_le_add_left (norm_add_le _ _) _))).trans ?_
  rw [norm_neg, norm_smul, norm_smul, norm_I, one_mul, one_mul]
  linarith [hs' a (abs_of_pos ha)]

end Complex
