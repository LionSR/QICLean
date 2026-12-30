/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.Vajda
public import Mathlib.Analysis.Convex.Strong.Basic

/-!
# Strong convexity of Vajda's function

The log Specht ratio has a one-sided quadratic Taylor bound independent
of the base point. Duality transfers this to a quadratic supporting
function at every distance below two.
-/

@[expose] public section

open Set

namespace Real

private theorem langevin_mono :
    MonotoneOn (fun t ↦ cosh t / sinh t - 1 / t) (Ioi (0 : ℝ)) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun t ↦ cosh t / sinh t - 1 / t)
        (1 / x ^ 2 - 1 / sinh x ^ 2) x := by
    have hp := sinh_pos_iff.mpr hx
    convert (((hasDerivAt_cosh x).div (hasDerivAt_sinh x) hp.ne').fun_sub
      ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id' x) hx.ne')) using 1
    field_simp
    linarith only [congrArg (fun a ↦ a * x ^ 2) (cosh_sq_sub_sinh_sq x)]
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have h : 0 < x := interior_subset hx
  rw [(hd x h).deriv, sub_nonneg]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ h.le (self_le_sinh_iff.mpr h.le) _)

private theorem response_sub_antitone :
    AntitoneOn (fun t ↦ spechtResponse t - t) (Ioi (0 : ℝ)) := by
  intro x hx y hy h
  have h0 := (max_le_iff.mp (langevin_bounds hx).1).1
  have hn : 0 ≤ y := le_trans (le_of_lt hx) h
  have hh := mul_le_mul h (pow_le_pow_left₀ h0 (langevin_mono hx hy h) 2) (sq_nonneg _) hn
  simp only [spechtResponse]
  linarith only [hh]

/-- Global one-sided Taylor bound, including the endpoint zero. -/
theorem logSpecht_smooth {s t : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    logSpecht (2 * s) ≤ logSpecht (2 * t) + (s - t) * spechtResponse t + (s - t) ^ 2 / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp only [mul_zero, logSpecht_zero, spechtResponse_zero, zero_add, sub_zero]
    linarith only [logSpecht_le_sq (show 0 ≤ 2 * s by positivity)]
  let f (x : ℝ) := logSpecht (2 * x) - x ^ 2 / 2
  let g (x : ℝ) := spechtResponse x - x
  have h {x y : ℝ} (hx : 0 ≤ x) (hy : x < y) :
      ∃ u ∈ Ioo x y, g u * (y - x) = f y - f x := by
    have hc : ContinuousOn f (Icc x y) := by
      refine ContinuousOn.sub (f := fun v ↦ logSpecht (2 * v)) ?_ (by fun_prop)
      intro v hv
      have hp := hx.trans hv.1
      exact (continuousAt_logSpecht (show 0 ≤ 2 * v by positivity)).comp_continuousWithinAt
        (f := fun z ↦ 2 * z) (by fun_prop)
    have hd (v : ℝ) (hv : v ∈ Ioo x y) : HasDerivAt f (g v) v := by
      convert (hasDerivAt_logSpecht_two_mul (hx.trans_lt hv.1)).fun_sub
        (((hasDerivAt_id' v).fun_pow 2).div_const 2) using 1
      unfold g spechtResponse
      norm_num
    obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope _ _ hy hc hd
    exact ⟨u, hu, (eq_div_iff (sub_pos.mpr hy).ne').mp he⟩
  have hh : f s - f t ≤ g t * (s - t) := by
    rcases lt_trichotomy s t with hst | rfl | hst
    · obtain ⟨u, hu, he⟩ := h hs hst
      have hu0 : 0 < u := hs.trans_lt hu.1
      have hle : g t ≤ g u := response_sub_antitone hu0 ht hu.2.le
      linarith only [he, mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hst.le)]
    · simp
    obtain ⟨u, hu, he⟩ := h ht.le hst
    have hu0 := ht.trans hu.1
    have hle : g u ≤ g t := response_sub_antitone ht hu0 hu.1.le
    exact he.ge.trans (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hst.le))
  unfold f g at hh
  linarith only [hh]

/-- A supporting quadratic at every point of the domain. -/
theorem vajda_quadratic_support {x y t : ℝ} (hy : y ∈ Ico (0 : ℝ) 2)
    (ht : 0 ≤ t) (he : spechtResponse t = x) :
    vajda x + t * (y - x) + (y - x) ^ 2 / 2 ≤ vajda y := by
  have hs : 0 ≤ t + (y - x) := by linarith only [spechtResponse_le ht, he, hy.1]
  have h := logSpecht_smooth ht hs
  rw [he] at h
  rw [vajda_eq ht he]
  linarith only [h, le_vajda hy hs]

/-- Vajda's function increases strictly with trace norm. -/
theorem strictMonoOn_vajda : StrictMonoOn vajda (Ico (0 : ℝ) 2) := by
  intro x hx y hy hxy
  obtain ⟨t, ht, he⟩ := exists_spechtResponse hx
  linarith only [vajda_quadratic_support hy ht he,
    mul_nonneg ht (sub_nonneg.mpr hxy.le), sq_pos_of_pos (sub_pos.mpr hxy)]

/-- **Strong convexity with modulus one.** Mixing distances costs
at least half their variance in entropy. -/
theorem strongConvexOn_vajda : StrongConvexOn (Ico (0 : ℝ) 2) 1 vajda := by
  refine ⟨convex_Ico _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : a * x + b * y ∈ Ico (0 : ℝ) 2 := (convex_Ico _ _) hx hy ha hb hab
  obtain ⟨t, ht, he⟩ := exists_spechtResponse hz
  have h₁ := mul_le_mul_of_nonneg_left (vajda_quadratic_support hx ht he) ha
  have h₂ := mul_le_mul_of_nonneg_left (vajda_quadratic_support hy ht he) hb
  simp only [smul_eq_mul, norm_eq_abs, sq_abs]
  rw [show b = 1 - a by linarith only [hab]] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

/-- A finite mixture retains half the variance of its component distances
in addition to the sharp lower bound at the mean. -/
theorem vajda_mean_add_variance_le {ι : Type*} [Fintype ι] {w d : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hd : ∀ i, d i ∈ Ico (0 : ℝ) 2) :
    let m := ∑ i, w i * d i
    vajda m + (∑ i, w i * (d i - m) ^ 2) / 2 ≤ ∑ i, w i * vajda (d i) := by
  classical
  intro m
  have hm : m ∈ Ico (0 : ℝ) 2 := by
    refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hd i).1, ?_⟩
    obtain ⟨i, hi, hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ i, w i ≠ 0 by rw [hs]; norm_num)
    calc
      _ < ∑ i, w i * 2 := Finset.sum_lt_sum
        (fun i _ ↦ mul_le_mul_of_nonneg_left (hd i).2.le (hw i))
        ⟨i, hi, mul_lt_mul_of_pos_left (hd i).2 ((hw i).lt_of_ne hh.symm)⟩
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  obtain ⟨t, ht, he⟩ := exists_spechtResponse hm
  have h (i : ι) : w i * vajda m + t * (w i * d i - w i * m) + w i * (d i - m) ^ 2 * 2⁻¹ ≤
      w i * vajda (d i) := by
    linarith only [mul_le_mul_of_nonneg_left (vajda_quadratic_support (hd i) ht he) (hw i)]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul, one_mul, ← Finset.sum_mul,
    ← div_eq_mul_inv] at hu
  rwa [show ∑ i, w i * d i = m by rfl, sub_self, mul_zero, add_zero] at hu

end Real
