/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.SpechtExpansion
public import QICLean.Analysis.Real.BinaryTilt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Extremizers for the centered exponential moment

Choosing a Bernoulli parameter so that the partition function is the
exponential secant makes the logarithmic tangent exact. The distance
to its exponential tilt covers the entire open probability interval.
-/

@[expose] public section

open Set

namespace Real

/-- Reference probability attaining the centered exponential moment bound
for a positive log-likelihood width. -/
noncomputable def spechtWeight (w : ℝ) : ℝ :=
  (expSecant w - 1) / (exp w - 1)

/-- Its probability after tilting by `exp w`. -/
noncomputable def spechtTilt (w : ℝ) : ℝ :=
  spechtWeight w * exp w / expSecant w

variable {w : ℝ}

/-- The secant slope lies strictly between the endpoint derivatives. -/
theorem expSecant_strict (hw : 0 < w) :
    1 < expSecant w ∧ expSecant w < exp w := by
  rw [expSecant, ite_eq_right hw.ne', lt_div_iff₀ hw, div_lt_iff₀ hw]
  have h := mul_lt_mul_of_pos_right (add_one_lt_exp (neg_ne_zero.mpr hw.ne')) (exp_pos w)
  rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at h
  constructor <;> linarith [add_one_lt_exp hw.ne']

/-- The two weights are strictly interior, with positive separation. -/
theorem spechtWeight_spec (hw : 0 < w) :
    spechtWeight w ∈ Ioo (0 : ℝ) 1 ∧ spechtTilt w ∈ Ioo (0 : ℝ) 1 ∧
    spechtWeight w < spechtTilt w ∧ binaryPartition (spechtWeight w) w = expSecant w ∧
    1 - spechtTilt w = (1 - spechtWeight w) / expSecant w := by
  obtain ⟨hm, he⟩ := expSecant_strict hw
  have hm0 := zero_lt_one.trans hm
  have h0 : 0 < exp w - 1 := sub_pos.mpr (hm.trans he)
  have hb : spechtWeight w ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨div_pos (sub_pos.mpr hm) h0,
      (div_lt_one h0).mpr (sub_lt_sub_right he _)⟩
  have hz : binaryPartition (spechtWeight w) w = expSecant w := by
    unfold binaryPartition spechtWeight
    field_simp
    ring
  have ht : spechtWeight w < spechtTilt w :=
    (lt_div_iff₀ hm0).mpr (mul_lt_mul_of_pos_left he hb.1)
  have hc : 1 - spechtTilt w = (1 - spechtWeight w) / expSecant w := by
    unfold spechtTilt
    rw [sub_div' hm0.ne']
    unfold binaryPartition at hz
    congr 1
    linarith only [hz]
  have ha : spechtTilt w < 1 :=
    sub_pos.mp (hc.symm ▸ div_pos (sub_pos.mpr hb.2) hm0)
  exact ⟨hb, ⟨hb.1.trans ht, ha⟩, ht, hz, hc⟩

/-- Exact equality in the centered chord bound. -/
theorem log_binaryPartition_spechtWeight (hw : 0 < w) :
    log (binaryPartition (spechtWeight w) w) - w * spechtWeight w = logSpecht w := by
  rw [(spechtWeight_spec hw).2.2.2.1, logSpecht]
  have h : 0 < exp w - 1 := by linarith [add_one_le_exp w]
  rw [spechtWeight, expSecant, ite_eq_right hw.ne']
  field_simp
  ring

/-- Explicit endpoints for inverting the separation on a compact interval. -/
theorem spechtTilt_sub_bounds (hw : 0 < w) :
    1 - 5 / w ≤ spechtTilt w - spechtWeight w ∧
    spechtTilt w - spechtWeight w ≤ exp w - 1 := by
  obtain ⟨hb, _, _, _, hc⟩ := spechtWeight_spec hw
  have hm := (expSecant_strict hw).1
  have hm0 := zero_lt_one.trans hm
  have h0 : 0 < exp w - 1 := by linarith [add_one_le_exp w]
  have hb' : spechtWeight w ≤ 1 / w := by
    rw [spechtWeight, expSecant, ite_eq_right hw.ne']
    field_simp
    linarith
  have hm' : w / 4 ≤ expSecant w := by
    have hh := pow_le_pow_left₀ (show 0 ≤ w / 2 + 1 by positivity) (add_one_le_exp (w / 2)) 2
    rw [← exp_natCast_mul, Nat.cast_ofNat, show 2 * (w / 2) = w by ring] at hh
    rw [expSecant, ite_eq_right hw.ne', le_div_iff₀ hw]
    nlinarith only [hh, hw]
  have ha' : 1 - spechtTilt w ≤ 4 / w := by
    rw [hc, div_le_div_iff₀ hm0 hw]
    nlinarith only [hm', mul_nonneg hb.1.le hw.le]
  constructor
  · linarith only [ha', hb', show 5 / w = 4 / w + 1 / w by ring]
  · have hk : spechtTilt w ≤ spechtWeight w * exp w :=
      div_le_self (mul_nonneg hb.1.le (exp_pos _).le) hm.le
    linarith only [hk, mul_le_of_le_one_left h0.le hb.2.le]

/-- Every strictly intermediate difference is attained by an interior
Bernoulli pair which makes the Specht bound exact. -/
theorem exists_spechtTilt_sub_eq {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ w > (0 : ℝ), spechtTilt w - spechtWeight w = δ := by
  let l := log (1 + δ)
  let u := 5 / (1 - δ)
  have hl : 0 < l := log_pos (by linarith [hδ.1])
  have hu : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hlu : l ≤ u := by
    have hd : l ≤ δ := by linarith [log_le_sub_one_of_pos (by linarith [hδ.1] : 0 < 1 + δ)]
    exact hd.trans (hδ.2.le.trans ((le_div_iff₀ hu).mpr (by linarith [hδ.1])))
  have hlow : spechtTilt l - spechtWeight l ≤ δ := by
    refine (spechtTilt_sub_bounds hl).2.trans ?_
    rw [show exp l = 1 + δ from exp_log (by linarith [hδ.1])]
    linarith
  have hhigh : δ ≤ spechtTilt u - spechtWeight u := by
    refine le_trans ?_ (spechtTilt_sub_bounds (hl.trans_le hlu)).1
    rw [show 5 / u = 1 - δ from div_div_cancel₀ (by norm_num : (5 : ℝ) ≠ 0)]
    linarith
  have hw (x : ℝ) (hx : x ∈ Icc l u) : 0 < x := hl.trans_le hx.1
  have hc : ContinuousOn spechtWeight (Icc l u) := by
    refine (continuous_expSecant.sub continuous_const).continuousOn.div
      (continuous_exp.sub continuous_const).continuousOn fun x hx ↦ ?_
    exact (sub_pos.mpr (one_lt_exp_iff.mpr (hw x hx))).ne'
  have ht : ContinuousOn spechtTilt (Icc l u) :=
    (hc.mul continuous_exp.continuousOn).div continuous_expSecant.continuousOn
      fun x hx ↦ (zero_lt_one.trans (expSecant_strict (hw x hx)).1).ne'
  obtain ⟨w, hw', he⟩ := intermediate_value_Icc hlu (ht.sub hc) ⟨hlow, hhigh⟩
  exact ⟨w, hw w hw', he⟩

private theorem tangent (hw : 0 < w) {v : ℝ} (hv : 0 ≤ v) :
    logSpecht w + (v - w) * (spechtTilt w - spechtWeight w) ≤ logSpecht v := by
  obtain ⟨hb, ha, _, hz, hc⟩ := spechtWeight_spec hw
  have hm := (binaryPartition_pos (Ioo_subset_Icc_self hb) w).trans_eq hz
  have hj := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (v - w))
    (sub_nonneg.mpr ha.2.le) ha.1.le (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at hj
  have hk : log (expSecant w) + spechtTilt w * (v - w) ≤
      log (binaryPartition (spechtWeight w) v) := by
    rw [← exp_le_exp, exp_add, exp_log hm, exp_log (binaryPartition_pos (Ioo_subset_Icc_self hb) v)]
    refine (mul_le_mul_of_nonneg_left hj hm.le).trans_eq ?_
    rw [hc, spechtTilt, exp_sub, binaryPartition]
    field_simp
  have he : binaryPartition (spechtWeight w) v = 1 + expSecant v * (v * spechtWeight w) := by
    rcases hv.eq_or_lt with rfl | hv
    · simp [binaryPartition]
    rw [binaryPartition, expSecant, ite_eq_right hv.ne']
    field_simp
    ring
  have hu := log_sub_le_logSpecht hv (binaryPartition_pos (Ioo_subset_Icc_self hb) v) he.le
  rw [← log_binaryPartition_spechtWeight hw, hz]
  linarith only [hk, hu]

/-- The derivative of `t ↦ logSpecht (2 * t)` equals the trace norm
between the two optimizing binary distributions. -/
theorem spechtTilt_deriv {t : ℝ} (ht : 0 < t) :
    2 * (spechtTilt (2 * t) - spechtWeight (2 * t)) =
      t * (1 - (cosh t / sinh t - 1 / t) ^ 2) := by
  let f (x : ℝ) := logSpecht (2 * x) -
    (2 * x - 2 * t) * (spechtTilt (2 * t) - spechtWeight (2 * t))
  have hmin : IsLocalMin f t := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    have h := tangent (show 0 < 2 * t by positivity)
      (show 0 ≤ 2 * x from mul_nonneg (by norm_num) (le_of_lt hx))
    change f t ≤ f x
    unfold f
    linarith only [h]
  have he := hmin.hasDerivAt_eq_zero ((hasDerivAt_logSpecht_two_mul ht).fun_sub
    ((((hasDerivAt_id' t).const_mul 2).sub_const (2 * t)).mul_const _))
  linarith only [he]

/-- The log Specht ratio lies above each positive-argument tangent. -/
theorem logSpecht_tangent {s t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    logSpecht (2 * t) + (s - t) * (t * (1 - (cosh t / sinh t - 1 / t) ^ 2)) ≤
      logSpecht (2 * s) := by
  rw [← spechtTilt_deriv ht]
  linarith only [tangent (show 0 < 2 * t by positivity) (show 0 ≤ 2 * s by positivity)]

end Real
