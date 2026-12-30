/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.Vajda

/-!
# Nearly orthogonal states

Write `w = (1-d/2)⁻¹`. The gap between `log w` and the optimal lower
bound is exponentially small in `w`. Its leading term is `w exp(-w)`.
-/

@[expose] public section

open Set Filter Topology

namespace Real

variable {d w : ℝ}

/-- A sharp logarithmic scale near full distinguishability. -/
theorem vajda_endpoint_bounds (hd : d ∈ Ico (0 : ℝ) 2) (hw : w = (1 - d / 2)⁻¹) :
    0 ≤ log w - vajda d ∧ log w - vajda d ≤ w / (exp w - 1) := by
  have h := hd.2
  have hb : 0 < 1 - d / 2 := by linarith
  have hw0 : 0 < w := hw.symm ▸ inv_pos.mpr hb
  have he : (1 - d / 2) * w = 1 := by rw [hw, mul_inv_cancel₀ hb.ne']
  constructor
  · obtain ⟨t, ht, ht'⟩ := exists_spechtResponse hd
    rw [sub_nonneg, vajda_eq ht ht', hw, log_inv]
    let b := 1 - d / 2
    have hm : b ∈ Icc (0 : ℝ) 1 := ⟨hb.le, sub_le_self _ (by linarith [hd.1])⟩
    have hc := binaryPartition_pos hm (2 * t)
    have hk : binaryPartition b (2 * t) = 1 + expSecant (2 * t) * (2 * t * b) := by
      rcases ht.eq_or_lt with rfl | ht
      · simp [binaryPartition]
      rw [binaryPartition, expSecant, ite_eq_right (by positivity : 2 * t ≠ 0)]
      field_simp
      ring
    have hl := log_sub_le_logSpecht (show 0 ≤ 2 * t by positivity) hc hk.le
    have ha := log_le_log (mul_pos hb (exp_pos (2 * t)))
      (show b * exp (2 * t) ≤ binaryPartition b (2 * t) from
        le_add_of_nonneg_left (sub_nonneg.mpr hm.2))
    rw [log_mul hb.ne' (exp_pos _).ne', log_exp] at ha
    unfold b at hl
    linarith only [ha, hl]
  have hp : 0 < exp w - 1 := by linarith [add_one_le_exp w]
  have hk := log_le_log hp (show exp w - 1 ≤ exp w by linarith)
  rw [log_exp] at hk
  have hs := le_vajda hd (show 0 ≤ w / 2 by positivity)
  rw [show 2 * (w / 2) = w by ring, logSpecht, expSecant, ite_eq_right hw0.ne',
    log_div hp.ne' hw0.ne', inv_div] at hs
  linarith only [hk, he, hs]

private theorem optimizer_bounds (hd : d ∈ Ico (1 : ℝ) 2)
    (hw : w = (1 - d / 2)⁻¹) {t : ℝ} (ht : 0 ≤ t) (he : spechtResponse t = d) :
    w ≤ 2 * t ∧ 2 * t - w ≤ (2 * t) ^ 3 / (exp (2 * t) - 1) ∧
    (w - 1) * exp (-(2 * t)) ≤ log w - vajda d := by
  have ht1 := hd.1.trans (he.ge.trans (spechtResponse_le ht))
  have ht0 := zero_lt_one.trans_le ht1
  let v := 2 * t
  have hv2 : 2 ≤ v := by unfold v; linarith
  have hv : 0 < v := by linarith
  have hb : 0 < 1 - d / 2 := by linarith [hd.2]
  have hw0 : 0 < w := hw.symm ▸ inv_pos.mpr hb
  have hwe : (1 - d / 2) * w = 1 := by rw [hw, mul_inv_cancel₀ hb.ne']
  have hw1 : 1 ≤ w := by nlinarith [hd.1]
  have hp : 0 < exp v - 1 := by linarith [add_one_le_exp v]
  let p := spechtWeight v
  have hq : p = 1 / v - 1 / (exp v - 1) := by
    rw [show p = spechtWeight v by rfl, spechtWeight, expSecant, ite_eq_right hv.ne']
    field_simp
  have hpt : p * v ≤ 1 := by
    rw [hq, sub_mul, one_div, inv_mul_cancel₀ hv.ne']
    exact sub_le_self _ (by positivity)
  have hh : v - w = w * v * ((1 - p) * v - 1) / (exp v - 1) := by
    have hδ : 2 * (spechtTilt v - p) = d := (spechtTilt_deriv ht0).trans he
    have ha : 1 - spechtTilt v = (1 - p) * v / (exp v - 1) := by
      rw [(spechtWeight_spec hv).2.2.2.2, expSecant, ite_eq_right hv.ne', div_div_eq_mul_div]
    have hm : 1 - d / 2 = 1 / v + ((1 - p) * v - 1) / (exp v - 1) := by
      linarith only [hq, hδ, ha, show ((1 - p) * v - 1) / (exp v - 1) =
        (1 - p) * v / (exp v - 1) - 1 / (exp v - 1) from sub_div ..]
    rw [hm] at hwe
    field_simp at hwe ⊢
    linarith only [hwe]
  have hwv : w ≤ v := by
    rw [← sub_nonneg, hh]
    have : 0 ≤ (1 - p) * v - 1 := by linarith only [hpt, hv2]
    positivity
  refine ⟨hwv, ?_, ?_⟩
  · rw [hh]
    refine div_le_div_of_nonneg_right ?_ hp.le
    have hq' : 0 ≤ p := (spechtWeight_spec hv).1.1.le
    calc
      _ ≤ w * v * v := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ v * v * v := by gcongr
      _ = _ := by ring
  have hl := log_le_sub_one_of_pos (div_pos hv hw0)
  rw [log_div hv.ne' hw0.ne', show v / w = v * (1 - d / 2) by
    rw [hw, div_inv_eq_mul]] at hl
  have hk := log_le_sub_one_of_pos (div_pos (exp_pos v) hp)
  rw [log_div (exp_pos v).ne' hp.ne', log_exp, div_sub_one hp.ne', sub_sub_cancel] at hk
  have heq : vajda d = d * (v / 2) -
      (log (exp v - 1) - log v + v / (exp v - 1) - 1) := by
    rw [vajda_eq ht he, show 2 * t = v by rfl, logSpecht, expSecant, ite_eq_right hv.ne',
      log_div hp.ne' hv.ne', inv_div]
    unfold v
    ring
  calc
    _ = (w - 1) / exp v := by rw [exp_neg, div_eq_mul_inv]
    _ ≤ (v - 1) / (exp v - 1) :=
      div_le_div₀ (by linarith) (by linarith) hp (by linarith)
    _ ≤ _ := by
      rw [sub_div]
      linarith only [hl, hk, heq]

private theorem cube_div_exp : AntitoneOn (fun x ↦ x ^ 3 / (exp x - 1)) (Ici (3 : ℝ)) := by
  have hd (x : ℝ) (hx : x ∈ Ici (3 : ℝ)) :
      HasDerivAt (fun u ↦ u ^ 3 / (exp u - 1))
        ((3 * x ^ 2 * (exp x - 1) - x ^ 3 * exp x) / (exp x - 1) ^ 2) x := by
    have hp : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr
      (lt_of_lt_of_le (by norm_num) hx))
    simpa using! (hasDerivAt_pow 3 x).div ((hasDerivAt_exp x).sub_const 1) hp.ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hx' := interior_subset hx
  rw [(hd x hx').deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right (show 3 ≤ x from hx')
    (show 0 ≤ x ^ 2 * exp x by positivity), sq_nonneg x]

/-- A two-sided exponential error bar in terms of the reciprocal
overlap parameter `w = 1 / (1 - d/2)`. -/
theorem vajda_endpoint_ratio (hw : 3 ≤ w) :
    (1 - 1 / w) * exp (-(w ^ 3 / (exp w - 1))) ≤
        (log w - vajda (2 - 2 / w)) / (w * exp (-w)) ∧
    (log w - vajda (2 - 2 / w)) / (w * exp (-w)) ≤ 1 / (1 - exp (-w)) := by
  have hp : 0 < w := by linarith
  have hw' : 0 < exp w - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hp)
  let d := 2 - 2 / w
  have hd : d ∈ Ico (1 : ℝ) 2 := by
    unfold d
    constructor
    · have h := (div_le_one hp).mpr (show 2 ≤ w by linarith)
      linarith
    exact sub_lt_self _ (by positivity)
  have hd' : d ∈ Ico (0 : ℝ) 2 := ⟨zero_le_one.trans hd.1, hd.2⟩
  have he : w = (1 - d / 2)⁻¹ := by
    rw [show 1 - d / 2 = w⁻¹ by unfold d; ring, inv_inv]
  obtain ⟨t, ht, h⟩ := exists_spechtResponse hd'
  obtain ⟨hle, hdelta, hl⟩ := optimizer_bounds hd he ht h
  have hδ := hdelta.trans (cube_div_exp hw (hw.trans hle) hle)
  constructor
  · rw [le_div_iff₀ (by positivity : 0 < w * exp (-w))]
    refine le_trans ?_ hl
    calc
      _ = (w - 1) * exp (-(w ^ 3 / (exp w - 1)) + -w) := by
        rw [exp_add]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hδ]))
        (by linarith)
  rw [div_le_iff₀ (by positivity : 0 < w * exp (-w))]
  refine (vajda_endpoint_bounds hd' he).2.trans_eq ?_
  rw [exp_neg]
  have hh : 0 < 1 - (exp w)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_exp_iff.mpr hp))
  field_simp

/-- First exponentially small correction to the logarithmic divergence. -/
theorem tendsto_vajda_endpoint :
    Tendsto (fun w : ℝ ↦ (log w - vajda (2 - 2 / w)) / (w * exp (-w))) atTop (𝓝 1) := by
  have hu : Tendsto (fun w : ℝ ↦ 1 / (1 - exp (-w))) atTop (𝓝 1) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_atTop_nhds_zero) (by norm_num)
  have hv : Tendsto (fun w : ℝ ↦ w ^ 3 / (exp w - 1)) atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).mul hu
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with w hw
    have hp := sub_pos.mpr (one_lt_exp_iff.mpr hw)
    have hh := sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_exp_iff.mpr hw))
    rw [exp_neg]
    field_simp
  have hl : Tendsto (fun w : ℝ ↦ (1 - 1 / w) * exp (-(w ^ 3 / (exp w - 1)))) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id.const_div_atTop 1)).mul (continuous_exp.continuousAt.tendsto.comp hv.neg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · exact (eventually_ge_atTop 3).mono fun _ hw ↦ (vajda_endpoint_ratio hw).1
  exact (eventually_ge_atTop 3).mono fun _ hw ↦ (vajda_endpoint_ratio hw).2

end Real
