/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.TiltEndpointGap

/-!
# Precise thermal correction at full distinguishability

At fixed nonnegative field, the logarithmic divergence has an additive
shift, an inverse-distance correction in the reciprocal overlap variable
and an exponentially small remainder after retaining the entire pure
binary cost. The exponential prefactor is explicit.
-/

@[expose] public section

open Filter Topology

namespace Real

variable {t : ℝ}

/-- Normalize the exponential scale by its zero-field value. -/
theorem tendsto_tiltGapScale (ht : 0 ≤ t) :
    Tendsto (fun w ↦ tiltGapScale t w / exp (-w)) atTop
      (𝓝 (exp (exp (2 * t) - 1 - 2 * t))) := by
  let k := exp (2 * t) - 1
  have hk : 0 ≤ k := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  have h : Tendsto (fun w : ℝ ↦ k ^ 2 / (w + k)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ k tendsto_id).const_div_atTop _
  have hl := continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := k - 2 * t)).sub h)
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with w hw
  change exp (k - 2 * t - k ^ 2 / (w + k)) = exp (-(2 * t + w ^ 2 / (w + k))) / exp (-w)
  rw [← exp_sub]
  congr 1
  field_simp
  ring

private theorem small_trial (ht : 0 ≤ t) (n : ℕ) :
    Tendsto (fun w : ℝ ↦ w ^ n * ((w - 1) * tiltGapScale t w)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)).sub
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero n)).mul (tendsto_tiltGapScale ht)
  rw [sub_self, zero_mul] at h
  refine h.congr' (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [pow_succ]
  field_simp

private theorem normalized (ht : 0 ≤ t) :
    Tendsto (fun w : ℝ ↦ (tiltEdge t w - tiltDivergence t (2 - 2 / w)) /
      (w * tiltGapScale t w)) atTop (𝓝 1) := by
  let A (w : ℝ) := (w - 1) * tiltGapScale t w
  have h0 : Tendsto A atTop (𝓝 0) := by simpa [A] using small_trial ht 0
  have h1 : Tendsto (fun w ↦ 1 + w * A w) atTop (𝓝 1) := by
    simpa [A] using (small_trial ht 1).const_add 1
  have h2 : Tendsto (fun w ↦ A w / (1 + w * A w)) atTop (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using h0.div h1 one_ne_zero
  have hl : Tendsto (fun w : ℝ ↦ (1 - 1 / w) / (1 + w * A w) *
      (1 - A w / (1 + w * A w) - w ^ 2 * A w)) atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id.const_div_atTop 1)).div h1 one_ne_zero).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h2).sub (small_trial ht 2))
  have hu : Tendsto (fun w : ℝ ↦ 1 + (exp (2 * t) - 1) / w) atTop (𝓝 1) := by
    simpa using (tendsto_id.const_div_atTop (exp (2 * t) - 1)).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with w hw
    have hw0 := zero_lt_one.trans hw
    have hg := tiltGapScale_pos t w
    have ha : 0 < A w := mul_pos (sub_pos.mpr hw) hg
    rw [le_div_iff₀ (mul_pos hw0 hg)]
    refine le_trans (le_of_eq ?_) (tiltDivergence_endpoint_gap ht hw)
    change _ = A w / (1 + w * A w) * (1 - A w / (1 + w * A w) - w ^ 2 * A w)
    rw [mul_right_comm, div_mul_eq_mul_div]
    congr 2
    unfold A
    field_simp
  filter_upwards [eventually_ge_atTop 1] with w hw
  have hw0 := zero_lt_one.trans_le hw
  rw [div_le_iff₀ (mul_pos hw0 (tiltGapScale_pos t w))]
  refine (tiltDivergence_endpoint_bounds ht hw).2.trans_eq ?_
  field_simp

/-- **First exponential correction at fixed field.** The coefficient
of `w exp(-w)` relative to the pure state cost is `exp(exp(2t)-1-2t)`. -/
theorem tendsto_tiltDivergence_endpoint (ht : 0 ≤ t) :
    Tendsto (fun w : ℝ ↦ (tiltEdge t w - tiltDivergence t (2 - 2 / w)) / (w * exp (-w)))
      atTop (𝓝 (exp (exp (2 * t) - 1 - 2 * t))) := by
  have h := (normalized ht).mul (tendsto_tiltGapScale ht)
  rw [one_mul] at h
  refine h.congr' (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  have := tiltGapScale_pos t w
  field_simp

private theorem log_shift {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (fun w : ℝ ↦ w * (log (w + k) - log w)) atTop (𝓝 k) := by
  have h : Tendsto (fun w : ℝ ↦ k / (1 + k / w)) atTop (𝓝 k) := by
    simpa only [Pi.div_def, id_eq, add_zero, div_one] using (tendsto_const_nhds (x := k)).div
      ((tendsto_id.const_div_atTop k).const_add 1) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with w hw
    have hz : 0 < w + k := by positivity
    have hl := log_le_sub_one_of_pos (div_pos hw hz)
    rw [log_div hw.ne' hz.ne'] at hl
    rw [show k / (1 + k / w) = w * (1 - w / (w + k)) by field_simp; ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [hl]) hw.le
  filter_upwards [eventually_gt_atTop 0] with w hw
  have hz : 0 < w + k := by positivity
  have hu := log_le_sub_one_of_pos (div_pos hz hw)
  rw [log_div hz.ne' hw.ne'] at hu
  refine (mul_le_mul_of_nonneg_left hu hw.le).trans_eq ?_
  field_simp
  ring

/-- Polynomial correction to the shifted logarithm. The coefficient
vanishes precisely at zero field, where only the exponential term remains. -/
theorem tendsto_tiltDivergence_shift (ht : 0 ≤ t) :
    Tendsto (fun w : ℝ ↦ w * (tiltDivergence t (2 - 2 / w) - log w + 2 * t)) atTop
      (𝓝 (exp (2 * t) - 1)) := by
  have h := (tendsto_tiltDivergence_endpoint ht).mul (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)
  have hl := (log_shift (sub_nonneg.mpr (one_le_exp_iff.mpr (show 0 ≤ 2 * t by positivity)))).sub h
  rw [mul_zero, sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with w hw
  dsimp only [tiltEdge]
  field_simp
  ring

end Real
