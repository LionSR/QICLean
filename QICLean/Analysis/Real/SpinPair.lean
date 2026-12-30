/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.EffectiveField
import QICLean.Analysis.Real.PolarizationBounds

/-!
# Sharp bounds for two anticommuting bonds

For normalized amplitudes `a² + b² = 1`, the relaxed gap is at most
`a² b² t⁴ / 6`. The loss relative to the Gibbs information is at most
`a² b² t⁶ / 18`. Both constants are optimal for every fixed pair of
nonzero amplitudes. Neither comparison needs a restriction on `t`.
-/

@[expose] public section

open Filter Topology

namespace Real

/-- Logarithmic partition function gap of a pair of anticommuting spins. -/
noncomputable def spinPairGap (a b t : ℝ) :=
  log (cosh (a * t)) + log (cosh (b * t)) - log (cosh t)

/-- Information remaining after subtracting the two marginal entropy deficits. -/
noncomputable def spinPairCMI (a b t : ℝ) :=
  isingInformation t - isingInformation (effectiveField a t) - isingInformation (effectiveField b t)

variable {a b t : ℝ}

private theorem field_neg (ha : a ^ 2 ≤ 1) (t : ℝ) :
    effectiveField a (-t) = -effectiveField a t := by
  apply tanh_injective
  rw [tanh_effectiveField ha, tanh_neg, tanh_neg, tanh_effectiveField ha, mul_neg]

private theorem field_deriv (ha : a ^ 2 ≤ 1) (t : ℝ) :
    HasDerivAt (fun s ↦ isingInformation (effectiveField a s))
      (effectiveField a t * (a * (1 - tanh t ^ 2))) t := by
  have hu : a * tanh t ∈ Set.Ioo (-1) 1 := by
    rw [← tanh_effectiveField ha]
    exact ⟨neg_one_lt_tanh _, tanh_lt_one _⟩
  have hp : 0 < 1 - (a * tanh t) ^ 2 := by nlinarith [hu.1, hu.2]
  have h : HasDerivAt (effectiveField a)
      (1 / (1 - (a * tanh t) ^ 2) * (a * (1 - tanh t ^ 2))) t :=
    (hasDerivAt_artanh hu).comp t ((hasDerivAt_tanh t).const_mul a)
  convert (hasDerivAt_isingInformation _).comp t h using 1
  · rfl
  rw [tanh_effectiveField ha]
  rw [mul_pow] at hp ⊢
  field_simp

private noncomputable def gapSlope (a b t : ℝ) :=
  a * (tanh (a * t) - a * tanh t) + b * (tanh (b * t) - b * tanh t)

private noncomputable def infoSlope (a b t : ℝ) :=
  (1 - tanh t ^ 2) *
    (a * (a * t - effectiveField a t) + b * (b * t - effectiveField b t))

variable (hab : a ^ 2 + b ^ 2 = 1)
include hab

private theorem deriv_gap (t : ℝ) : HasDerivAt (spinPairGap a b) (gapSlope a b t) t := by
  have h (x : ℝ) : HasDerivAt (fun s ↦ log (cosh s)) (tanh x) x := by
    simpa only [tanh_eq_sinh_div_cosh] using (hasDerivAt_cosh x).log (cosh_pos x).ne'
  convert (((h _).comp t ((hasDerivAt_id' t).const_mul a)).fun_add
    ((h _).comp t ((hasDerivAt_id' t).const_mul b))).fun_sub (h t) using 1
  · rfl
  unfold gapSlope
  linarith only [congrArg (· * tanh t) hab]

private theorem deriv_info (t : ℝ) : HasDerivAt (spinPairCMI a b) (infoSlope a b t) t := by
  have ha : a ^ 2 ≤ 1 := by nlinarith
  have hb : b ^ 2 ≤ 1 := by nlinarith
  convert ((hasDerivAt_isingInformation t).fun_sub (field_deriv ha t)).fun_sub
    (field_deriv hb t) using 1
  · rfl
  unfold infoSlope
  linarith only [congrArg (· * t * (1 - tanh t ^ 2)) hab]

/-- Exact decomposition into two binary divergences at different fields. -/
theorem spinPairGap_sub_spinPairCMI (t : ℝ) :
    spinPairGap a b t - spinPairCMI a b t =
      binaryGibbsCost (a * t) (effectiveField a t) +
        binaryGibbsCost (b * t) (effectiveField b t) := by
  have ha : a ^ 2 ≤ 1 := by nlinarith
  have hb : b ^ 2 ≤ 1 := by nlinarith
  unfold spinPairGap spinPairCMI binaryGibbsCost isingInformation
  rw [tanh_effectiveField ha, tanh_effectiveField hb]
  linarith only [congrArg (· * (t * tanh t)) hab]

private theorem slope_gap_le (ht : 0 ≤ t) :
    gapSlope a b t ≤ a ^ 2 * b ^ 2 * (2 * (t - tanh t) - 2 / 3 * tanhFourthIntegral t) := by
  have ha := scaled_tanh_gap_le (a := a) (by nlinarith) ht
  have hb := scaled_tanh_gap_le (a := b) (by nlinarith) ht
  rw [show 1 - a ^ 2 = b ^ 2 by linarith] at ha
  rw [show 1 - b ^ 2 = a ^ 2 by linarith] at hb
  apply (add_le_add ha hb).trans_eq
  linarith only [congrArg (· * (a ^ 2 * b ^ 2 * tanhFourthIntegral t)) hab]

private theorem le_slope_info (ht : 0 ≤ t) :
    a ^ 2 * b ^ 2 * ((1 - tanh t ^ 2) * (2 * (t - tanh t) + tanhFourthIntegral t)) ≤
      infoSlope a b t := by
  have ha := le_scaled_effectiveField_gap (a := a) (by nlinarith) ht
  have hb := le_scaled_effectiveField_gap (a := b) (by nlinarith) ht
  rw [show 1 - a ^ 2 = b ^ 2 by linarith] at ha
  rw [show 1 - b ^ 2 = a ^ 2 by linarith] at hb
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add ha hb)
    (sub_nonneg.mpr (tanh_sq_lt_one t).le))
  rw [mul_left_comm]
  apply le_of_eq
  congr 1
  linarith only [congrArg (· * (a ^ 2 * b ^ 2 * tanhFourthIntegral t)) hab]

private theorem slope_diff_le (ht : 0 ≤ t) :
    gapSlope a b t - infoSlope a b t ≤ a ^ 2 * b ^ 2 * t ^ 5 / 3 := by
  apply (sub_le_sub (slope_gap_le hab ht) (le_slope_info hab ht)).trans
  rw [← mul_sub, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hx := le_tanhFourthIntegral ht
  have hx' := (show 0 ≤ t * tanh t ^ 4 / 5 by positivity).trans hx
  linarith only [mul_le_mul_of_nonneg_left (sub_tanh_add_fourth_le ht) (sq_nonneg (tanh t)),
    mul_nonneg (sq_nonneg (tanh t)) hx', hx,
    mul_nonneg ht (sq_nonneg (t ^ 2 - tanh t ^ 2))]

private theorem gap_info_neg (t : ℝ) :
    spinPairGap a b (-t) = spinPairGap a b t ∧ spinPairCMI a b (-t) = spinPairCMI a b t := by
  have ha : a ^ 2 ≤ 1 := by nlinarith
  have hb : b ^ 2 ≤ 1 := by nlinarith
  simp [spinPairGap, spinPairCMI, field_neg ha, field_neg hb]

/-- Sharp two-sided quartic estimates, uniform up to zero temperature. -/
theorem spinPair_quartic (t : ℝ) :
    a ^ 2 * b ^ 2 * tanh t ^ 4 / 6 ≤ spinPairCMI a b t ∧
      spinPairCMI a b t ≤ spinPairGap a b t ∧ spinPairGap a b t ≤ a ^ 2 * b ^ 2 * t ^ 4 / 6 := by
  wlog ht : 0 ≤ t
  · have h := this hab (-t) (by linarith)
    simpa only [tanh_neg, (gap_info_neg hab t).1, (gap_info_neg hab t).2,
      show (-tanh t) ^ 4 = tanh t ^ 4 by ring, show (-t) ^ 4 = t ^ 4 by ring] using h
  refine ⟨?_, sub_nonneg.mp ?_, ?_⟩
  · refine sub_nonneg.mp (nonneg_of_hasDerivAt_Icc
      (f := fun s ↦ spinPairCMI a b s - a ^ 2 * b ^ 2 * tanh s ^ 4 / 6) ht
      (by simp [spinPairCMI]) (fun s ↦ (deriv_info hab s).fun_sub
        ((((hasDerivAt_tanh s).fun_pow 4).const_mul (a ^ 2 * b ^ 2)).div_const 6)) ?_)
    intro s hs _
    have hg := (show 0 ≤ s * tanh s ^ 4 / 5 by positivity).trans (le_tanhFourthIntegral hs)
    have hu := mul_nonneg (show 0 ≤ a ^ 2 * b ^ 2 by positivity)
      (sub_nonneg.mpr (tanh_sq_lt_one s).le)
    have hx := le_slope_info hab hs
    unfold tanhFourthIntegral at hg hx
    norm_num
    linarith only [hx, mul_nonneg hu hg]
  · rw [spinPairGap_sub_spinPairCMI hab]
    exact add_nonneg (binaryGibbsCost_bounds _ _).1 (binaryGibbsCost_bounds _ _).1
  · refine sub_nonneg.mp (nonneg_of_hasDerivAt_Icc
      (f := fun s ↦ a ^ 2 * b ^ 2 * s ^ 4 / 6 - spinPairGap a b s) ht
      (by simp [spinPairGap]) (fun s ↦
        ((((hasDerivAt_id' s).fun_pow 4).const_mul (a ^ 2 * b ^ 2)).div_const 6).fun_sub
          (deriv_gap hab s)) ?_)
    intro s hs _
    have hg := (show 0 ≤ s * tanh s ^ 4 / 5 by positivity).trans (le_tanhFourthIntegral hs)
    have hu : 0 ≤ a ^ 2 * b ^ 2 := by positivity
    norm_num
    linarith only [slope_gap_le hab hs, mul_nonneg hu hg,
      mul_le_mul_of_nonneg_left (sub_tanh_add_fourth_le hs) hu]

/-- The exact sixth-order coefficient also works as a global upper bound. -/
theorem spinPair_sixth (t : ℝ) :
    spinPairGap a b t - spinPairCMI a b t ≤ a ^ 2 * b ^ 2 * t ^ 6 / 18 := by
  wlog ht : 0 ≤ t
  · have h := this hab (-t) (by linarith)
    rw [(gap_info_neg hab t).1, (gap_info_neg hab t).2,
      show (-t) ^ 6 = t ^ 6 by ring] at h
    exact h
  refine sub_nonneg.mp (nonneg_of_hasDerivAt_Icc
    (f := fun s ↦ a ^ 2 * b ^ 2 * s ^ 6 / 18 - (spinPairGap a b s - spinPairCMI a b s)) ht
    (by simp [spinPairGap, spinPairCMI]) (fun s ↦
      ((((hasDerivAt_id' s).fun_pow 6).const_mul (a ^ 2 * b ^ 2)).div_const 18).fun_sub
        ((deriv_gap hab s).fun_sub (deriv_info hab s))) ?_)
  intro s hs _
  norm_num
  linarith only [slope_diff_le hab hs]

/-- The sixth-order bound is asymptotically attained for each pair of amplitudes. -/
theorem tendsto_spinPair_div_sixth :
    Tendsto (fun t : ℝ ↦ (spinPairGap a b t - spinPairCMI a b t) / t ^ 6)
      (𝓝[≠] 0) (𝓝 (a ^ 2 * b ^ 2 / 18)) := by
  have ha := tendsto_binaryGibbsCost_effectiveField_div_sixth (a := a) (by nlinarith)
  have hb := tendsto_binaryGibbsCost_effectiveField_div_sixth (a := b) (by nlinarith)
  have h := ha.add hb
  rw [show 1 - a ^ 2 = b ^ 2 by linarith, show 1 - b ^ 2 = a ^ 2 by linarith,
    show a ^ 2 * (b ^ 2) ^ 2 / 18 + b ^ 2 * (a ^ 2) ^ 2 / 18 = a ^ 2 * b ^ 2 / 18 by
      linarith only [congrArg (· * (a ^ 2 * b ^ 2)) hab]] at h
  exact h.congr fun t ↦ by rw [spinPairGap_sub_spinPairCMI hab, add_div]

/-- Sharpness of the quartic bounds for both information quantities. -/
theorem tendsto_spinPair_div_fourth :
    Tendsto (fun t : ℝ ↦ spinPairCMI a b t / t ^ 4) (𝓝[≠] 0) (𝓝 (a ^ 2 * b ^ 2 / 6)) ∧
    Tendsto (fun t : ℝ ↦ spinPairGap a b t / t ^ 4) (𝓝[≠] 0) (𝓝 (a ^ 2 * b ^ 2 / 6)) := by
  have ht : Tendsto (fun t : ℝ ↦ tanh t / t) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [zero_add, tanh_zero, sub_zero, smul_eq_mul, ← div_eq_inv_mul,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (hasDerivAt_tanh 0).tendsto_slope_zero
  have hl := ((ht.pow 4).const_mul (a ^ 2 * b ^ 2)).div_const 6
  rw [one_pow, mul_one] at hl
  have hb (t : ℝ) (ht' : t ≠ 0) :
      a ^ 2 * b ^ 2 * (tanh t / t) ^ 4 / 6 ≤ spinPairCMI a b t / t ^ 4 ∧
      spinPairCMI a b t / t ^ 4 ≤ spinPairGap a b t / t ^ 4 ∧
      spinPairGap a b t / t ^ 4 ≤ a ^ 2 * b ^ 2 / 6 := by
    obtain ⟨h₁, h₂, h₃⟩ := spinPair_quartic hab t
    rw [div_pow, ← mul_div_assoc, div_right_comm]
    refine ⟨div_le_div_of_nonneg_right h₁ (by positivity),
      div_le_div_of_nonneg_right h₂ (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith only [h₃]
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht' using (hb t ht').1
    filter_upwards [self_mem_nhdsWithin] with t ht' using (hb t ht').2.1.trans (hb t ht').2.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht' using (hb t ht').1.trans (hb t ht').2.1
  filter_upwards [self_mem_nhdsWithin] with t ht' using (hb t ht').2.2

end Real
