/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth control on one time slot

A smooth pulse supported on the unit interval can have unit area
and peak arbitrarily close to its average.
-/

public section

open Set MeasureTheory

namespace Real

/-- A smooth nonnegative speed supported in `[0,1]` and its primitive.
The primitive is clamped to the endpoints outside the time slot. -/
structure IsUnitPulse (v u : ℝ → ℝ) (K : ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) v
  nonneg : ∀ s, 0 ≤ v s
  le : ∀ s, v s ≤ K
  before : ∀ s, s ≤ 0 → v s = 0
  after : ∀ s, 1 ≤ s → v s = 0
  left : ∀ s, s ≤ 0 → u s = 0
  right : ∀ s, 1 ≤ s → u s = 1
  deriv : ∀ s, HasDerivAt u (v s) s

/-- **Near-optimal smooth pulse.** Only the strict inequality
between the allowed peak and the mean is needed. -/
theorem exists_isUnitPulse {K : ℝ} (hK : 1 < K) : ∃ v u, IsUnitPulse v u K := by
  have hk : 0 < K := by linarith
  let δ := (1 - K⁻¹) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hK))
  have hd : δ ≤ 1 - δ := by unfold δ; linarith [inv_pos.mpr hk]
  let f (s : ℝ) := smoothTransition (s / δ) * smoothTransition ((1 - s) / δ)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    (smoothTransition.contDiff.comp (contDiff_id.div_const δ)).mul
      (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ))
  have hf₀ (s) : 0 ≤ f s := mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  let I := ∫ s in (0 : ℝ)..1, f s
  have hI : K⁻¹ ≤ I := by
    have h : (∫ s in δ..1 - δ, f s) = ∫ _s in δ..1 - δ, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hd]
      intro s hs
      rw [mem_Icc] at hs
      simp only [f, smoothTransition.one_of_one_le ((one_le_div hδ).mpr hs.1),
        smoothTransition.one_of_one_le
          ((one_le_div hδ).mpr (show δ ≤ 1 - s by linarith [hs.2])), mul_one]
    refine le_trans ?_ (intervalIntegral.integral_mono_interval hδ.le hd
      (sub_le_self 1 hδ.le) (Filter.Eventually.of_forall hf₀)
      (hf.continuous.intervalIntegrable 0 1))
    rw [h, intervalIntegral.integral_const, smul_eq_mul]
    unfold δ
    linarith
  have hi := (inv_pos.mpr hk).trans_le hI
  let v (s : ℝ) := f s / I
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := hf.div_const I
  have hv₀ (s) (hs : s ≤ 0) : v s = 0 := by
    simp [v, f, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hδ.le)]
  have hv₁ (s) (hs : 1 ≤ s) : v s = 0 := by
    simp [v, f, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hδ.le)]
  have hc := hv.continuous
  refine ⟨v, fun s ↦ ∫ t in (0 : ℝ)..s, v t, hv, fun s ↦ div_nonneg (hf₀ s) hi.le,
    fun s ↦ ?_, hv₀, hv₁, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s ↦ ?_⟩
  · apply (div_le_iff₀ hi).mpr
    refine le_trans ((mul_le_of_le_one_right (smoothTransition.nonneg _)
      (smoothTransition.le_one _)).trans (smoothTransition.le_one _)) ?_
    exact (mul_inv_cancel₀ hk.ne').symm.le.trans (mul_le_mul_of_nonneg_left hI hk.le)
  · have h : EqOn v (fun _ ↦ 0) (uIcc 0 s) := by
      rw [uIcc_of_ge hs]
      exact fun t ht ↦ hv₀ t ht.2
    simp [intervalIntegral.integral_congr h]
  · have h : EqOn v (fun _ ↦ 0) (uIcc 1 s) := by
      rw [uIcc_of_le hs]
      exact fun t ht ↦ hv₁ t ht.1
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
      (hc.intervalIntegrable 1 s), intervalIntegral.integral_congr h]
    simp only [v, intervalIntegral.integral_div, intervalIntegral.integral_zero, add_zero]
    exact div_self hi.ne'
  · exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

end Real
