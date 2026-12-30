/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.TiltCurvature
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Inverting the tilted response

Varying the slope in the sharp dual cost gives every distance
strictly between the worst equilibrium displacement and two.
The argument uses continuous scalar functions on compact intervals.
-/

@[expose] public section

open Set Filter Topology

namespace Real

/-- Distance between the optimizing prior and its final tilt.
Used at strictly positive slope. -/
noncomputable def tiltDisplacement (t a : ℝ) :=
  2 * (binaryTilt (tiltWeight t a) (2 * (t + a)) - tiltWeight t a)

variable {t a b q d : ℝ}

/-- The centered log moment is convex in the extra field. -/
theorem tiltPenalty_tangent (hq : q ∈ Icc (0 : ℝ) 1) (t a b : ℝ) :
    tiltPenalty q t a + 2 * (binaryTilt q (2 * (t + a)) - q) * (b - a) ≤
      tiltPenalty q t b := by
  let p := binaryTilt q (2 * (t + a))
  let w := 2 * (t + b) - 2 * (t + a)
  have hp : p ∈ Icc (0 : ℝ) 1 := binaryTilt_mem hq _
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ w)
    (sub_nonneg.mpr hp.2) hp.1 (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
  have he : p * w ≤ log (binaryPartition p w) := by
    rw [← exp_le_exp, exp_log (binaryPartition_pos hp _)]
    exact h
  unfold p w at he
  rw [binaryPartition_tilt hq, add_sub_cancel, log_div (binaryPartition_pos hq _).ne'
    (binaryPartition_pos hq _).ne'] at he
  unfold tiltPenalty
  linarith only [he]

/-- A global tangent to the optimized cost from one explicit prior. -/
theorem tiltCost_tangent (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 ≤ b) :
    tiltCost t a + tiltDisplacement t a * (b - a) ≤ tiltCost t b := by
  have hp := Ioo_subset_Icc_self (tiltWeight_spec ht ha).1
  exact (tiltPenalty_tangent hp t a b).trans (tiltPenalty_le_tiltCost hp ht hb)

/-- Any fixed prior lower-bounds the slope, with a logarithmic
correction for its degeneracy. -/
theorem log_add_le_tiltCost (ht : 0 ≤ t) (ha : 0 ≤ a) (hq : q ∈ Ioc (0 : ℝ) 1) :
    log q + 2 * (1 - q) * a ≤ tiltCost t a := by
  have hp := Ioc_subset_Icc_self hq
  have hu : q * exp (2 * (t + a)) ≤ binaryPartition q (2 * (t + a)) :=
    le_add_of_nonneg_left (sub_nonneg.mpr hq.2)
  have hl : binaryPartition q (2 * t) ≤ exp (2 * t) := by
    unfold binaryPartition
    linarith only [mul_nonneg (sub_nonneg.mpr hq.2)
      (sub_nonneg.mpr (one_le_exp_iff.mpr (show 0 ≤ 2 * t by positivity)))]
  have hv := log_le_log (mul_pos hq.1 (exp_pos _)) hu
  have hw := log_le_log (binaryPartition_pos hp _) hl
  rw [log_mul hq.1.ne' (exp_pos _).ne', log_exp] at hv
  rw [log_exp] at hw
  refine le_trans ?_ (tiltPenalty_le_tiltCost hp ht ha)
  unfold tiltPenalty
  linarith only [hv, hw]

/-- The distance depends continuously on every positive slope. -/
theorem continuousAt_tiltDisplacement (ht : 0 ≤ t) (ha : 0 < a) :
    ContinuousAt (tiltDisplacement t) a := by
  have hq : ContinuousAt (tiltWeight t) a := by
    have hs : ContinuousAt (fun a : ℝ ↦ expSecant (2 * a)) a :=
      continuous_expSecant.continuousAt.comp (by fun_prop)
    have hx := sub_nonneg.mpr (one_le_exp_iff.mpr (show 0 ≤ 2 * t by positivity))
    have hy := sub_pos.mpr (one_lt_exp_iff.mpr (show 0 < 2 * (t + a) by positivity))
    unfold tiltWeight partitionRoot
    fun_prop (disch := positivity)
  have hh : ContinuousAt (fun x ↦ exp (2 * (t + x))) a := by fun_prop
  exact continuousAt_const.mul (((hq.mul hh).div ((continuousAt_const.sub hq).add (hq.mul hh))
    (binaryPartition_pos (Ioo_subset_Icc_self (tiltWeight_spec ht ha).1) _).ne').sub hq)

/-- Every displacement beyond the equilibrium range occurs on
the explicit curve at some strictly positive slope. -/
theorem exists_tiltDisplacement (ht : 0 ≤ t) (hd : d ∈ Ioo (2 * tanh (t / 2)) 2) :
    ∃ a : ℝ, 0 < a ∧ tiltDisplacement t a = d := by
  have h : Tendsto (fun x ↦ 2 * tanh ((t + x) / 2)) (𝓝[>] (0 : ℝ)) (𝓝 (2 * tanh (t / 2))) := by
    have hc : ContinuousAt (fun x ↦ 2 * tanh ((t + x) / 2)) 0 :=
      continuousAt_const.mul ((hasDerivAt_tanh _).continuousAt.comp (by fun_prop))
    simpa only [add_zero] using hc.continuousWithinAt (s := Ioi (0 : ℝ)) |>.tendsto
  obtain ⟨l, hl, hlow⟩ := (eventually_mem_nhdsWithin.and (h (Iio_mem_nhds hd.1))).exists
  change 0 < l at hl
  have hlo : tiltDisplacement t l ≤ d := by
    have hp := Ioo_subset_Icc_self (tiltWeight_spec ht hl).1
    exact (mul_le_mul_of_nonneg_left (binaryTilt_sub_le_tanh hp (add_nonneg ht hl.le))
      (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_lt hlow)
  let p := (2 - d) / 4
  have hp : p ∈ Ioc (0 : ℝ) 1 := by
    have hpos : 0 ≤ tanh (t / 2) := by
      rw [tanh_half_eq_exp_sub_div]
      exact div_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr ht)) (by positivity)
    unfold p
    constructor <;> linarith only [hd.1, hd.2, hpos]
  have hk : 0 < 2 * (1 - p) - d := by unfold p; linarith [hd.2]
  obtain ⟨u, hlu, hu⟩ := exists_gt (max l (-log p / (2 * (1 - p) - d))) |>.imp
    (fun _ h ↦ max_lt_iff.mp h)
  have hpos := hl.trans hlu
  have hup : d ≤ tiltDisplacement t u := by
    have h1 := log_add_le_tiltCost ht hpos.le hp
    have h2 := tiltCost_tangent ht hpos (le_refl 0)
    rw [tiltCost_zero] at h2
    exact le_of_mul_le_mul_right
      (by linarith only [(div_lt_iff₀ hk).mp hu, h1, h2]) hpos
  have hc : ContinuousOn (tiltDisplacement t) (Icc l u) :=
    fun x hx ↦ (continuousAt_tiltDisplacement ht (hl.trans_le hx.1)).continuousWithinAt
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc hlu.le hc ⟨hlo, hup⟩
  exact ⟨a, hl.trans_le ha.1, he⟩

end Real
