/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.ThermalArea
public import QICLean.Analysis.Real.SpechtExpansion
import QICLean.Analysis.Real.PolarizationBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Temperature dependence of the paired-cut area bound

Averaging the symmetric-entropy price with the one-sided Specht
price yields a global quadratic coefficient of three quarters,
with a fourth-order improvement. A logarithmic saving survives
at large field.
-/

@[expose] public section

open Filter Topology

namespace Real

/-- Per-site price in the two-cut argument at equilibrium. -/
noncomputable def pairedArea (t : ℝ) := (2 * t * tanh (t / 2) + logSpecht (2 * t)) / 2

variable {s t : ℝ}

@[simp]
theorem pairedArea_zero : pairedArea 0 = 0 := by simp [pairedArea]

theorem pairedArea_nonneg (ht : 0 ≤ t) : 0 ≤ pairedArea t :=
  div_nonneg (add_nonneg (mul_nonneg (by positivity) (tanh_nonneg (by positivity)))
    (logSpecht_nonneg (by positivity))) (by norm_num)

/-- Increasing the budget weakens the area bound. -/
theorem pairedArea_mono (hs : 0 ≤ s) (hst : s ≤ t) : pairedArea s ≤ pairedArea t := by
  unfold pairedArea
  have ht := hs.trans hst
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul (by gcongr) (strictMono_tanh.monotone (by gcongr))
      (tanh_nonneg (by positivity)) (by positivity))
    (logSpecht_mono (by positivity) (by gcongr))) (by norm_num)

/-- **Global temperature envelope** for noncommuting interactions. -/
theorem pairedArea_le_min (ht : 0 ≤ t) : pairedArea t ≤ min (2 * t) (3 * t ^ 2 / 4) := by
  unfold pairedArea
  have hw : 0 ≤ 2 * t := by positivity
  have h : tanh (t / 2) ≤ 1 := by nlinarith only [tanh_sq_lt_one (t / 2)]
  have h' := mul_le_mul_of_nonneg_left (tanh_le_self (show 0 ≤ t / 2 by positivity)) hw
  exact le_min (by linarith only [logSpecht_le hw, mul_le_of_le_one_right hw h])
    (by linarith only [logSpecht_le_sq hw, h'])

/-- At large coupling, retain half the logarithmic saving of the
one-sided bound. -/
theorem pairedArea_wide (ht : 1 ≤ 2 * t) :
    pairedArea t ≤ 2 * t - log (2 * t) / 2 := by
  have h : tanh (t / 2) ≤ 1 := by nlinarith only [tanh_sq_lt_one (t / 2)]
  unfold pairedArea
  linarith only [(logSpecht_wide ht).2, mul_le_of_le_one_right (zero_le_one.trans ht) h]

/-- A global signed remainder for the cubic expansion of tanh. -/
theorem tanh_cubic_remainder (ht : 0 ≤ t) :
    0 ≤ tanh t - t + t ^ 3 / 3 ∧ tanh t - t + t ^ 3 / 3 ≤ 2 * t ^ 5 / 15 := by
  have hl (x : ℝ) (hx : 0 ≤ x) : 0 ≤ tanh x - x + x ^ 3 / 3 := by
    refine nonneg_of_hasDerivAt_Icc (f := fun s ↦ tanh s - s + s ^ 3 / 3) hx (by simp)
      (fun s ↦ ((hasDerivAt_tanh s).fun_sub (hasDerivAt_id' s)).fun_add
        (((hasDerivAt_id' s).fun_pow 3).div_const 3)) ?_
    intro s hs _
    linarith only [pow_le_pow_left₀ (tanh_nonneg hs) (tanh_le_self hs) 2]
  refine ⟨hl t ht, sub_nonneg.mp ?_⟩
  refine nonneg_of_hasDerivAt_Icc (f := fun s ↦ 2 * s ^ 5 / 15 - (tanh s - s + s ^ 3 / 3))
    ht (by simp) (fun s ↦ ((((hasDerivAt_id' s).fun_pow 5).const_mul 2).div_const 15).fun_sub
      (((hasDerivAt_tanh s).fun_sub (hasDerivAt_id' s)).fun_add
        (((hasDerivAt_id' s).fun_pow 3).div_const 3))) ?_
  intro s hs _
  linarith only [mul_nonneg (show 0 ≤ 2 * s by positivity) (hl s hs),
    sq_nonneg (s - tanh s)]

/-- Exact fourth-order deficit with a global sixth-order error bar. -/
theorem pairedArea_remainder (ht : 0 ≤ t) :
    0 ≤ pairedArea t - 3 * t ^ 2 / 4 + t ^ 4 / 18 ∧
      pairedArea t - 3 * t ^ 2 / 4 + t ^ 4 / 18 ≤ 7 * t ^ 6 / 1296 := by
  obtain ⟨hl, hu⟩ := tanh_cubic_remainder (show 0 ≤ t / 2 by positivity)
  obtain ⟨h₁, h₂⟩ := logSpecht_remainder ht
  unfold pairedArea
  constructor <;> linarith only [mul_nonneg ht hl, mul_le_mul_of_nonneg_left hu ht, h₁, h₂]

/-- The one-sided price never exceeds the symmetric price. -/
theorem logSpecht_le_mul_tanh (ht : 0 ≤ t) :
    logSpecht (2 * t) ≤ 2 * t * tanh (t / 2) := by
  have hw : 0 ≤ 2 * t := by positivity
  obtain ⟨p, hp, he⟩ := exists_binaryTiltInformation_eq_logSpecht hw
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 * t))
    (sub_nonneg.mpr hp.2) hp.1 (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
  have hz : p * (2 * t) ≤ log (binaryPartition p (2 * t)) := by
    rw [← exp_le_exp, exp_log (binaryPartition_pos hp _)]
    exact h
  rw [← he, binaryTiltInformation, mul_div_assoc, ← binaryTilt]
  linarith only [hz, mul_le_mul_of_nonneg_left (binaryTilt_sub_le_tanh hp ht) hw]

/-- Robust cost per separator site. Use the better of the direct
energy estimate and the average with the switched cut. -/
noncomputable def robustArea (t E : ℝ) :=
  min (t * thermalResponse t E)
    ((logSpecht (2 * t) + E + t * √(2 * E) + t * thermalResponse t E) / 2)

@[simp]
theorem robustArea_zero (ht : 0 ≤ t) : robustArea t 0 = pairedArea t := by
  rw [robustArea, thermalResponse_zero, pairedArea]
  simp only [mul_zero, sqrt_zero, add_zero]
  rw [min_eq_right (by linarith only [logSpecht_le_mul_tanh ht])]
  ring

theorem robustArea_nonneg (ht : 0 ≤ t) {E : ℝ} (hE : 0 ≤ E) :
    0 ≤ robustArea t E := by
  have := thermalResponse_nonneg ht E
  have := logSpecht_nonneg (show 0 ≤ 2 * t by positivity)
  unfold robustArea
  positivity

/-- A site budget can be replaced by an upper bound, even far from equilibrium. -/
theorem robustArea_mono (hs : 0 ≤ s) (hst : s ≤ t) (E : ℝ) :
    robustArea s E ≤ robustArea t E := by
  have hu := mul_le_mul hst (thermalResponse_mono hs hst E)
    (thermalResponse_nonneg hs E) (hs.trans hst)
  exact min_le_min hu (div_le_div_of_nonneg_right
    (add_le_add (add_le_add (add_le_add
      (logSpecht_mono (by positivity) (by gcongr)) le_rfl)
        (mul_le_mul_of_nonneg_right hst (sqrt_nonneg _))) hu) (by norm_num))

/-- Simple explicit bounds, uniform over the size of the separator. -/
theorem robustArea_le (ht : 0 ≤ t) (E : ℝ) :
    robustArea t E ≤ min (2 * t)
      (pairedArea t + E / 2 + t * (1 + 1 / cosh (t / 2)) * √(2 * E) / 2) := by
  have h : thermalResponse t E ≤ 2 * tanh (t / 2) + √(2 * E) / cosh (t / 2) := min_le_right _ _
  refine min_le_min ((mul_le_mul_of_nonneg_left (thermalResponse_le_two t E) ht).trans_eq
    (mul_comm _ _)) ?_
  unfold pairedArea
  refine (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h ht)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  ring

end Real
