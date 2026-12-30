/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import QICLean.Analysis.Real.SinhMoment
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Aesop.Main
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Integrals of `t ^ 2 / sinh ^ 2` and of the tail of `|t| / sinh ^ 2`

The exact second moment and its exponential tilt give a uniform bound
on the tail for every positive cutoff, used in Isaac H. Kim,
*Global Markov property of quantum Gibbs states*, Sections 3–5.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace Complex

theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Real.exp (-a * |t|)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨(integrableOn_exp_mul_Iic ha 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht]; ring_nf) measurableSet_Iic,
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
      (fun t ht ↦ by rw [abs_of_pos ht]) measurableSet_Ioi⟩

theorem sq_le_sinh_sq (u : ℝ) : u ^ 2 ≤ Real.sinh u ^ 2 := by
  have hnn : ∀ v : ℝ, 0 ≤ v → v ≤ Real.sinh v := fun v hv ↦ by
    have hd : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.sinh t - t) (Real.cosh x - 1) x :=
      fun x ↦ (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    have h := monotone_of_deriv_nonneg (fun x ↦ (hd x).differentiableAt)
      (fun x ↦ by rw [(hd x).deriv]; linarith [Real.one_le_cosh x]) hv
    simp only [Real.sinh_zero, sub_self] at h; linarith
  rcases le_total 0 u with hu | hu
  · exact pow_le_pow_left₀ hu (hnn u hu) 2
  · simpa [Real.sinh_neg] using pow_le_pow_left₀ (by linarith) (hnn (-u) (by linarith)) 2

theorem cosh_two_mul_sub_one (u : ℝ) : Real.cosh (2 * u) - 1 = 2 * Real.sinh u ^ 2 := by
  rw [Real.cosh_eq, Real.sinh_eq, show 2 * u = u + u by ring, Real.exp_add,
    show -(u + u) = -u + -u by ring, Real.exp_add]
  have h : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  linear_combination h

theorem integrable_pi_mul_sq_div_sinh_sq :
    Integrable (fun t : ℝ ↦ π * t ^ 2 / Real.sinh (π * t) ^ 2) :=
  Real.integrable_pi_mul_sq_div_sinh_sq Real.pi_pos

theorem integral_pi_mul_sq_div_sinh_sq_le : ∫ t : ℝ, π * t ^ 2 / Real.sinh (π * t) ^ 2 ≤ 2 := by
  rw [Real.integral_pi_mul_sq_div_sinh_sq_eq Real.pi_pos, div_self Real.pi_pos.ne']
  norm_num

private theorem abs_tail_le {T d t : ℝ} (hT : 0 < T) (hd : 0 ≤ d) (hlt : d < π) (ht : T < |t|) :
    π * |t| / Real.sinh (π * t) ^ 2 ≤
      (Real.exp (-(2 * d * T)) / T) * (π * t ^ 2 / Real.sinh ((π - d) * t) ^ 2) := by
  have h₁ : |t| * T ≤ t ^ 2 := by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left ht.le (abs_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hT, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (Real.sinh_moment_weight_le hd hlt t)
  rw [mul_comm (Real.exp _), div_mul_eq_mul_div, mul_assoc π]
  gcongr

/-- The first absolute moment restricted away from the origin is
integrable for any positive threshold. -/
theorem integrableOn_tail_pi_mul_abs_div_sinh_sq_pos {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ ↦ π * |t| / Real.sinh (π * t) ^ 2) {t : ℝ | T < |t|} := by
  have hi := Real.integrable_pi_mul_sq_div_sinh_sq (sub_pos.mpr Real.pi_pos)
  refine (hi.const_mul (Real.exp (-(2 * 0 * T)) / T)).integrableOn.mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_norm)] with t ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact abs_tail_le hT le_rfl Real.pi_pos ht

theorem integrableOn_tail_pi_mul_abs_div_sinh_sq {T : ℝ} (hT : 1 ≤ T) :
    IntegrableOn (fun t : ℝ ↦ π * |t| / Real.sinh (π * t) ^ 2) {t : ℝ | T < |t|} :=
  integrableOn_tail_pi_mul_abs_div_sinh_sq_pos (zero_lt_one.trans_le hT)

/-- Tunable exponential rate for the tail of the hyperbolic kernel.
Every exponent strictly below `2π` is available. -/
theorem integral_tail_pi_mul_abs_div_sinh_sq_le_rate {T d : ℝ}
    (hT : 0 < T) (hd : 0 ≤ d) (hlt : d < π) :
    ∫ t in {t : ℝ | T < |t|}, π * |t| / Real.sinh (π * t) ^ 2 ≤
      Real.exp (-(2 * d * T)) / T * ((π / (π - d)) ^ 3 / 3) := by
  have hi := Real.integrable_pi_mul_sq_div_sinh_sq (sub_pos.mpr hlt)
  refine (setIntegral_mono_on (integrableOn_tail_pi_mul_abs_div_sinh_sq_pos hT)
    (hi.const_mul _).integrableOn (measurableSet_lt measurable_const measurable_norm)
    (fun _ ht ↦ abs_tail_le hT hd hlt ht)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    ((setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ ↦ by positivity)).trans_eq
      (Real.integral_pi_mul_sq_div_sinh_sq_eq (sub_pos.mpr hlt))) (by positivity)

/-- For a cutoff of at least one the tail is at most `exp(-T)/3`. -/
theorem integral_tail_pi_mul_abs_div_sinh_sq_le_third {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in {t : ℝ | T < |t|}, π * |t| / Real.sinh (π * t) ^ 2 ≤ Real.exp (-T) / 3 := by
  have hp := Real.pi_pos
  have ht := zero_lt_one.trans_le hT
  have hπ : π / (π - π / 2) = 2 := by field_simp; ring
  refine (integral_tail_pi_mul_abs_div_sinh_sq_le_rate ht
    (half_pos hp).le (half_lt_self hp)).trans ?_
  rw [hπ, mul_div_cancel₀ π (by norm_num : (2 : ℝ) ≠ 0)]
  have he : (8 : ℝ) ≤ Real.exp ((π - 1) * T) := by
    have h : 21 / 10 ≤ (π - 1) * T := by nlinarith [Real.pi_gt_d2]
    refine le_trans ?_ (Real.exp_le_exp.mpr h)
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 21 / 10) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  refine (mul_le_mul_of_nonneg_right (div_le_self (Real.exp_pos _).le hT)
    (by norm_num : (0 : ℝ) ≤ 2 ^ 3 / 3)).trans ?_
  have h := mul_le_mul_of_nonneg_left he (Real.exp_pos (-(π * T))).le
  rw [← Real.exp_add, show -(π * T) + (π - 1) * T = -T by ring] at h
  linarith

theorem integral_tail_pi_mul_abs_div_sinh_sq_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in {t : ℝ | T < |t|}, π * |t| / Real.sinh (π * t) ^ 2 ≤ 20 * Real.exp (-(T / 2)) := by
  refine (integral_tail_pi_mul_abs_div_sinh_sq_le_third hT).trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul (by norm_num) (Real.exp_le_exp.mpr (by linarith))
    (Real.exp_pos _).le (by norm_num)

end Complex
