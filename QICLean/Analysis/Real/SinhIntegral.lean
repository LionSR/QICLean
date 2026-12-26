/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import QICLean.Init.EmptyIndex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Aesop.Main
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Integrals of `t ^ 2 / sinh ^ 2` and of the tail of `|t| / sinh ^ 2`

The bounds `∫ π t² / sinh² (π t) ≤ 2` and, for `1 ≤ T`, the exponential bound on
`∫_{|t| > T} π |t| / sinh² (π t)`, used in Isaac H. Kim,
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

private lemma integral_tail_exp_neg_mul_abs {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    ∫ t in {t : ℝ | T < |t|}, Real.exp (-a * |t|) = 2 * Real.exp (-a * T) / a := by
  have hset : {t : ℝ | T < |t|} = Set.Iio (-T) ∪ Set.Ioi T := by
    ext t; simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
    exact ⟨fun h ↦ h.elim Or.inr fun _ ↦ Or.inl (by linarith),
      fun h ↦ h.elim (fun _ ↦ Or.inr (by linarith)) Or.inl⟩
  rw [hset, setIntegral_union (Set.disjoint_left.mpr fun t h1 h2 ↦ by
        simp only [mem_Iio, mem_Ioi] at h1 h2; linarith) measurableSet_Ioi
      (integrable_exp_neg_mul_abs ha).integrableOn (integrable_exp_neg_mul_abs ha).integrableOn,
    setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ by rw [abs_of_pos (lt_of_le_of_lt hT ht)]),
    setIntegral_congr_fun measurableSet_Iio (fun t ht ↦ show Real.exp (-a * |t|) = Real.exp (a * t)
      by rw [abs_of_neg (lt_of_lt_of_le ht (neg_nonpos.mpr hT))]; ring_nf),
    setIntegral_congr_set Iio_ae_eq_Iic, integral_exp_mul_Ioi (neg_lt_zero.mpr ha) T,
    integral_exp_mul_Iic ha (-T)]; ring_nf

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

private lemma inv_sinh_sq_le {t : ℝ} (ht : 1 ≤ |t|) :
    (Real.sinh (π * t) ^ 2)⁻¹ ≤ 16 * Real.exp (-2 * π * |t|) := by
  set u := π * |t|; have hu1 : 1 ≤ u := by nlinarith [Real.pi_gt_three]
  have hmul : 2 * Real.exp (-u) ≤ Real.exp u := by
    have h2 : (2 : ℝ) ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
    have h := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg (-u))
    rwa [← Real.exp_add, show 2 * u + -u = u by ring] at h
  have hsq : Real.exp (2 * u) / 16 ≤ Real.sinh (π * t) ^ 2 := by
    rw [show Real.sinh (π * t) ^ 2 = Real.sinh u ^ 2 by
      rcases le_total 0 t with h | h <;> simp [u, abs_of_nonneg, abs_of_nonpos, h, Real.sinh_neg]]
    exact (show Real.exp (2 * u) / 16 = (Real.exp u / 4) ^ 2 by
      rw [div_pow, show (2 : ℝ) * u = ((2 : ℕ) : ℝ) * u by norm_num, Real.exp_natCast_mul]
      norm_num).trans_le (pow_le_pow_left₀ (by positivity) (by rw [Real.sinh_eq]; linarith) 2)
  refine (inv_anti₀ (by positivity) hsq).trans_eq ?_
  rw [show -2 * π * |t| = -(2 * u) by simp [u]; ring, Real.exp_neg]; field_simp

private lemma pi_mul_sq_div_sinh_sq_le_on_Icc (t : ℝ) :
    π * t ^ 2 / Real.sinh (π * t) ^ 2 ≤ 1 / π := by
  by_cases ht : t = 0
  · subst ht; simp [Real.pi_pos.le]
  · rw [div_le_div_iff₀ (lt_of_lt_of_le (sq_pos_of_ne_zero (mul_ne_zero Real.pi_pos.ne' ht))
      (sq_le_sinh_sq _)) Real.pi_pos]; nlinarith [sq_le_sinh_sq (π * t)]

private lemma pi_mul_sq_div_sinh_sq_le_exp_tail {t : ℝ} (ht : 1 ≤ |t|) :
    π * t ^ 2 / Real.sinh (π * t) ^ 2 ≤ (32 / π) * Real.exp (-π * |t|) := by
  set u := π * |t|; have hu_sq : u ^ 2 ≤ 2 * Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg (show 0 ≤ u by positivity) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith [show 0 ≤ u by positivity]
  rw [div_eq_mul_inv, show π * t ^ 2 = u ^ 2 / π by simp only [u, mul_pow, sq_abs]; field_simp]
  have hexp : Real.exp u * Real.exp (-2 * π * |t|) = Real.exp (-π * |t|) := by
    rw [← Real.exp_add]; congr 1; simp [u]; ring
  exact (mul_le_mul (div_le_div_of_nonneg_right hu_sq Real.pi_pos.le) (inv_sinh_sq_le ht)
    (by positivity) (by positivity)).trans_eq (by linear_combination (32 / π) * hexp)

private lemma pi_mul_abs_div_sinh_sq_le_exp_tail {t : ℝ} (ht : 1 ≤ |t|) :
    π * |t| / Real.sinh (π * t) ^ 2 ≤ 16 * Real.exp (-π * |t|) := by
  have hu : π * |t| ≤ Real.exp (π * |t|) := by linarith [Real.add_one_le_exp (π * |t|)]
  rw [div_eq_mul_inv]
  have hexp : Real.exp (π * |t|) * Real.exp (-2 * π * |t|) = Real.exp (-π * |t|) := by
    rw [← Real.exp_add]; congr 1; ring
  exact (mul_le_mul hu (inv_sinh_sq_le ht) (by positivity) (by positivity)).trans_eq
    (by linear_combination 16 * hexp)

theorem integrable_pi_mul_sq_div_sinh_sq :
    Integrable (fun t : ℝ ↦ π * t ^ 2 / Real.sinh (π * t) ^ 2) := by
  set C : ℝ := 32 / π + 1 / π * Real.exp π
  refine ((integrable_exp_neg_mul_abs Real.pi_pos).const_mul C).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  rcases le_or_gt 1 |t| with ht | ht
  · exact (pi_mul_sq_div_sinh_sq_le_exp_tail ht).trans (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith [show 0 ≤ 1 / π * Real.exp π by positivity]) (Real.exp_nonneg _))
  · have h1 : 1 ≤ Real.exp π * Real.exp (-π * |t|) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.pi_pos])
    have h2 : 1 / π ≤ (1 / π * Real.exp π) * Real.exp (-π * |t|) := by
      rw [mul_assoc]; simpa using mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / π)
    exact ((pi_mul_sq_div_sinh_sq_le_on_Icc t).trans h2).trans (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith [show 0 ≤ 32 / π by positivity]) (Real.exp_nonneg _))

theorem integral_pi_mul_sq_div_sinh_sq_le : ∫ t : ℝ, π * t ^ 2 / Real.sinh (π * t) ^ 2 ≤ 2 := by
  have hf := integrable_pi_mul_sq_div_sinh_sq
  have hcompl : (Set.Icc (-1 : ℝ) 1)ᶜ = {t : ℝ | 1 < |t|} := by
    ext t; simp only [mem_compl_iff, mem_Icc, mem_ofPred_eq, ← abs_le, not_le]
  rw [← integral_add_compl measurableSet_Icc hf, hcompl]
  have hmid : ∫ t in Set.Icc (-1 : ℝ) 1, π * t ^ 2 / Real.sinh (π * t) ^ 2 ≤ 2 / π :=
    (setIntegral_mono_on hf.integrableOn (integrableOn_const (by simp)) measurableSet_Icc
      (fun t _ ↦ pi_mul_sq_div_sinh_sq_le_on_Icc t)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; ring)
  have htail : ∫ t in {t : ℝ | (1 : ℝ) < |t|}, π * t ^ 2 / Real.sinh (π * t) ^ 2 ≤
      64 * Real.exp (-π) / π ^ 2 :=
    (setIntegral_mono_on hf.integrableOn
      ((integrable_exp_neg_mul_abs Real.pi_pos).const_mul _).integrableOn
      (hcompl ▸ measurableSet_Icc.compl)
      (fun t ht ↦ pi_mul_sq_div_sinh_sq_le_exp_tail (le_of_lt ht))).trans_eq
      (by rw [integral_const_mul, integral_tail_exp_neg_mul_abs Real.pi_pos (by norm_num),
            mul_one]; ring)
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three; have h1 : Real.exp (-π) ≤ 1 / 8 := by
    have h : 1 + π + π ^ 2 / 2 ≤ Real.exp π := by
      simpa [Finset.sum_range_succ, Nat.factorial] using
        Real.sum_le_exp_of_nonneg Real.pi_pos.le 3
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith only [hpi3, h])
  have htail2 : 64 * Real.exp (-π) / π ^ 2 ≤ 8 / 9 :=
    (show 64 * Real.exp (-π) / π ^ 2 ≤ 64 * (1 / 8) / 9 by gcongr; nlinarith only [hpi3]).trans_eq
      (by norm_num)
  linarith [show 2 / π ≤ 2 / 3 by gcongr]

theorem integrableOn_tail_pi_mul_abs_div_sinh_sq {T : ℝ} (hT : 1 ≤ T) :
    IntegrableOn (fun t : ℝ ↦ π * |t| / Real.sinh (π * t) ^ 2) {t : ℝ | T < |t|} := by
  refine (((integrable_exp_neg_mul_abs Real.pi_pos).const_mul 16).integrableOn).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_norm)] with t ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact pi_mul_abs_div_sinh_sq_le_exp_tail (hT.trans (le_of_lt ht))

theorem integral_tail_pi_mul_abs_div_sinh_sq_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in {t : ℝ | T < |t|}, π * |t| / Real.sinh (π * t) ^ 2 ≤ 20 * Real.exp (-(T / 2)) := by
  refine (setIntegral_mono_on (integrableOn_tail_pi_mul_abs_div_sinh_sq hT)
    ((integrable_exp_neg_mul_abs Real.pi_pos).const_mul 16).integrableOn
    (measurableSet_lt measurable_const measurable_norm)
    (fun _ ht ↦ pi_mul_abs_div_sinh_sq_le_exp_tail (hT.trans ht.le))).trans ?_
  rw [integral_const_mul, integral_tail_exp_neg_mul_abs Real.pi_pos (by linarith),
    show 16 * (2 * Real.exp (-π * T) / π) = (32 / π) * Real.exp (-π * T) by ring]
  exact mul_le_mul ((div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
    (Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])) (Real.exp_nonneg _) (by norm_num)

end Complex
