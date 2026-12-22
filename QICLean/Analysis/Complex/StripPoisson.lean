/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Init.Irreducible
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Strip Poisson kernel, Hirschman bound, derivative limit, and monotone Gronwall

Complex-analysis and real-analysis primitives on `0 < Re z < 1 / 2` for Isaac H. Kim,
*Global Markov property of quantum Gibbs states*, Sections 3–5.
-/

open Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate Real

namespace Complex

/-! ### Elementary `exp` and `sinh` integral bounds -/

private lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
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

private lemma sq_le_sinh_sq (u : ℝ) : u ^ 2 ≤ Real.sinh u ^ 2 := by
  have hnn : ∀ v : ℝ, 0 ≤ v → v ≤ Real.sinh v := fun v hv ↦ by
    have hd : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.sinh t - t) (Real.cosh x - 1) x :=
      fun x ↦ (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    have h := monotone_of_deriv_nonneg (fun x ↦ (hd x).differentiableAt)
      (fun x ↦ by rw [(hd x).deriv]; linarith [Real.one_le_cosh x]) hv
    simp only [Real.sinh_zero, sub_self] at h; linarith
  rcases le_total 0 u with hu | hu
  · exact pow_le_pow_left₀ hu (hnn u hu) 2
  · simpa [Real.sinh_neg] using pow_le_pow_left₀ (by linarith) (hnn (-u) (by linarith)) 2

private lemma cosh_two_mul_sub_one (u : ℝ) : Real.cosh (2 * u) - 1 = 2 * Real.sinh u ^ 2 := by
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

/-! ### Strip Poisson kernel, Herglotz integral, and Hirschman bound -/

/-- The Poisson kernel on `0 < Re z < 1 / 2` evaluated at `x` against the left edge `i * t`. -/
noncomputable def stripPoissonKernel (x t : ℝ) : ℝ :=
  Real.sin (2 * π * x) / (Real.cosh (2 * π * t) - Real.cos (2 * π * x))

private lemma cosh_sub_cos_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) (t : ℝ) :
    0 < Real.cosh (2 * π * t) - Real.cos (2 * π * x) := by
  have hcos : Real.cos (2 * π * x) < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (by positivity : (0 : ℝ) < 2 * π * x)
  linarith [Real.one_le_cosh (2 * π * t)]

theorem stripPoissonKernel_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) (t : ℝ) :
    0 < stripPoissonKernel x t := div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity)
  (by nlinarith [Real.pi_pos])) (cosh_sub_cos_pos hx0 hx1 t)

private noncomputable def stripHolomorphicKernel (z : ℂ) (t : ℝ) : ℂ :=
  2 * I * (1 + exp (2 * ↑π * I * z)) /
    ((exp (2 * ↑π * I * z) - (Real.exp (-2 * π * t) : ℂ)) * ((1 + Real.exp (2 * π * t) : ℝ) : ℂ))

private noncomputable def stripHolomorphicKernelDeriv (z : ℂ) (t : ℝ) : ℂ :=
  4 * ↑π * exp (2 * ↑π * I * z) * ((1 + Real.exp (-2 * π * t) : ℝ) : ℂ) /
    ((exp (2 * ↑π * I * z) - (Real.exp (-2 * π * t) : ℂ)) ^ 2 *
      ((1 + Real.exp (2 * π * t) : ℝ) : ℂ))

private lemma exp_two_pi_I_re_im (z : ℂ) :
    (exp (2 * ↑π * I * z)).re = Real.exp (-2 * π * z.im) * Real.cos (2 * π * z.re) ∧
    (exp (2 * ↑π * I * z)).im = Real.exp (-2 * π * z.im) * Real.sin (2 * π * z.re) := by
  rw [exp_re, exp_im, show (2 * ↑π * I * z).re = -2 * π * z.im by simp [mul_re, mul_im],
    show (2 * ↑π * I * z).im = 2 * π * z.re by simp [mul_re, mul_im]]; exact ⟨rfl, rfl⟩

private lemma stripHolomorphicKernel_denom_ne_zero {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1 / 2)
    (t : ℝ) : exp (2 * ↑π * I * z) - (Real.exp (-2 * π * t) : ℂ) ≠ 0 := by
  intro h; have him := congrArg Complex.im h
  rw [sub_im, (exp_two_pi_I_re_im z).2, ofReal_im, sub_zero, zero_im] at him
  linarith [mul_pos (Real.exp_pos (-2 * π * z.im)) (Real.sin_pos_of_pos_of_lt_pi
    (by positivity : 0 < 2 * π * z.re) (by nlinarith [Real.pi_pos]))]

private lemma stripHolomorphicKernel_re {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1 / 2) (t : ℝ) :
    (stripHolomorphicKernel z t).re = stripPoissonKernel z.re (t - z.im) := by
  set w : ℂ := exp (2 * ↑π * I * z)
  set s : ℝ := Real.exp (-2 * π * t); set sinv : ℝ := Real.exp (2 * π * t)
  have hws : w - (s : ℂ) ≠ 0 := stripHolomorphicKernel_denom_ne_zero hz0 hz1 t
  have h1s : ((1 + sinv : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + sinv).ne'
  have hpc : (s : ℂ) * (sinv : ℂ) = 1 := by
    exact_mod_cast (show s * sinv = 1 by dsimp [s, sinv]; rw [← Real.exp_add]; ring_nf; simp)
  rw [show stripHolomorphicKernel z t = 2 * I * (s : ℂ) / (w - (s : ℂ)) + 2 * I / ↑(1 + sinv) by
      unfold stripHolomorphicKernel; change 2 * I * (1 + w) / ((w - ↑s) * ↑(1 + sinv)) = _
      rw [show (2 : ℂ) * I * (1 + w) = 2 * I * ↑s * ↑(1 + sinv) + 2 * I * (w - ↑s) by
        push_cast; linear_combination -2 * I * hpc, add_div]
      congr 1 <;> field_simp [hws, h1s],
    add_re, show (2 * I / ((1 + sinv : ℝ) : ℂ)).re = 0 by
      rw [show (2 : ℂ) * I / ((1 + sinv : ℝ) : ℂ) = ((2 / (1 + sinv) : ℝ) : ℂ) * I by
        push_cast; ring, mul_I_re, ofReal_im, neg_zero], add_zero, div_re]
  simp only [mul_re, mul_im, re_ofNat, im_ofNat, I_re, I_im, ofReal_re, ofReal_im, sub_re, sub_im,
    mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_add, zero_div]
  set r : ℝ := Real.exp (-2 * π * z.im); set θ : ℝ := 2 * π * z.re
  rw [Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero,
    (exp_two_pi_I_re_im z).1, (exp_two_pi_I_re_im z).2,
    show (r * Real.cos θ - s) * (r * Real.cos θ - s) + r * Real.sin θ * (r * Real.sin θ) =
        2 * r * s * (Real.cosh (2 * π * (t - z.im)) - Real.cos θ) by
      have h1 : r * s * Real.exp (2 * π * (t - z.im)) = r ^ 2 := by
        dsimp [r, s]; rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
      have h2 : r * s * Real.exp (-(2 * π * (t - z.im))) = s ^ 2 := by
        dsimp [r, s]; rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
      rw [Real.cosh_eq]; nlinarith only [h1, h2, Real.cos_sq_add_sin_sq θ]]
  have hr : r ≠ 0 := (Real.exp_pos _).ne'; have hs : s ≠ 0 := (Real.exp_pos _).ne'
  dsimp only [stripPoissonKernel, r, θ]
  field_simp [hr, hs, (cosh_sub_cos_pos hz0 hz1 (t - z.im)).ne']

private lemma stripHolomorphicKernel_loc_bounds {z₀ : ℂ} (hz0 : 0 < z₀.re) (hz1 : z₀.re < 1 / 2) :
    ∃ r > 0, (∀ z ∈ ball z₀ r, 0 < z.re ∧ z.re < 1 / 2) ∧
    ∃ C > 0, ∀ z ∈ ball z₀ r, ∀ t : ℝ,
      ‖stripHolomorphicKernel z t‖ ≤ C * Real.exp (-(2 * π) * |t|) ∧
      ‖stripHolomorphicKernelDeriv z t‖ ≤ C * Real.exp (-(2 * π) * |t|) := by
  set w₀ : ℂ := exp (2 * ↑π * I * z₀); set m : ℝ := w₀.im / 2; set R : ℝ := max (‖w₀‖ + 1) 1
  have hm : 0 < m := by dsimp [m]; rw [(exp_two_pi_I_re_im z₀).2]; exact half_pos (mul_pos
    (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])))
  have hR1 : 1 ≤ R := le_max_right _ _
  have hwc : Continuous (fun z : ℂ ↦ exp (2 * ↑π * I * z)) := by fun_prop
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1 / 2 ∧
      m < (exp (2 * ↑π * I * z)).im ∧ ‖exp (2 * ↑π * I * z)‖ < R} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const (Complex.continuous_im.comp hwc)).inter
          (isOpen_lt (continuous_norm.comp hwc) continuous_const)))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z₀
    ⟨hz0, hz1, by dsimp [m] at hm ⊢; linarith, (lt_add_one ‖w₀‖).trans_le (le_max_left _ _)⟩
  set c : ℝ := min (m / (2 * R + 1)) (1 / 4); set C : ℝ := max (2 * (1 + R) / c) (4 * π * R / c ^ 2)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  refine ⟨r, hr, fun z hz ↦ ⟨(hball hz).1, (hball hz).2.1⟩,
    C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun z hz t ↦ ?_⟩
  obtain ⟨_, _, hw_im_gt, hw_norm_lt⟩ := hball hz
  set w : ℂ := exp (2 * ↑π * I * z)
  set s : ℝ := Real.exp (-2 * π * t); set sinv : ℝ := Real.exp (2 * π * t)
  have hws_low : c * (s + 1) ≤ ‖w - (s : ℂ)‖ := by
    rcases le_or_gt s (2 * R) with hs_le | hs_gt
    · have h1 : c * (s + 1) ≤ m :=
        (mul_le_mul (min_le_left _ _) (show s + 1 ≤ 2 * R + 1 by linarith) (by positivity)
          (by positivity)).trans_eq (by field_simp [show (2 * R + 1 : ℝ) ≠ 0 by positivity])
      have h2 := (le_abs_self (w - (s : ℂ)).im).trans (abs_im_le_norm (w - (s : ℂ)))
      simp only [sub_im, ofReal_im, sub_zero] at h2; linarith
    · have h1 : c * (s + 1) ≤ s / 2 := (mul_le_mul (min_le_right _ _)
        (show s + 1 ≤ 2 * s by linarith) (by positivity) (by norm_num)).trans_eq (by ring)
      have h2 := norm_sub_norm_le (s : ℂ) w
      rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h2; linarith
  have hprod : Real.exp (2 * π * |t|) ≤ (s + 1) * (1 + sinv) := by
    have hss : s * sinv = 1 := by dsimp [s, sinv]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    rw [show (s + 1) * (1 + sinv) = s + sinv + 2 by linear_combination hss]
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0]; linarith [Real.exp_pos (-2 * π * t)]
    · rw [abs_of_nonpos ht0, show 2 * π * -t = -2 * π * t by ring]
      linarith [Real.exp_pos (2 * π * t)]
  have hneg : Real.exp (-(2 * π) * |t|) = (Real.exp (2 * π * |t|))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hden1 : c * Real.exp (2 * π * |t|) ≤ ‖w - (s : ℂ)‖ * (1 + sinv) :=
    ((mul_le_mul_of_nonneg_left hprod hc.le).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right hws_low (by positivity))
  have hn1 : ∀ a : ℝ, 0 ≤ a → ‖((1 + a : ℝ) : ℂ)‖ = 1 + a := fun a ha ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine ⟨?_, ?_⟩
  · unfold stripHolomorphicKernel
    rw [norm_div, norm_mul, norm_mul, norm_mul, hn1 _ (Real.exp_nonneg _), norm_I, mul_one,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hnum : 2 * ‖(1 : ℂ) + w‖ ≤ 2 * (1 + R) := by
      have := norm_add_le (1 : ℂ) w; rw [norm_one] at this; linarith
    exact ((div_le_div₀ (by positivity) hnum (by positivity) hden1).trans_eq
      (by rw [hneg]; field_simp)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · unfold stripHolomorphicKernelDeriv
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hn1 _ (Real.exp_nonneg _),
      hn1 _ (Real.exp_nonneg _), show ‖(4 : ℂ)‖ = 4 by norm_num, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hnum : 4 * π * ‖w‖ * (1 + s) ≤ 4 * π * R * (s + 1) := by rw [add_comm 1 s]; gcongr
    have hden2 : c ^ 2 * (s + 1) * Real.exp (2 * π * |t|) ≤ ‖w - (s : ℂ)‖ ^ 2 * (1 + sinv) :=
      (le_of_eq (by ring)).trans
        ((mul_le_mul hws_low hden1 (by positivity) (norm_nonneg _)).trans_eq (by ring))
    exact ((div_le_div₀ (by positivity) hnum (by positivity) hden2).trans_eq
      (by rw [hneg]; field_simp [show (s + 1 : ℝ) ≠ 0 by positivity])).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

private lemma hasDerivAt_stripHolomorphicKernel {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1 / 2)
    (t : ℝ) :
    HasDerivAt (fun w ↦ stripHolomorphicKernel w t) (stripHolomorphicKernelDeriv z t) z := by
  set a : ℂ := 2 * ↑π * I; set s : ℝ := Real.exp (-2 * π * t)
  set c1 : ℂ := ((1 + Real.exp (2 * π * t) : ℝ) : ℂ)
  have hws : exp (a * z) - (s : ℂ) ≠ 0 := stripHolomorphicKernel_denom_ne_zero hz0 hz1 t
  have h1s : c1 ≠ 0 := by
    dsimp [c1]; exact_mod_cast (by positivity : (0 : ℝ) < 1 + Real.exp (2 * π * t)).ne'
  have hwd : HasDerivAt (fun u : ℂ ↦ exp (a * u)) (exp (a * z) * a) z := by
    simpa [id_eq, mul_one, mul_comm] using ((hasDerivAt_id z).const_mul a).cexp
  refine (((hwd.const_add (1 : ℂ)).const_mul (2 * I)).div
    ((hwd.sub_const (s : ℂ)).mul_const c1) (mul_ne_zero hws h1s)).congr_deriv ?_
  unfold stripHolomorphicKernelDeriv; dsimp only [a, s, c1]
  simp only [ofReal_add, ofReal_one]; field_simp [hws, h1s]; ring_nf; rw [I_sq]; ring

private noncomputable def stripHerglotz (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, stripHolomorphicKernel z t * (g t : ℂ)

private lemma integrable_stripHerglotz_integrand {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ t, 0 ≤ g t) {G : ℝ} (hg_bdd : ∀ t, g t ≤ G) {z : ℂ} (hz0 : 0 < z.re)
    (hz1 : z.re < 1 / 2) : Integrable (fun t : ℝ ↦ stripHolomorphicKernel z t * (g t : ℂ)) := by
  obtain ⟨r, hr, _, C, _, hbounds⟩ := stripHolomorphicKernel_loc_bounds hz0 hz1
  exact ((integrable_exp_neg_mul_abs (by positivity : (0 : ℝ) < 2 * π)).const_mul (C * G)).mono'
    (Measurable.aestronglyMeasurable (by unfold stripHolomorphicKernel; fun_prop))
    (ae_of_all _ fun t ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_nonneg t)]
      exact (mul_le_mul (hbounds z (mem_ball_self hr) t).1 (hg_bdd t) (hg_nonneg t)
        (by positivity)).trans_eq (by ring))

private lemma integrable_stripPoissonKernel {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    Integrable (fun t : ℝ ↦ stripPoissonKernel x t) :=
  (Complex.reCLM.integrable_comp (integrable_stripHerglotz_integrand continuous_const
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (z := (x : ℂ)) (by simpa) (by simpa using hx1))).congr
    (ae_of_all _ fun t ↦ by
      simpa [ofReal_re, ofReal_im] using
        stripHolomorphicKernel_re (z := (x : ℂ)) (by simpa) (by simpa using hx1) t)

theorem integral_stripPoissonKernel {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    ∫ t : ℝ, stripPoissonKernel x t = 1 - 2 * x := by
  set θ := 2 * π * x
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  set F : ℝ → ℝ := fun t ↦ (1 / π) * Real.arctan ((Real.exp (2 * π * t) - Real.cos θ) / Real.sin θ)
  have hderiv : ∀ t : ℝ, HasDerivAt F (stripPoissonKernel x t) t := fun t ↦ by
    have hu : HasDerivAt (fun s ↦ (Real.exp (2 * π * s) - Real.cos θ) / Real.sin θ)
        (2 * π * Real.exp (2 * π * t) / Real.sin θ) t := by
      simpa [id_eq, mul_one, mul_comm] using
        ((((hasDerivAt_id t).const_mul (2 * π)).exp.sub_const (Real.cos θ)).div_const _)
    refine (((Real.hasDerivAt_arctan _).comp t hu).const_mul (1 / π)).congr_deriv ?_
    set E := Real.exp (2 * π * t); have hE : 0 < E := Real.exp_pos _
    rw [show 1 + ((E - Real.cos θ) / Real.sin θ) ^ 2 =
        2 * E * (Real.cosh (2 * π * t) - Real.cos θ) / Real.sin θ ^ 2 by
      rw [Real.cosh_eq, Real.exp_neg]; field_simp [hsin.ne', hE.ne']
      nlinarith only [hE, Real.sin_sq_add_cos_sq θ]]
    dsimp only [stripPoissonKernel, θ]
    field_simp [hsin.ne', hE.ne', (cosh_sub_cos_pos hx0 hx1 t).ne', Real.pi_pos.ne']
  have htop : Tendsto F atTop (𝓝 (1 / 2)) := by
    have hu : Tendsto (fun t : ℝ ↦ (Real.exp (2 * π * t) - Real.cos θ) / Real.sin θ) atTop atTop :=
      ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))).atTop_add
        tendsto_const_nhds).atTop_div_const hsin
    have h := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hu).const_mul (1 / π)
    rwa [show (1 / π) * (π / 2) = 1 / 2 by field_simp [Real.pi_pos.ne']] at h
  have hbot : Tendsto F atBot (𝓝 (2 * x - 1 / 2)) := by
    have hu := ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot
      (by positivity : (0 : ℝ) < 2 * π))).sub (tendsto_const_nhds (x := Real.cos θ))).div_const
      (Real.sin θ)
    have h := (Real.continuous_arctan.continuousAt.tendsto.comp hu).const_mul (1 / π)
    rwa [show Real.arctan ((0 - Real.cos θ) / Real.sin θ) = θ - π / 2 by
      rw [show (0 - Real.cos θ) / Real.sin θ = Real.tan (θ - π / 2) by
        rw [Real.tan_eq_sin_div_cos, show θ - π / 2 = -(π / 2 - θ) by ring,
          Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]; ring]
      exact Real.arctan_tan (by dsimp [θ]; nlinarith only [hx0, Real.pi_pos])
        (by dsimp [θ]; nlinarith [Real.pi_pos]),
      show (1 / π) * (θ - π / 2) = 2 * x - 1 / 2 by dsimp [θ]; field_simp [Real.pi_pos.ne']] at h
  linarith [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    (integrable_stripPoissonKernel hx0 hx1) hbot htop]

private lemma differentiableOn_stripHerglotz {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ t, 0 ≤ g t) {G : ℝ} (hg_bdd : ∀ t, g t ≤ G) :
    DifferentiableOn ℂ (stripHerglotz g) {z : ℂ | 0 < z.re ∧ z.re < 1 / 2} := by
  intro z₀ hz₀
  obtain ⟨r, hr, hball, C, _, hbounds⟩ := stripHolomorphicKernel_loc_bounds hz₀.1 hz₀.2
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun t : ℝ ↦ stripHolomorphicKernel z t * (g t : ℂ)) volume := by
    filter_upwards [ball_mem_nhds z₀ hr] with z hz
    exact (integrable_stripHerglotz_integrand hg_cont hg_nonneg hg_bdd
      (hball z hz).1 (hball z hz).2).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t ↦ stripHolomorphicKernel z t * (g t : ℂ))
    (F' := fun z t ↦ stripHolomorphicKernelDeriv z t * (g t : ℂ))
    (bound := fun t : ℝ ↦ (C * G) * Real.exp (-(2 * π) * |t|)) (ball_mem_nhds z₀ hr) hF_meas
    (integrable_stripHerglotz_integrand hg_cont hg_nonneg hg_bdd hz₀.1 hz₀.2)
    (Measurable.aestronglyMeasurable (by unfold stripHolomorphicKernelDeriv; fun_prop))
    (ae_of_all _ fun t z hz ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_nonneg t)]
      exact (mul_le_mul (hbounds z hz t).2 (hg_bdd t) (hg_nonneg t)
        (by positivity)).trans_eq (by ring))
    ((integrable_exp_neg_mul_abs (by positivity : (0 : ℝ) < 2 * π)).const_mul (C * G))
    (ae_of_all _ fun t z hz ↦ (hasDerivAt_stripHolomorphicKernel (hball z hz).1
      (hball z hz).2 t).mul_const (g t : ℂ))).2.differentiableAt.differentiableWithinAt

private lemma stripHerglotz_re {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ g t)
    {G : ℝ} (hg_bdd : ∀ t, g t ≤ G) {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1 / 2) :
    (stripHerglotz g z).re = ∫ t : ℝ, stripPoissonKernel z.re (t - z.im) * g t := by
  unfold stripHerglotz
  rw [show (∫ t : ℝ, stripHolomorphicKernel z t * (g t : ℂ)).re = Complex.reCLM _ from rfl,
    ← Complex.reCLM.integral_comp_comm
      (integrable_stripHerglotz_integrand hg_cont hg_nonneg hg_bdd hz0 hz1)]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by
    simp [mul_re, stripHolomorphicKernel_re hz0 hz1 t])

private lemma stripPoissonKernel_div_x_le {x t : ℝ} (hx0 : 0 < x) (ht : t ≠ 0) :
    stripPoissonKernel x t / x ≤ π / Real.sinh (π * t) ^ 2 := by
  have hcosh := (mul_assoc (2 : ℝ) π t).symm ▸ cosh_two_mul_sub_one (π * t)
  have hsh := lt_of_lt_of_le (sq_pos_of_ne_zero (mul_ne_zero Real.pi_pos.ne' ht)) (sq_le_sinh_sq _)
  have hden : 2 * Real.sinh (π * t) ^ 2 ≤ Real.cosh (2 * π * t) - Real.cos (2 * π * x) := by
    linarith [Real.cos_le_one (2 * π * x)]
  unfold stripPoissonKernel; rw [div_right_comm]
  exact (div_le_div₀ (by positivity)
    ((div_le_iff₀ hx0).mpr (Real.sin_le (by positivity))) (by positivity) hden).trans_eq (by ring)

private lemma stripPoisson_left_edge_approx {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ t, 0 ≤ g t) {G : ℝ} (hg_bdd : ∀ t, g t ≤ G) {R η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ε₀ < 1 / 2 ∧ ∀ x ∈ Set.Ioo 0 ε₀, ∀ y ∈ Set.Icc (-R) R,
      g y - η ≤ ∫ t : ℝ, stripPoissonKernel x (t - y) * g t := by
  have hG0 : 0 ≤ G := (hg_nonneg 0).trans (hg_bdd 0)
  obtain ⟨δ₀, hδ₀, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (-R - 1) (R + 1))
      hg_cont.continuousOn) (η / 2) (by positivity)
  set δ : ℝ := min δ₀ 1 / 2; set Cδ : ℝ := 2 + 2 / δ ^ 2
  have hδ : 0 < δ := half_pos (lt_min hδ₀ one_pos); have hCδ : 0 < Cδ := by positivity
  refine ⟨min (1 / 4) (η / (2 * (G + 1) * Cδ)), lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num), fun x hx y hy ↦ ?_⟩
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 / 2 := hx.2.trans ((min_le_left _ _).trans_lt (by norm_num))
  rw [show ∫ t : ℝ, stripPoissonKernel x (t - y) * g t = ∫ s, stripPoissonKernel x s * g (s + y) by
    simpa [add_sub_cancel_right] using (MeasureTheory.integral_add_right_eq_self
      (fun t : ℝ ↦ stripPoissonKernel x (t - y) * g t) y).symm]
  have hintK := integrable_stripPoissonKernel hx0 hx1
  have hint_prod : Integrable (fun s : ℝ ↦ stripPoissonKernel x s * g (s + y)) :=
    (hintK.const_mul G).mono'
      (Measurable.aestronglyMeasurable (by unfold stripPoissonKernel; fun_prop))
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (stripPoissonKernel_pos hx0 hx1 s).le (hg_nonneg _)),
          mul_comm G]
        exact mul_le_mul_of_nonneg_left (hg_bdd _) (stripPoissonKernel_pos hx0 hx1 s).le)
  set A := ∫ s in Set.Icc (-δ) δ, stripPoissonKernel x s
  have htail : ∫ s in (Set.Icc (-δ) δ)ᶜ, stripPoissonKernel x s ≤ x * (2 / δ ^ 2) :=
    (setIntegral_mono_on hintK.integrableOn
      (integrable_pi_mul_sq_div_sinh_sq.const_mul (x / δ ^ 2)).integrableOn
      measurableSet_Icc.compl fun s hs ↦ by
        have hs' : δ < |s| := by simpa only [mem_compl_iff, mem_Icc, ← abs_le, not_le] using hs
        have hsq : δ ^ 2 ≤ s ^ 2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ hδ.le hs'.le 2
        have h1 : stripPoissonKernel x s ≤ π / Real.sinh (π * s) ^ 2 * x :=
          (div_le_iff₀ hx0).mp (stripPoissonKernel_div_x_le hx0 fun h ↦ by
            simp [h] at hs'; linarith)
        have h2 : π / Real.sinh (π * s) ^ 2 * x =
            (x / δ ^ 2) * (π * δ ^ 2 / Real.sinh (π * s) ^ 2) := by field_simp [hδ.ne']
        exact h1.trans (h2 ▸ by gcongr)).trans <| by
      rw [integral_const_mul]; exact (mul_le_mul_of_nonneg_left ((setIntegral_le_integral
        integrable_pi_mul_sq_div_sinh_sq (ae_of_all _ fun s ↦ by positivity)).trans
        integral_pi_mul_sq_div_sinh_sq_le) (by positivity)).trans_eq (by ring)
  have h1mA : 1 - A ≤ η / (2 * (G + 1)) := by
    have hxs : x * Cδ ≤ η / (2 * (G + 1)) :=
      (mul_le_mul_of_nonneg_right (hx.2.le.trans (min_le_right _ _)) hCδ.le).trans_eq
        (by field_simp [hCδ.ne', show (G + 1 : ℝ) ≠ 0 by linarith])
    have := (integral_add_compl (s := Set.Icc (-δ) δ) measurableSet_Icc hintK).trans
      (integral_stripPoissonKernel hx0 hx1); dsimp [Cδ] at hxs; linarith
  have hA_le1 : A ≤ 1 := (setIntegral_le_integral hintK
    (ae_of_all _ fun s ↦ (stripPoissonKernel_pos hx0 hx1 s).le)).trans
    (by rw [integral_stripPoissonKernel hx0 hx1]; linarith)
  have hlow : A * (g y - η / 2) ≤ ∫ s in Set.Icc (-δ) δ, stripPoissonKernel x s * g (s + y) := by
    rw [← integral_mul_const]
    refine setIntegral_mono_on (hintK.mul_const _).integrableOn hint_prod.integrableOn
      measurableSet_Icc fun s hs ↦
        mul_le_mul_of_nonneg_left ?_ (stripPoissonKernel_pos hx0 hx1 s).le
    have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith [min_le_right δ₀ 1]
    have hc := hδ_unif (s + y) ⟨by linarith [hs.1, hy.1], by linarith [hs.2, hy.2]⟩
      y ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by
        rw [Real.dist_eq, add_sub_cancel_right]
        exact (abs_le.mpr hs).trans_lt (by dsimp [δ]; linarith [min_le_left δ₀ 1]))
    rw [Real.dist_eq] at hc; linarith [neg_abs_le (g (s + y) - g y)]
  have h1 : g y * (1 - A) ≤ η / 2 := (mul_le_mul (hg_bdd y) h1mA (sub_nonneg.mpr hA_le1) hG0).trans
    (by rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  nlinarith only [hη, hA_le1, hlow, h1,
    setIntegral_le_integral hint_prod (s := Set.Icc (-δ) δ)
    (ae_of_all _ fun s ↦ mul_nonneg (stripPoissonKernel_pos hx0 hx1 s).le (hg_nonneg _))]

private lemma strip_poisson_damped_bound {f : ℂ → ℂ} {g : ℝ → ℝ} {B G x δ : ℝ}
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | 0 < z.re ∧ z.re < 1 / 2})
    (hf_cont : ContinuousOn f {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 / 2})
    (hB : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 → ‖f z‖ ≤ B)
    (hf_right : ∀ t : ℝ, ‖f (1 / 2 + t * I)‖ ≤ 1) (hf_left : ∀ t : ℝ, ‖f (t * I)‖ ≤ Real.exp (g t))
    (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ g t) (hG : ∀ t, g t ≤ G)
    (hx0 : 0 < x) (hx1 : x < 1 / 2) (hδ : 0 < δ) :
    ‖f (x : ℂ) * exp (-stripHerglotz g (x : ℂ))‖ ≤ (1 + δ) * Real.exp (5 * δ / 4) := by
  set B₁ : ℝ := max B 1; set F : ℂ → ℂ := fun z ↦ f z * exp (-stripHerglotz g z)
  have hB₁_ge1 : 1 ≤ B₁ := le_max_right B 1
  have hH_nn : ∀ z : ℂ, 0 < z.re → z.re < 1 / 2 → 0 ≤ (stripHerglotz g z).re := fun z h0 h1 ↦ by
    rw [stripHerglotz_re hg_cont hg_nonneg hG h0 h1]
    exact integral_nonneg fun t ↦ mul_nonneg (stripPoissonKernel_pos h0 h1 _).le (hg_nonneg t)
  set R : ℝ := 1 + 1 / 4 + Real.log B₁ / δ
  have hR_ge1 : 1 ≤ R := by dsimp [R]; linarith [div_nonneg (Real.log_nonneg hB₁_ge1) hδ.le]
  have hR_damp : B₁ * Real.exp (δ / 4 - δ * R ^ 2) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left
      (show 1 / 4 + Real.log B₁ / δ ≤ R ^ 2 by dsimp [R] at hR_ge1 ⊢; nlinarith only) hδ.le
    rw [show δ * (1 / 4 + Real.log B₁ / δ) = δ / 4 + Real.log B₁ by field_simp [hδ.ne']] at h1
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith :
      δ / 4 - δ * R ^ 2 ≤ -Real.log B₁)) (by linarith)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by linarith), mul_inv_cancel₀ (by linarith)])
  obtain ⟨ε₁, hε₁, _, hleft_approx⟩ :=
    stripPoisson_left_edge_approx hg_cont hg_nonneg hG (R := R) hδ
  obtain ⟨ε₂, hε₂, hf_unif⟩ := Metric.uniformContinuousOn_iff.mp
    ((Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc
      (s := Set.Icc (0 : ℝ) (1 / 2)) (t := Set.Icc (-R) R))).uniformContinuousOn_of_continuous
      (hf_cont.mono fun z hz ↦ hz.1)) δ hδ
  have hf_edge : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 → |z.im| ≤ R → ∀ a : ℝ, 0 ≤ a → a ≤ 1 / 2 →
      |z.re - a| < ε₂ → ‖f z‖ ≤ ‖f (a + (z.im : ℂ) * I)‖ + δ := fun z h0 h1 him a ha0 ha1 hd ↦ by
    have h1 := hf_unif z ⟨⟨h0, h1⟩, abs_le.mp him⟩ (a + (z.im : ℂ) * I)
      ⟨⟨by simpa using ha0, by simpa using ha1⟩, by simpa using abs_le.mp him⟩ (by
        rw [Complex.dist_eq, show z - (a + (z.im : ℂ) * I) = ((z.re - a : ℝ) : ℂ) by
          apply Complex.ext <;> simp, Complex.norm_real, Real.norm_eq_abs]; exact hd)
    rw [dist_eq_norm] at h1; linarith [norm_sub_norm_le (f z) (f (a + (z.im : ℂ) * I))]
  set ε : ℝ := min (min ε₁ ε₂) (min x (1 / 2 - x)) / 2
  have hm_pos := lt_min (lt_min hε₁ hε₂) (lt_min hx0 (sub_pos.mpr hx1))
  have hε : 0 < ε := half_pos hm_pos
  have ⟨⟨hε_lt₁, hε_lt₂⟩, hε_ltx, hε_r⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < x ∧ ε < 1 / 2 - x := by
    simpa only [lt_min_iff] using half_lt_self hm_pos
  set Φ : ℂ → ℂ := fun z ↦ F z * exp ((δ : ℂ) * z ^ 2); set M : ℝ := (1 + δ) * Real.exp (5 * δ / 4)
  have hdamp_norm : ∀ z : ℂ, ‖exp ((δ : ℂ) * z ^ 2)‖ = Real.exp (δ * (z.re ^ 2 - z.im ^ 2)) :=
    fun z ↦ by rw [Complex.norm_exp]; congr 1; simp [sq, mul_re, mul_im]
  have hdamp_strip : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 →
      ‖exp ((δ : ℂ) * z ^ 2)‖ ≤ Real.exp (δ / 4) := fun z h0 h1 ↦ by
    rw [hdamp_norm]; exact Real.exp_le_exp.mpr
      (by nlinarith only [hδ, show z.re ^ 2 ≤ 1 / 4 by nlinarith])
  have hF_bd : ∀ z : ℂ, 0 < z.re → z.re < 1 / 2 → ‖F z‖ ≤ B₁ := fun z hz0 hz1 ↦ by
    dsimp [F]; rw [norm_mul, Complex.norm_exp, neg_re]
    exact (mul_le_mul ((hB z hz0.le hz1.le).trans (le_max_left B 1))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hH_nn z hz0 hz1)))
      (Real.exp_nonneg _) (by linarith)).trans_eq (mul_one _)
  have htail : ∀ z : ℂ, 0 < z.re → z.re < 1 / 2 → R < |z.im| → ‖Φ z‖ ≤ M := fun z hz0 hz1 him ↦ by
    dsimp [Φ]; rw [norm_mul, hdamp_norm]
    have hR2 : R ^ 2 ≤ z.im ^ 2 := by nlinarith [sq_abs z.im]
    have h1 := (mul_le_mul (hF_bd z hz0 hz1) (Real.exp_le_exp.mpr (show δ * (z.re ^ 2 - z.im ^ 2) ≤
      δ / 4 - δ * R ^ 2 by nlinarith [show z.re ^ 2 ≤ 1 / 4 by nlinarith]))
      (Real.exp_nonneg _) (by linarith)).trans hR_damp
    have := Real.one_le_exp (show 0 ≤ 5 * δ / 4 by positivity); dsimp [M]; nlinarith
  have hcl_sub : closure (HadamardThreeLines.verticalStrip ε (1 / 2 - ε)) ⊆
      {z : ℂ | 0 < z.re ∧ z.re < 1 / 2} :=
    (closure_minimal (t := HadamardThreeLines.verticalClosedStrip ε (1 / 2 - ε))
      (fun z (hz : z ∈ HadamardThreeLines.verticalStrip ε (1 / 2 - ε)) ↦ ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re continuous_const))).trans
      fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hΦ_diff : DifferentiableOn ℂ Φ {z : ℂ | 0 < z.re ∧ z.re < 1 / 2} :=
    (hf_diff.mul (differentiableOn_stripHerglotz hg_cont hg_nonneg hG).neg.cexp).mul
      ((((differentiable_id.pow 2).const_mul (δ : ℂ)).cexp).differentiableOn)
  have hBdd : BddAbove ((norm ∘ Φ) '' HadamardThreeLines.verticalClosedStrip ε (1 / 2 - ε)) :=
    ⟨B₁ * Real.exp (δ / 4), by
      rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩; change ‖F z * exp ((δ : ℂ) * z ^ 2)‖ ≤ _; rw [norm_mul]
      exact mul_le_mul (hF_bd z (by linarith) (by linarith))
        (hdamp_strip z (by linarith) (by linarith)) (norm_nonneg _) (by linarith)⟩
  have hleft : ∀ z ∈ re ⁻¹' {ε}, ‖Φ z‖ ≤ M := fun z (hre : z.re = ε) ↦ by
    have ⟨hz0, hz1⟩ : 0 < z.re ∧ z.re < 1 / 2 := ⟨by linarith, by linarith⟩
    rcases le_or_gt |z.im| R with him | him
    · have hf_cl : ‖f z‖ ≤ Real.exp (g z.im) + δ := by
        have h := hf_edge z hz0.le hz1.le him 0 le_rfl (by norm_num) (by simpa [hre, abs_of_pos hε])
        simp only [ofReal_zero, zero_add] at h; linarith [hf_left z.im]
      have hu_low : g z.im - δ ≤ (stripHerglotz g z).re := by
        rw [stripHerglotz_re hg_cont hg_nonneg hG hz0 hz1, hre]
        exact hleft_approx ε ⟨hε, hε_lt₁⟩ z.im (abs_le.mp him)
      have hF_le : ‖F z‖ ≤ (1 + δ) * Real.exp δ := by
        dsimp [F]; rw [norm_mul, Complex.norm_exp, neg_re]
        have h1 := mul_le_mul hf_cl (Real.exp_le_exp.mpr (by linarith :
          -(stripHerglotz g z).re ≤ -g z.im + δ)) (Real.exp_nonneg _) (by positivity)
        have h2 : (Real.exp (g z.im) + δ) * Real.exp (-g z.im + δ) =
            (1 + δ * Real.exp (-g z.im)) * Real.exp δ := by
          rw [Real.exp_add, add_mul, ← mul_assoc, ← Real.exp_add]; simp; ring
        rw [h2] at h1; have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hg_nonneg z.im))
        exact h1.trans (by gcongr; nlinarith)
      refine (norm_mul _ _).le.trans ((mul_le_mul hF_le (hdamp_strip z hz0.le hz1.le)
        (norm_nonneg _) (by positivity)).trans_eq ?_)
      dsimp [M]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    · exact htail z hz0 hz1 him
  have hright : ∀ z ∈ re ⁻¹' {1 / 2 - ε}, ‖Φ z‖ ≤ M := fun z (hre : z.re = 1 / 2 - ε) ↦ by
    have ⟨hz0, hz1⟩ : 0 < z.re ∧ z.re < 1 / 2 := ⟨by linarith, by linarith⟩
    rcases le_or_gt |z.im| R with him | him
    · have hf_cl : ‖f z‖ ≤ 1 + δ := by
        have h := hf_edge z hz0.le hz1.le him (1 / 2) (by norm_num) le_rfl (by
          rw [hre, show 1 / 2 - ε - 1 / 2 = -ε by ring, abs_neg, abs_of_pos hε]; exact hε_lt₂)
        simp only [ofReal_div, ofReal_one, ofReal_ofNat] at h; linarith [hf_right z.im]
      have hF_le : ‖F z‖ ≤ 1 + δ := by
        dsimp [F]; rw [norm_mul, Complex.norm_exp, neg_re]
        exact (mul_le_mul hf_cl (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hH_nn z hz0 hz1)))
          (Real.exp_nonneg _) (by linarith)).trans_eq (mul_one _)
      exact (norm_mul _ _).le.trans ((mul_le_mul hF_le (hdamp_strip z hz0.le hz1.le)
        (norm_nonneg _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)))
    · exact htail z hz0 hz1 him
  have h3 := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (z := (x : ℂ))
    (by linarith) ⟨by simpa using hε_ltx.le, by simpa using (show x ≤ 1 / 2 - ε by linarith)⟩
    ⟨hΦ_diff.mono (subset_closure.trans hcl_sub), (hΦ_diff.mono hcl_sub).continuousOn⟩
    hBdd hleft hright
  rw [← Real.rpow_add (by positivity : 0 < M), sub_add_cancel, Real.rpow_one] at h3
  dsimp [Φ] at h3; rw [norm_mul, hdamp_norm] at h3
  simp only [ofReal_re, ofReal_im, sq, mul_zero, sub_zero] at h3
  nlinarith [Real.one_le_exp (show 0 ≤ δ * (x * x) by positivity), norm_nonneg (F (x : ℂ))]

theorem strip_poisson_log_norm_le {f : ℂ → ℂ} {g : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | 0 < z.re ∧ z.re < 1 / 2})
    (hf_cont : ContinuousOn f {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 / 2})
    (hf_bdd : ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 → ‖f z‖ ≤ B)
    (hf_right : ∀ t : ℝ, ‖f (1 / 2 + t * I)‖ ≤ 1) (hf_left : ∀ t : ℝ, ‖f (t * I)‖ ≤ Real.exp (g t))
    (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ g t) (hg_bdd : ∃ G : ℝ, ∀ t, g t ≤ G)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    Real.log ‖f (x : ℂ)‖ ≤ ∫ t : ℝ, stripPoissonKernel x t * g t := by
  by_cases hfx : f (x : ℂ) = 0
  · rw [hfx, norm_zero, Real.log_zero]
    exact integral_nonneg fun t ↦ mul_nonneg (stripPoissonKernel_pos hx0 hx1 t).le (hg_nonneg t)
  obtain ⟨B, hB⟩ := hf_bdd; obtain ⟨G, hG⟩ := hg_bdd
  have hF_le_one : ‖f (x : ℂ) * exp (-stripHerglotz g (x : ℂ))‖ ≤ 1 := by
    have hc : Continuous (fun δ : ℝ ↦ (1 + δ) * Real.exp (5 * δ / 4)) := by fun_prop
    exact ge_of_tendsto (show Tendsto (fun δ : ℝ ↦ (1 + δ) * Real.exp (5 * δ / 4)) (𝓝[>] 0) (𝓝 1)
      by simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact strip_poisson_damped_bound hf_diff hf_cont hB hf_right hf_left
        hg_cont hg_nonneg hG hx0 hx1 hδ)
  rw [norm_mul, Complex.norm_exp, neg_re, stripHerglotz_re hg_cont hg_nonneg hG (by simpa)
    (by simpa using hx1)] at hF_le_one
  simp only [ofReal_re, ofReal_im, sub_zero] at hF_le_one
  set u := ∫ t : ℝ, stripPoissonKernel x t * g t
  have hnorm_le : ‖f (x : ℂ)‖ ≤ Real.exp u := by
    simpa [mul_assoc, ← Real.exp_add] using
      mul_le_mul_of_nonneg_right hF_le_one (Real.exp_nonneg u)
  exact (Real.log_le_log (norm_pos_iff.mpr hfx) hnorm_le).trans_eq (Real.log_exp u)

/-! ### Boundary derivative limit at `0` -/

theorem integrable_pi_div_sinh_sq_mul {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ t, 0 ≤ g t) (hg_bdd : ∃ G : ℝ, ∀ t, g t ≤ G)
    (hg_quad : ∃ C > 0, ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → g t ≤ C * t ^ 2) :
    Integrable (fun t : ℝ ↦ (π / Real.sinh (π * t) ^ 2) * g t) := by
  obtain ⟨G, hG⟩ := hg_bdd; obtain ⟨C, hC, δ, hδ, hquad⟩ := hg_quad
  refine (integrable_pi_mul_sq_div_sinh_sq.const_mul (max C (G / δ ^ 2))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hg_nonneg t))]
  have hgt : g t ≤ max C (G / δ ^ 2) * t ^ 2 := by
    rcases le_or_gt |t| δ with ht | ht
    · exact (hquad t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg t))
    · have htsq : δ ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ hδ.le ht.le 2
      have hG0 : 0 ≤ G := (hg_nonneg 0).trans (hG 0)
      exact ((hG t).trans_eq (div_mul_cancel₀ G (pow_ne_zero 2 hδ.ne')).symm).trans <|
        (mul_le_mul_of_nonneg_left htsq (by positivity)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg t))
  exact (mul_le_mul_of_nonneg_left hgt (by positivity)).trans_eq (by ring)

theorem strip_deriv_le_sinh_integral {f : ℂ → ℂ} {g : ℝ → ℝ} {d : ℂ}
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | 0 < z.re ∧ z.re < 1 / 2})
    (hf_cont : ContinuousOn f {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 / 2})
    (hf_bdd : ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 → ‖f z‖ ≤ B)
    (hf_right : ∀ t : ℝ, ‖f (1 / 2 + t * I)‖ ≤ 1) (hf_left : ∀ t : ℝ, ‖f (t * I)‖ ≤ Real.exp (g t))
    (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ g t) (hg_bdd : ∃ G : ℝ, ∀ t, g t ≤ G)
    (hf0 : f 0 = 1) (hd : HasDerivAt f d 0) (_hd_im : d.im = 0)
    (hg_quad : ∃ C > 0, ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → g t ≤ C * t ^ 2) :
    d.re ≤ ∫ t : ℝ, (π / Real.sinh (π * t) ^ 2) * g t := by
  have hsub_ne : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x (hx : 0 < x) ↦ hx.ne'
  have hIoo := Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)
  have hlhs : Tendsto (fun x : ℝ ↦ Real.log ‖f (x : ℂ)‖ / x) (𝓝[>] 0) (𝓝 d.re) := by
    have hfr : HasDerivAt (fun x : ℝ ↦ f (x : ℂ)) d 0 := by simpa using hd.comp_ofReal
    set N : ℝ → ℝ := fun x ↦ (f (x : ℂ)).re * (f (x : ℂ)).re + (f (x : ℂ)).im * (f (x : ℂ)).im
    have hN : HasDerivAt N (2 * d.re) 0 := by
      have hre := reCLM.hasFDerivAt.comp_hasDerivAt 0 hfr
      have him := imCLM.hasFDerivAt.comp_hasDerivAt 0 hfr
      refine ((hre.mul hre).add (him.mul him)).congr_deriv (by simp [hf0]; ring)
    have hlogN : HasDerivAt (fun x : ℝ ↦ (1 / 2) * Real.log (N x)) d.re 0 := by
      convert (hN.log (by simp [N, hf0])).const_mul (1 / 2 : ℝ) using 1; simp [N, hf0]
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hlogN).mono_left
      (nhdsWithin_mono 0 hsub_ne)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp only [zero_add, smul_eq_mul, show N 0 = 1 by simp [N, hf0], Real.log_one, mul_zero,
      sub_zero]
    rw [show ‖f (x : ℂ)‖ = Real.sqrt (N x) by rw [Complex.norm_def, Complex.normSq_apply],
      Real.log_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]; ring
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  have hrhs : Tendsto (fun x : ℝ ↦ ∫ t : ℝ, (stripPoissonKernel x t / x) * g t)
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, (π / Real.sinh (π * t) ^ 2) * g t)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ (π / Real.sinh (π * t) ^ 2) * g t)
      (by filter_upwards [hIoo] with x _
          exact Measurable.aestronglyMeasurable (by unfold stripPoissonKernel; fun_prop))
      (by filter_upwards [hIoo] with x hx; filter_upwards [hne] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg
            (div_nonneg (stripPoissonKernel_pos hx.1 hx.2 t).le hx.1.le) (hg_nonneg t))]
          exact mul_le_mul_of_nonneg_right (stripPoissonKernel_div_x_le hx.1 ht) (hg_nonneg t))
      (integrable_pi_div_sinh_sq_mul hg_cont hg_nonneg hg_bdd hg_quad) ?_
    filter_upwards [hne] with t ht
    have hsp := (sq_pos_of_ne_zero (mul_ne_zero Real.pi_pos.ne' ht)).trans_le (sq_le_sinh_sq _)
    have hsin : Tendsto (fun x : ℝ ↦ Real.sin (2 * π * x) / x) (𝓝[>] 0) (𝓝 (2 * π)) := by
      have hd0 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * π * x)) (2 * π) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * π)).sin
      simpa [div_eq_inv_mul, smul_eq_mul] using
        (hasDerivAt_iff_tendsto_slope_zero.mp hd0).mono_left (nhdsWithin_mono 0 hsub_ne)
    have hden : Tendsto (fun x : ℝ ↦ Real.cosh (2 * π * t) - Real.cos (2 * π * x))
        (𝓝[>] 0) (𝓝 (2 * Real.sinh (π * t) ^ 2)) := by
      have hcosh := (mul_assoc (2 : ℝ) π t).symm ▸ cosh_two_mul_sub_one (π * t)
      simpa [hcosh] using ((by fun_prop : Continuous fun x : ℝ ↦ Real.cosh (2 * π * t) -
        Real.cos (2 * π * x)).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    convert ((hsin.div hden (by positivity)).mul_const (g t)).congr
      (f₂ := fun x ↦ stripPoissonKernel x t / x * g t)
      (fun x ↦ by simp only [Pi.div_apply, stripPoissonKernel]; ring) using 2; ring
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [hIoo] with x hx
  refine (div_le_div_of_nonneg_right (strip_poisson_log_norm_le hf_diff hf_cont hf_bdd hf_right
    hf_left hg_cont hg_nonneg hg_bdd hx.1 hx.2) hx.1.le).trans_eq ?_
  rw [← integral_div]; exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)

/-! ### Monotone Gronwall inequality -/

theorem monotone_gronwall_le_exp {T B : ℝ} (hT : 0 ≤ T) {G φ : ℝ → ℝ}
    (hG_mono : MonotoneOn G (Set.Icc 0 T)) (hG_bdd : ∀ t ∈ Set.Icc 0 T, G t ≤ B)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 T)) (hφ_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ φ t)
    (hgron : ∀ t ∈ Set.Icc 0 T, G t ≤ 1 + ∫ s in (0 : ℝ)..t, φ s * G s) :
    ∀ t ∈ Set.Icc 0 T, G t ≤ Real.exp (∫ s in (0 : ℝ)..t, φ s) := by
  set Φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, φ s
  set ψ : ℕ → ℝ → ℝ := fun k s ↦ Φ s ^ k / (k.factorial : ℝ)
  have hsub {t : ℝ} (ht : t ∈ Icc 0 T) : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hφ_int : ∀ t ∈ Set.Icc 0 T, IntervalIntegrable φ volume 0 t := fun t ht ↦
    (hφ_cont.mono (by rw [Set.uIcc_of_le ht.1]; exact hsub ht)).intervalIntegrable
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T) := by
    simpa [Φ, Set.uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' (hφ_int T ⟨hT, le_rfl⟩) left_mem_uIcc
  have hint_k : ∀ (k : ℕ) {t : ℝ}, t ∈ Set.Icc 0 T →
      IntervalIntegrable (fun s ↦ φ s * ψ k s) volume 0 t := fun k t ht ↦
    ((hφ_cont.mono (hsub ht)).mul
      (((hΦ_cont.mono (hsub ht)).pow k).div_const _)).intervalIntegrable_of_Icc ht.1
  have hΦ_pow : ∀ (k : ℕ) {t : ℝ}, t ∈ Set.Icc 0 T →
      ∫ s in (0 : ℝ)..t, φ s * ψ k s = ψ (k + 1) t := fun k t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [ψ, Φ]
    · have hI := Set.Ioo_subset_Icc_self.trans (hsub ht)
      have hF_d : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (ψ (k + 1)) (φ s * ψ k s) s := fun s hs ↦ by
        have hΦ_d : HasDerivAt Φ (φ s) s := intervalIntegral.integral_hasDerivAt_right
          (hφ_int s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
          ((hφ_cont.mono hI).stronglyMeasurableAtFilter isOpen_Ioo s hs)
          (hφ_cont.continuousAt (mem_nhds_iff.mpr ⟨Set.Ioo 0 t, hI, isOpen_Ioo, hs⟩))
        convert (hΦ_d.pow (k + 1)).div_const ((k + 1).factorial : ℝ) using 1
        dsimp [ψ]; rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
      simpa [ψ, Φ] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (((hΦ_cont.mono (hsub ht)).pow (k + 1)).div_const _) hF_d (hint_k k ht)
  set M : ℝ := max B 0
  have hpicard : ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Icc 0 T →
      G t ≤ (∑ k ∈ Finset.range n, ψ k t) + M * ψ n t := by
    intro n; induction n with
    | zero => intro t ht; have h : G t ≤ M := (hG_bdd t ht).trans (le_max_left B 0); simpa [ψ]
    | succ n ih =>
      intro t ht
      have hsum : ∀ S : Finset ℕ, IntervalIntegrable (fun s ↦ ∑ k ∈ S, φ s * ψ k s) volume 0 t ∧
          ∫ s in (0 : ℝ)..t, ∑ k ∈ S, φ s * ψ k s = ∑ k ∈ S, ψ (k + 1) t := fun S ↦
        Finset.induction_on S (by simp) fun a S ha hS ↦ by
          simp_rw [Finset.sum_insert ha]; exact ⟨(hint_k a ht).add hS.1,
            by rw [intervalIntegral.integral_add (hint_k a ht) hS.1, hΦ_pow a ht, hS.2]⟩
      set S := Finset.range n
      have hle := intervalIntegral.integral_mono_on ht.1
        (((hG_mono.mono (Set.uIcc_of_le ht.1 ▸ hsub ht)).intervalIntegrable).continuousOn_mul
          (Set.uIcc_of_le ht.1 ▸ hφ_cont.mono (hsub ht)))
        ((hsum S).1.add ((hint_k n ht).const_mul M)) fun s hs ↦ by
          rw [show (∑ k ∈ S, φ s * ψ k s) + M * (φ s * ψ n s) =
              φ s * ((∑ k ∈ S, ψ k s) + M * ψ n s) by rw [mul_add, Finset.mul_sum]; ring]
          exact mul_le_mul_of_nonneg_left (ih ⟨hs.1, hs.2.trans ht.2⟩)
            (hφ_nonneg s ⟨hs.1, hs.2.trans ht.2⟩)
      rw [intervalIntegral.integral_add (hsum S).1 ((hint_k n ht).const_mul M), (hsum S).2,
        intervalIntegral.integral_const_mul, hΦ_pow n ht] at hle
      have hsucc : 1 + ∑ k ∈ S, ψ (k + 1) t = ∑ k ∈ Finset.range (n + 1), ψ k t := by
        rw [Finset.sum_range_succ']; simp [ψ, S, add_comm]
      linarith [hgron t ht]
  intro t ht
  have hsum : HasSum (fun k : ℕ ↦ ψ k t) (Real.exp (Φ t)) :=
    Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (Φ t)
  exact ge_of_tendsto (by
      simpa using hsum.tendsto_sum_nat.add (hsum.summable.tendsto_atTop_zero.const_mul M))
    (Eventually.of_forall fun n ↦ hpicard n ht)

end Complex
