/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating a phase error with polynomial and covariance bounds

The interaction picture removes the oscillation exactly. Keeping
the time dependence of both residuals saves factors two and three
in the first and second order terms. For a covariance estimate
one can instead compare with a moving quadratic barrier.
-/

public section

namespace Complex

private theorem exists_phase_frame {χ χ' : ℝ → ℂ} {z : ℂ} (a : ℝ)
    (h0 : χ 0 = z) (hχ : ∀ t, HasDerivAt χ (χ' t) t) :
    ∃ F F' : ℝ → ℂ, F 0 = 0 ∧ (∀ t, HasDerivAt F (F' t) t) ∧
      (∀ t, ‖F t‖ = ‖χ t - Complex.exp (t * a * Complex.I) * z‖) ∧
      ∀ t, ‖F' t‖ = ‖χ' t - Complex.I * a * χ t‖ := by
  have hexp (t : ℝ) : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(t * a * Complex.I)))
      (Complex.exp (-(t * a * Complex.I)) * -(a * Complex.I)) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) * a * Complex.I)) (-(a * Complex.I)) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp.mul_const (a : ℂ)).mul_const Complex.I).fun_neg
    exact h1.cexp
  have hnorm (t : ℝ) : ‖Complex.exp (-(t * a * Complex.I))‖ = 1 := by
    rw [show -((t : ℂ) * a * Complex.I) = ((-(t * a) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let F (t : ℝ) := Complex.exp (-(t * a * Complex.I)) * χ t - z
  have hd (t : ℝ) : HasDerivAt F
      (Complex.exp (-(t * a * Complex.I)) * (χ' t - Complex.I * a * χ t)) t := by
    refine (((hexp t).mul (hχ t)).sub_const z).congr_deriv ?_
    ring
  refine ⟨F, _, by simp [F, h0], hd, fun s ↦ ?_, fun t ↦ ?_⟩
  · have h1 : χ s - Complex.exp (s * a * Complex.I) * z =
        Complex.exp (s * a * Complex.I) * F s := by
      unfold F
      rw [mul_sub, ← mul_assoc, ← Complex.exp_add]
      simp
    rw [h1, norm_mul, show ‖Complex.exp (s * a * Complex.I)‖ = 1 by
      rw [show (s : ℂ) * a = ((s * a : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I], one_mul]
  rw [norm_mul, hnorm, one_mul]

/-- A perturbed scalar phase over a finite interval. Use the integral
of the error polynomial without requiring a continuous derivative. -/
theorem norm_sub_exp_le_of_quadratic {χ χ' : ℝ → ℂ} {a p q r s : ℝ}
    (h0 : χ 0 = 1) (hχ : ∀ t, HasDerivAt χ (χ' t) t) (hs : 0 ≤ s)
    (h : ∀ t ∈ Set.Icc 0 s, ‖χ' t - Complex.I * a * χ t‖ ≤ p + q * t + r * t ^ 2) :
    ‖χ s - Complex.exp (s * a * Complex.I)‖ ≤ p * s + q / 2 * s ^ 2 + r / 3 * s ^ 3 := by
  obtain ⟨F, F', hF, hd, he, he'⟩ := exists_phase_frame a h0 hχ
  let B (t : ℝ) := p * t + q / 2 * t ^ 2 + r / 3 * t ^ 3
  have hB (t : ℝ) : HasDerivAt B (p + q * t + r * t ^ 2) t := by
    have ht := hasDerivAt_id' t
    refine (((ht.const_mul p).add ((ht.pow 2).const_mul (q / 2))).add
      ((ht.pow 3).const_mul (r / 3))).congr_deriv ?_
    norm_num
    ring
  simp only [mul_one] at he
  rw [← he]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ (hd t).hasDerivWithinAt)
    (by simp [B, hF]) hB (fun t ht ↦ ?_) (Set.right_mem_Icc.mpr hs)
  rw [he']
  exact h t (Set.Ico_subset_Icc_self ht)

private theorem sqrt_barrier {F F' : ℝ → ℂ} {p q s v : ℝ}
    (h0 : F 0 = 0) (hd : ∀ t, HasDerivAt F (F' t) t)
    (hs : 0 ≤ s) (hp : 0 ≤ p) (hq : 0 ≤ q) (hv : 0 ≤ v)
    (h : ∀ t ∈ Set.Icc 0 s, ‖F' t‖ ≤ p + q * √(v + 2 * ‖F t‖)) :
    ‖F s‖ ≤ ((√(v + 2 * p * s) + q * s) ^ 2 - v) / 2 := by
  have key (r : ℝ) (hr : p < r) : ‖F s‖ ≤ ((√(v + 2 * r * s) + q * s) ^ 2 - v) / 2 := by
    have hr₀ := hp.trans hr.le
    let c := √(v + 2 * r * s)
    let B (t : ℝ) := r * t + q * c * t + q ^ 2 / 2 * t ^ 2
    have hB (t : ℝ) : HasDerivAt B (r + q * (c + q * t)) t := by
      have ht := hasDerivAt_id' t
      refine (((ht.const_mul r).add (ht.const_mul (q * c))).add
        ((ht.pow 2).const_mul (q ^ 2 / 2))).congr_deriv ?_
      norm_num
      ring
    have hc : c ^ 2 = v + 2 * r * s := Real.sq_sqrt (by positivity)
    have hB' (t : ℝ) (ht : t ∈ Set.Ico 0 s) (he : ‖F t‖ = B t) :
        ‖F' t‖ < r + q * (c + q * t) := by
      have ht₀ := ht.1
      refine (h t (Set.Ico_subset_Icc_self ht)).trans_lt
        (add_lt_add_of_lt_of_le hr (mul_le_mul_of_nonneg_left ?_ hq))
      rw [he]
      refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩
      · unfold c; positivity
      unfold B
      linarith [mul_le_mul_of_nonneg_left ht.2.le hr₀]
    refine (image_norm_le_of_norm_deriv_right_lt_deriv_boundary
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ (hd t).hasDerivWithinAt)
      (by simp [B, h0]) hB hB' (Set.right_mem_Icc.mpr hs)).trans_eq ?_
    change B s = ((c + q * s) ^ 2 - v) / 2
    unfold B
    linarith
  have hc : ContinuousAt (fun r : ℝ ↦ ((√(v + 2 * r * s) + q * s) ^ 2 - v) / 2) p := by fun_prop
  exact ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi p)))
    (Filter.eventually_of_mem self_mem_nhdsWithin key)

/-- A scalar phase controlled by a covariance with a unitary.
When `p = v = 0` the leading constant `1/2` in the quadratic error
is attained to second order by `cos (q t)`. -/
theorem norm_sub_exp_le_of_covariance {χ χ' : ℝ → ℂ} {a p q s v : ℝ} {z : ℂ}
    (h0 : χ 0 = z) (hz : ‖z‖ ≤ 1) (hsq : 1 - ‖z‖ ^ 2 ≤ v) (hχ : ∀ t, HasDerivAt χ (χ' t) t)
    (hs : 0 ≤ s) (hp : 0 ≤ p) (hq : 0 ≤ q) (hv : 0 ≤ v)
    (h : ∀ t ∈ Set.Icc 0 s, ‖χ' t - Complex.I * a * χ t‖ ≤ p + q * √(1 - ‖χ t‖ ^ 2)) :
    ‖χ s - Complex.exp (s * a * Complex.I) * z‖ ≤ ((√(v + 2 * p * s) + q * s) ^ 2 - v) / 2 := by
  obtain ⟨F, F', hF, hd, he, he'⟩ := exists_phase_frame a h0 hχ
  rw [← he]
  refine sqrt_barrier hF hd hs hp hq hv fun t ht ↦ ?_
  rw [he', he]
  refine (h t ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt ?_) hq))
  have hn := norm_sub_norm_le (Complex.exp (t * a * Complex.I) * z) (χ t)
  rw [norm_mul, show ‖Complex.exp (t * a * Complex.I)‖ = 1 by
    rw [show (t : ℂ) * a = ((t * a : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I], one_mul, norm_sub_rev] at hn
  have hh := (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hz)
  linarith [sq_nonneg (‖z‖ - ‖χ t‖)]

end Complex
