/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.SineStrip
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import QICLean.Analysis.Calculus.AngularIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exponential clustering by analytic continuation

For spectral separation `η` and real-time growth `v` the retained fraction of the
spatial exponent is `η / sqrt (η² + v²)`. Integrating only over a finite time
window allows the same argument to be used with a light cone. All estimates hold
for Banach-space-valued functions and have absolute constants.
-/

@[expose] public section

open Real Set
open scoped Topology

namespace SineStrip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : ℂ → E} {D p q r x y : ℝ}
variable {η v B C T : ℝ}

/-- Fraction of the spatial exponent preserved by the sine-strip contour. -/
noncomputable def stripPower (η v : ℝ) : ℝ := η / √(η ^ 2 + v ^ 2)

theorem stripPower_pos (hη : 0 < η) (v : ℝ) : 0 < stripPower η v := by
  unfold stripPower
  positivity

theorem stripPower_le_one (hη : 0 < η) (v : ℝ) : stripPower η v ≤ 1 := by
  unfold stripPower
  exact (div_le_one (by positivity)).mpr (le_sqrt_of_sq_le (by linarith [sq_nonneg v]))

/-- At the balancing time the spectral damping equals the fractional power
of the original amplitude. -/
theorem balance_time (hη : 0 < η) (hC : 0 < C) (hC' : C ≤ 1) (v : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ C * exp (T * √(η ^ 2 + v ^ 2)) = 1 ∧
      exp (-(T * η)) = C ^ stripPower η v := by
  let ρ := √(η ^ 2 + v ^ 2)
  have hp : 0 < ρ := by unfold ρ; positivity
  refine ⟨-log C / ρ, div_nonneg (neg_nonneg.mpr (log_nonpos hC.le hC')) hp.le, ?_, ?_⟩
  · change C * exp (-log C / ρ * ρ) = 1
    rw [div_mul_cancel₀ _ hp.ne', exp_neg, exp_log hC, mul_inv_cancel₀ hC.ne']
  rw [rpow_def_of_pos hC]
  congr 1
  unfold ρ stripPower
  ring

/-- Convert finite-window estimates into a power law. This also covers zero
amplitude by continuity, and large amplitudes by the unweighted estimate. -/
theorem le_stripPower_of_windows (hη : 0 < η) (hC : 0 ≤ C) (hD : 0 ≤ D) (h₀ : x ≤ D)
    (h : ∀ T : ℝ, 0 < T → C * exp (T * √(η ^ 2 + v ^ 2)) ≤ 1 → x ≤ D * exp (-(T * η))) :
    x ≤ D * C ^ stripPower η v := by
  have hθ := stripPower_pos hη v
  have hlim := (show Filter.Tendsto (fun x : ℝ ↦ x) (𝓝[>] C) (𝓝 C) from
    nhdsWithin_le_nhds).rpow_const (Or.inr hθ.le)
  refine ge_of_tendsto (hlim.const_mul D) ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hCc : C < c := hc
  have hc' := hC.trans_lt hCc
  rcases lt_or_ge c 1 with h1 | h1
  · obtain ⟨T, hT, he, ht⟩ := balance_time hη hc' h1.le v
    have hT' : 0 < T := hT.lt_of_ne (fun h0 ↦ by
      rw [← h0, zero_mul, exp_zero, mul_one] at he
      exact h1.ne he)
    rw [← ht]
    exact h T hT' ((mul_le_mul_of_nonneg_right hCc.le (exp_pos _).le).trans_eq he)
  exact h₀.trans (le_mul_of_one_le_right hD (one_le_rpow h1 hθ.le))

/-- An entire vector-valued function with upper half-plane decay at rate `η`. -/
structure HasSpectralDecay (F : ℂ → E) (η D : ℝ) : Prop where
  diff : Differentiable ℂ F
  bound : ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ D * exp (-η * z.im)

namespace HasSpectralDecay

omit [CompleteSpace E] in
theorem norm_zero_le (hF : HasSpectralDecay F η D) : ‖F 0‖ ≤ D := by
  simpa using hF.bound 0 le_rfl

omit [CompleteSpace E] in
theorem nonneg (hF : HasSpectralDecay F η D) : 0 ≤ D :=
  (norm_nonneg _).trans hF.norm_zero_le

omit [CompleteSpace E] in
theorem rescale (hF : HasSpectralDecay F η D) (hT : 0 ≤ T) :
    HasSpectralDecay (fun z ↦ F (T * z)) (η * T) D := by
  refine ⟨hF.diff.comp (show Differentiable ℂ (fun z : ℂ ↦ (T : ℂ) * z) by fun_prop), fun z hz ↦ ?_⟩
  simpa only [Complex.im_ofReal_mul, neg_mul, mul_assoc] using
    hF.bound (T * z) (by rw [Complex.im_ofReal_mul]; exact mul_nonneg hT hz)

/-- A bound on the odd part over one time window suffices. -/
theorem norm_le_of_window (hF : HasSpectralDecay F η D) (hη : 0 < η)
    (hv : 0 ≤ v) (hB : 0 ≤ B) (hT : 0 < T)
    (h : ∀ t ∈ Icc 0 T, ‖F t - F (-↑t)‖ ≤ B * (exp (v * t) - 1)) :
    ‖F 0‖ ≤ (3 * D + 7.1 * B * exp (√(η ^ 2 + v ^ 2) * T)) * (2 / π) * exp (-(η * T)) := by
  let r := √(η ^ 2 + v ^ 2) * T
  have hr : 0 < r := by unfold r; positivity
  have he : r ^ 2 = (η * T) ^ 2 + (v * T) ^ 2 := by
    unfold r
    rw [mul_pow, sq_sqrt (by positivity)]
    ring
  obtain ⟨g, hc, hg, hi⟩ := exists_angular_majorant (by positivity) (by positivity) hr he
  have hG := hF.rescale hT.le
  have hj (x : ℝ) (hx : x ∈ Ioc 0 (π / 2)) :
      exp (η * T * cos x) * (‖F (T * (sin x : ℂ)) - F (T * -(sin x : ℂ))‖ / x) ≤ B * g x := by
    have hs := sin_nonneg_of_nonneg_of_le_pi hx.1.le (hx.2.trans (by linarith [pi_pos]))
    have hk := h (T * sin x) ⟨by positivity, mul_le_of_le_one_right hT.le (sin_le_one x)⟩
    rw [Complex.ofReal_mul, ← mul_neg, ← mul_assoc] at hk
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk hx.1.le)
      (exp_pos (η * T * cos x)).le).trans ?_
    rw [mul_div_assoc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hg _ hx) hB
  have h0 := norm_le_of_jump hG.diff hF.nonneg (by positivity) hG.bound
    (g := fun x ↦ B * g x) ((continuous_const.mul hc).intervalIntegrable _ _) hj
  simp only [mul_zero, intervalIntegral.integral_const_mul] at h0
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), ← mul_div_assoc,
    le_div_iff₀ pi_pos]
  change _ ≤ (3 * D + 7.1 * B * exp r) * 2
  linarith [mul_le_mul_of_nonneg_left hi hB]

/-- **Exponential clustering with power `η / √(η²+v²)`**. No dependence on the
dimension of the range space, the inverse velocity or the inverse gap. -/
theorem norm_le_rpow (hF : HasSpectralDecay F η D)
    (hη : 0 < η) (hv : 0 ≤ v) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ t → ‖F t - F (-↑t)‖ ≤ B * C * (exp (v * t) - 1)) :
    ‖F 0‖ ≤ (3 * D + 7.1 * B) * (2 / π) * C ^ stripPower η v := by
  have hD := hF.nonneg
  have hl : D ≤ (3 * D + 7.1 * B) * (2 / π) := by
    rw [← mul_div_assoc, le_div_iff₀ pi_pos]
    linarith [mul_le_mul_of_nonneg_left pi_lt_four.le hD]
  refine le_stripPower_of_windows hη hC (by positivity) (hF.norm_zero_le.trans hl) ?_
  intro T hT hc
  refine (hF.norm_le_of_window hη hv (mul_nonneg hB hC) hT (fun t ht ↦ h t ht.1)).trans ?_
  have he : 7.1 * (B * C) * exp (√(η ^ 2 + v ^ 2) * T) ≤ 7.1 * B := by
    rw [mul_comm T] at hc
    linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ 7.1 * B by positivity)]
  rw [mul_comm T]
  gcongr

end HasSpectralDecay

end SineStrip
