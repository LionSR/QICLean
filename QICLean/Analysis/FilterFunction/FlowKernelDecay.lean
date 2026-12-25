/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.FilterFunction.FlowKernel
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import QICLean.Analysis.Real.StretchedExponentialSummability
import QICLean.Analysis.FilterFunction.Inversion
import QICLean.Analysis.FilterFunction.Decay

/-!
# Symmetry, decay and moments of the kernel of the spectral flow

The kernel `W = SpectralFilter.spectralFlowKernel p δ` is odd away from `0`, differs from the
differentiable function `t ↦ ∫_t^∞ w` by the constant `1` on the negative half-line, is bounded by
`∫ |w|`, and decays like the stretched exponential `e^{-c |t|^{p/(p+1)}}`. All its absolute moments
are therefore finite.

## Main results

* `SpectralFilter.spectralFlowKernel_neg` — `W(-t) = -W(t)` for `t ≠ 0`.
* `SpectralFilter.abs_spectralFlowKernel_le` — `|W(t)| ≤ ∫ |w|`.
* `SpectralFilter.exists_abs_spectralFlowKernel_le_exp` — the decay.
* `SpectralFilter.exists_abs_kernels_le_exp` — one bound for `W` and `w`.
* `SpectralFilter.integrable_spectralFlowKernel`,
  `SpectralFilter.integrable_pow_abs_mul_abs_spectralFlowKernel` — integrability of `W` and of its
  absolute moments.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, eq. `DefF` and Lemma
  `lemma:Bigwdecay`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

/-- Every absolute moment of a stretched exponential on the real line is finite. -/
theorem Real.integrable_pow_abs_mul_exp_neg_mul_rpow (k : ℕ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Integrable fun t : ℝ ↦ |t| ^ k * Real.exp (-(c * |t| ^ α)) := by
  obtain ⟨M, hM0, hM⟩ := Real.exists_one_add_pow_mul_exp_neg_rpow_le hc hα (k + 2)
  have hint : Integrable (fun t : ℝ ↦ M * (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    (integrable_one_add_norm (by simp)).const_mul M
  have hmeas : Measurable fun t : ℝ ↦ |t| ^ k * Real.exp (-(c * |t| ^ α)) := by
    have : Measurable fun t : ℝ ↦ |t| := continuous_abs.measurable
    fun_prop
  refine hint.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  have h1 : (0 : ℝ) < 1 + |t| := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, Real.rpow_neg h1.le,
    Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc |t| ^ k * Real.exp (-(c * |t| ^ α)) * (1 + |t|) ^ 2
      ≤ (1 + |t|) ^ k * Real.exp (-(c * |t| ^ α)) * (1 + |t|) ^ 2 := by
        gcongr
        linarith
    _ = (|t| + 1) ^ (k + 2) * Real.exp (-(c * |t| ^ α)) := by ring
    _ ≤ M := hM _ (abs_nonneg t)

namespace SpectralFilter

variable {p : ℕ} {δ : ℝ}

/-- The kernel of the flow is odd away from the jump at `0`. -/
theorem spectralFlowKernel_neg (_hp : 1 ≤ p) (_hδ : 0 < δ) {t : ℝ} (ht : t ≠ 0) :
    spectralFlowKernel p δ (-t) = -spectralFlowKernel p δ t := by
  have key (s : ℝ) :
      ∫ ξ in Iio (-s), spectralKernel p δ ξ = ∫ ξ in Ioi s, spectralKernel p δ ξ := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    simp only [spectralKernel_neg]
  rcases lt_or_gt_of_ne ht with h | h
  · have h' : 0 ≤ -t := by linarith
    rw [spectralFlowKernel, spectralFlowKernel, ite_eq_left h', ite_eq_right h.not_ge, neg_neg,
      ← key (-t), neg_neg]
  · have h' : ¬ 0 ≤ -t := by linarith
    rw [spectralFlowKernel, spectralFlowKernel, ite_eq_right h', ite_eq_left h.le, key]

/-- On the nonnegative half-line `W` is the upper tail of `w`. -/
theorem spectralFlowKernel_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    spectralFlowKernel p δ t = ∫ ξ in Ioi t, spectralKernel p δ ξ := ite_eq_left ht

/-- On the negative half-line `W` is the upper tail of `w` minus `1`, because `∫ w = 1`. -/
theorem spectralFlowKernel_of_neg (hp : 1 ≤ p) (hδ : 0 < δ) {t : ℝ} (ht : t < 0) :
    spectralFlowKernel p δ t = (∫ ξ in Ioi t, spectralKernel p δ ξ) - 1 := by
  have hw := integrable_spectralKernel hp hδ
  have h := intervalIntegral.integral_Iic_add_Ioi (b := t) hw.integrableOn hw.integrableOn
  rw [integral_spectralKernel hp hδ] at h
  rw [spectralFlowKernel, ite_eq_right ht.not_ge, ← integral_Iic_eq_integral_Iio]
  linarith

/-- The upper tail of `w` has derivative `-w`. -/
theorem hasDerivAt_integral_Ioi_spectralKernel (hp : 1 ≤ p) (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ ξ in Ioi s, spectralKernel p δ ξ) (-spectralKernel p δ t) t := by
  have hw := integrable_spectralKernel hp hδ
  have heq : (fun s ↦ ∫ ξ in Ioi s, spectralKernel p δ ξ) = fun s ↦
      (∫ ξ in Ioi (0 : ℝ), spectralKernel p δ ξ) - ∫ ξ in (0 : ℝ)..s, spectralKernel p δ ξ := by
    funext s
    have h0 := intervalIntegral.integral_Iic_add_Ioi (b := 0) hw.integrableOn hw.integrableOn
    have hs := intervalIntegral.integral_Iic_add_Ioi (b := s) hw.integrableOn hw.integrableOn
    have hd := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := s)
      hw.integrableOn hw.integrableOn
    linarith
  rw [heq]
  exact ((continuous_spectralKernel hp hδ).integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub _

/-- The kernel of the flow is Borel measurable. -/
theorem measurable_spectralFlowKernel (hp : 1 ≤ p) (hδ : 0 < δ) :
    Measurable (spectralFlowKernel p δ) := by
  have hG : Measurable fun s ↦ ∫ ξ in Ioi s, spectralKernel p δ ξ :=
    (continuous_iff_continuousAt.2 fun t ↦
      (hasDerivAt_integral_Ioi_spectralKernel hp hδ t).continuousAt).measurable
  have heq : spectralFlowKernel p δ = fun t ↦ if t ∈ Ici (0 : ℝ) then
      ∫ ξ in Ioi t, spectralKernel p δ ξ else (∫ ξ in Ioi t, spectralKernel p δ ξ) - 1 := by
    funext t
    by_cases ht : 0 ≤ t
    · simp [ht, spectralFlowKernel_of_nonneg ht]
    · simp [ht, spectralFlowKernel_of_neg hp hδ (not_le.1 ht)]
  rw [heq]
  exact Measurable.ite measurableSet_Ici hG (hG.sub_const 1)

/-- The kernel of the flow is bounded by the `L¹` norm of `w`. -/
theorem abs_spectralFlowKernel_le (hp : 1 ≤ p) (hδ : 0 < δ) (t : ℝ) :
    |spectralFlowKernel p δ t| ≤ ∫ ξ, |spectralKernel p δ ξ| := by
  have hw := (integrable_spectralKernel hp hδ).abs
  have key (s : Set ℝ) : |∫ ξ in s, spectralKernel p δ ξ| ≤ ∫ ξ, |spectralKernel p δ ξ| :=
    (abs_integral_le_integral_abs).trans
      (setIntegral_le_integral hw (Eventually.of_forall fun _ ↦ abs_nonneg _))
  unfold spectralFlowKernel
  split_ifs
  · exact key _
  · rw [abs_neg]
    exact key _

/-- **Decay of the kernel of the flow**, `|W(t)| ≤ C e^{-c |t|^{p/(p+1)}}`. Bachmann, Michalakis,
Nachtergaele and Sims, arXiv:1102.0842, Lemma `lemma:Bigwdecay` (ii), for the present kernel. -/
theorem exists_abs_spectralFlowKernel_le_exp (hp : 1 ≤ p) (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ,
      |spectralFlowKernel p δ t| ≤ C * Real.exp (-(c * |t| ^ ((p : ℝ) / (p + 1)))) := by
  obtain ⟨C, c, hC, hc, hle⟩ := exists_abs_spectralKernel_le_exp hp hδ
  set α : ℝ := (p : ℝ) / (p + 1) with hαdef
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hα : 0 < α := by positivity
  have hint : Integrable fun t : ℝ ↦ Real.exp (-(c / 2 * |t| ^ α)) := by
    simpa using Real.integrable_pow_abs_mul_exp_neg_mul_rpow 0 (half_pos hc) hα
  set J := ∫ t : ℝ, Real.exp (-(c / 2 * |t| ^ α))
  have hJ : 0 ≤ J := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hw := integrable_spectralKernel hp hδ
  -- The bound on the positive half-line.
  have hpos : ∀ t : ℝ, 0 ≤ t →
      |spectralFlowKernel p δ t| ≤ C * J * Real.exp (-(c / 2 * |t| ^ α)) := by
    intro t ht
    rw [spectralFlowKernel_of_nonneg ht]
    calc |∫ ξ in Ioi t, spectralKernel p δ ξ|
        ≤ ∫ ξ in Ioi t, |spectralKernel p δ ξ| := abs_integral_le_integral_abs
      _ ≤ ∫ ξ in Ioi t, C * Real.exp (-(c / 2 * |t| ^ α)) *
            Real.exp (-(c / 2 * |ξ| ^ α)) := by
          refine setIntegral_mono_on hw.abs.integrableOn (hint.const_mul _).integrableOn
            measurableSet_Ioi fun ξ hξ ↦ (hle ξ).trans ?_
          rw [mul_assoc, ← Real.exp_add]
          have hmono : |t| ^ α ≤ |ξ| ^ α := by
            have : t ≤ ξ := le_of_lt hξ
            rw [abs_of_nonneg ht, abs_of_nonneg (ht.trans this)]
            gcongr
          gcongr
          nlinarith
      _ ≤ ∫ ξ, C * Real.exp (-(c / 2 * |t| ^ α)) * Real.exp (-(c / 2 * |ξ| ^ α)) :=
          setIntegral_le_integral (hint.const_mul _)
            (Eventually.of_forall fun _ ↦ by positivity)
      _ = C * J * Real.exp (-(c / 2 * |t| ^ α)) := by
          rw [integral_const_mul]
          ring
  refine ⟨C * J + 1, c / 2, by positivity, half_pos hc, fun t ↦ ?_⟩
  have hmain : |spectralFlowKernel p δ t| ≤ C * J * Real.exp (-(c / 2 * |t| ^ α)) := by
    rcases le_or_gt 0 t with ht | ht
    · exact hpos t ht
    · have h := hpos (-t) (by linarith)
      rwa [spectralFlowKernel_neg hp hδ ht.ne, abs_neg, abs_neg] at h
  refine hmain.trans ?_
  gcongr
  linarith

/-- One decay bound for the kernel of the flow and the kernel of the filter. -/
theorem exists_abs_kernels_le_exp (hp : 1 ≤ p) (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ t : ℝ, |spectralFlowKernel p δ t| ≤ C * Real.exp (-(c * |t| ^ ((p : ℝ) / (p + 1))))) ∧
      ∀ t : ℝ, |spectralKernel p δ t| ≤ C * Real.exp (-(c * |t| ^ ((p : ℝ) / (p + 1)))) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hW⟩ := exists_abs_spectralFlowKernel_le_exp hp hδ
  obtain ⟨C₂, c₂, hC₂, hc₂, hw⟩ := exists_abs_spectralKernel_le_exp hp hδ
  refine ⟨max C₁ C₂, min c₁ c₂, lt_max_of_lt_left hC₁, lt_min hc₁ hc₂, fun t ↦ (hW t).trans ?_,
    fun t ↦ (hw t).trans ?_⟩
  · gcongr
    exacts [le_max_left _ _, min_le_left _ _]
  · gcongr
    exacts [le_max_right _ _, min_le_right _ _]

/-- The absolute moments of the kernel of the flow are finite. -/
theorem integrable_pow_abs_mul_abs_spectralFlowKernel (hp : 1 ≤ p) (hδ : 0 < δ) (k : ℕ) :
    Integrable fun t : ℝ ↦ |t| ^ k * |spectralFlowKernel p δ t| := by
  obtain ⟨C, c, -, hc, hle⟩ := exists_abs_spectralFlowKernel_le_exp hp hδ
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hint := (Real.integrable_pow_abs_mul_exp_neg_mul_rpow k hc
    (show 0 < (p : ℝ) / (p + 1) by positivity)).const_mul C
  refine hint.mono' ((continuous_abs.pow k).measurable.mul
    (continuous_abs.measurable.comp (measurable_spectralFlowKernel hp hδ))).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), mul_left_comm]
  gcongr
  exact hle t

/-- The kernel of the flow is integrable. -/
theorem integrable_spectralFlowKernel (hp : 1 ≤ p) (hδ : 0 < δ) :
    Integrable (spectralFlowKernel p δ) := by
  have h := integrable_pow_abs_mul_abs_spectralFlowKernel hp hδ 0
  simp only [pow_zero, one_mul] at h
  exact (integrable_norm_iff (measurable_spectralFlowKernel hp hδ).aestronglyMeasurable).1 h

end SpectralFilter
