/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.FilterFunction.FlowKernelDecay
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Fourier transform of the kernel of the spectral flow

With the kernel `W = SpectralFilter.spectralFlowKernel p δ` and the cutoff
`χ = SpectralFilter.spectralCutoff p δ`, `∫ W(t) e^{iωt} dt = (1 - χ(ω)) i/ω` for `ω ≠ 0`, and the
integral vanishes at `ω = 0`. Since `χ` vanishes for `|ω| ≥ δ`, the transform is exactly `i/ω`
there. The proof integrates by parts on the two half-lines; the jump of `W` at `0` is `1`.

## Main results

* `SpectralFilter.integral_spectralFlowKernel_mul_exp` — the transform at `ω ≠ 0`.
* `SpectralFilter.integral_spectralFlowKernel` — `∫ W = 0`.
* `SpectralFilter.integral_spectralFlowKernel_mul_exp'` — both cases, with `i/0 = 0`.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, the end of the proof of
  Proposition `prop:main`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace SpectralFilter

variable {p : ℕ} {δ : ℝ}

/-- A bounded phase does not affect integrability. -/
private theorem integrable_mul_exp {f : ℝ → ℝ} (hf : Integrable f) (ω : ℝ) :
    Integrable fun t : ℝ ↦ (f t : ℂ) * Complex.exp (t * ω * Complex.I) := by
  refine hf.ofReal.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
  rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

/-- The kernel of the flow vanishes at infinity along any filter on which `|t| → ∞`. -/
private theorem tendsto_spectralFlowKernel (hp : 1 ≤ p) (hδ : 0 < δ) {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ ↦ |t|) l atTop) : Tendsto (spectralFlowKernel p δ) l (𝓝 0) := by
  obtain ⟨C, c, -, hc, hle⟩ := exists_abs_spectralFlowKernel_le_exp hp hδ
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : Tendsto (fun t : ℝ ↦ c * |t| ^ ((p : ℝ) / (p + 1))) l atTop :=
    ((tendsto_rpow_atTop (by positivity)).comp hl).const_mul_atTop hc
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
  rw [mul_zero] at h2
  exact squeeze_zero_norm hle h2

/-- **The Fourier transform of the kernel of the flow.** The time integrations at the end of the
proof of Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Proposition `prop:main`. -/
theorem integral_spectralFlowKernel_mul_exp (hp : 1 ≤ p) (hδ : 0 < δ) {ω : ℝ} (hω : ω ≠ 0) :
    ∫ t : ℝ, (spectralFlowKernel p δ t : ℂ) * Complex.exp (t * ω * Complex.I) =
      (1 - spectralCutoff p δ ω) * (Complex.I / ω) := by
  have hωC : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  have hωI : (ω : ℂ) * Complex.I ≠ 0 := mul_ne_zero hωC Complex.I_ne_zero
  set W := spectralFlowKernel p δ
  set w := spectralKernel p δ
  set e : ℝ → ℂ := fun t ↦ Complex.exp (t * ω * Complex.I)
  have hWi : Integrable fun t ↦ (W t : ℂ) * e t :=
    integrable_mul_exp (integrable_spectralFlowKernel hp hδ) ω
  have hwi : Integrable fun t ↦ (w t : ℂ) * e t :=
    integrable_mul_exp (integrable_spectralKernel hp hδ) ω
  have he (t : ℝ) : HasDerivAt e (e t * (ω * Complex.I)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ω * Complex.I) (1 * ω * Complex.I) t :=
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const _).mul_const _
    simpa only [one_mul] using h1.cexp
  have hen (t : ℝ) : ‖e t‖ = 1 := by
    simp only [e]
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have he0 : e 0 = 1 := by simp [e]
  -- The tail of `w`, shifted by a constant `c`, times the phase, divided by `i ω`.
  let F (c t : ℝ) : ℂ := (((∫ ξ in Ioi t, w ξ) - c : ℝ) : ℂ) * e t / (ω * Complex.I)
  let F' (t : ℝ) : ℂ := (W t : ℂ) * e t - (w t : ℂ) * e t / (ω * Complex.I)
  have hF (c t : ℝ) (hW : W t = (∫ ξ in Ioi t, w ξ) - c) : HasDerivAt (F c) (F' t) t := by
    have h1 := ((hasDerivAt_integral_Ioi_spectralKernel hp hδ t).sub_const c).ofReal_comp
    refine ((h1.mul (he t)).div_const _).congr_deriv ?_
    simp only [F', hW]
    push_cast
    field_simp
    ring
  have hF'i : Integrable F' := hWi.sub (hwi.div_const _)
  have hlim {l : Filter ℝ} (hl : Tendsto (fun t : ℝ ↦ |t|) l atTop) (c : ℝ)
      (hc : ∀ᶠ t in l, W t = (∫ ξ in Ioi t, w ξ) - c) : Tendsto (F c) l (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ |W t| / |ω|) l (𝓝 0) := by
      simpa using (tendsto_spectralFlowKernel hp hδ hl).abs.div_const |ω|
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hc] with t ht
    simp only [F, ← ht, norm_div, norm_mul, hen, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, le_refl]
  have hR : ∫ t in Ioi (0 : ℝ), F' t = 0 - F 0 0 := by
    have hW (t : ℝ) (ht : 0 ≤ t) : W t = (∫ ξ in Ioi t, w ξ) - 0 := by
      rw [sub_zero]; exact spectralFlowKernel_of_nonneg ht
    exact integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht ↦ hF 0 t (hW t ht)) hF'i.integrableOn
      (hlim tendsto_abs_atTop_atTop 0 ((eventually_ge_atTop 0).mono hW))
  have hL : ∫ t in Iic (0 : ℝ), F' t = F 1 0 - 0 := by
    have hW (t : ℝ) (ht : t < 0) : W t = (∫ ξ in Ioi t, w ξ) - 1 :=
      spectralFlowKernel_of_neg hp hδ ht
    refine integral_Iic_of_hasDerivAt_of_tendsto ?_ (fun t ht ↦ hF 1 t (hW t ht))
      hF'i.integrableOn (hlim tendsto_abs_atBot_atTop 1 ((eventually_lt_atBot 0).mono hW))
    have h1 := (((hasDerivAt_integral_Ioi_spectralKernel hp hδ 0).sub_const 1).ofReal_comp.mul
      (he 0)).div_const ((ω : ℂ) * Complex.I)
    exact h1.continuousAt.continuousWithinAt
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
    hF'i.integrableOn hF'i.integrableOn
  have hsplit : ∫ t, F' t = (∫ t, (W t : ℂ) * e t) -
      (spectralCutoff p δ ω : ℂ) / (ω * Complex.I) := by
    rw [integral_sub hWi (hwi.div_const _), integral_div]
    congr 2
    exact integral_spectralKernel_mul_exp hp hδ ω
  have hval : ∫ t, (W t : ℂ) * e t =
      (spectralCutoff p δ ω : ℂ) / (ω * Complex.I) - 1 / (ω * Complex.I) := by
    rw [hL, hR, hsplit] at hsum
    have hdiff : F 1 0 - F 0 0 = -(1 / (ω * Complex.I)) := by
      simp only [F, he0]
      push_cast
      ring
    linear_combination -hsum + hdiff
  rw [hval]
  field_simp
  linear_combination ((spectralCutoff p δ ω : ℂ) - 1) * Complex.I_sq

/-- The kernel of the flow has integral `0`. -/
theorem integral_spectralFlowKernel (hp : 1 ≤ p) (hδ : 0 < δ) :
    ∫ t, spectralFlowKernel p δ t = 0 := by
  have h1 : ∫ t, spectralFlowKernel p δ (-t) = -∫ t, spectralFlowKernel p δ t := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
    exact spectralFlowKernel_neg hp hδ ht
  rw [integral_neg_eq_self] at h1
  linarith

/-- The Fourier transform of the kernel of the flow at every frequency; at `ω = 0` both sides
vanish, with the convention `i/0 = 0`. -/
theorem integral_spectralFlowKernel_mul_exp' (hp : 1 ≤ p) (hδ : 0 < δ) (ω : ℝ) :
    ∫ t : ℝ, (spectralFlowKernel p δ t : ℂ) * Complex.exp (t * ω * Complex.I) =
      (1 - spectralCutoff p δ ω) * (Complex.I / ω) := by
  rcases eq_or_ne ω 0 with rfl | hω
  · simp [integral_complex_ofReal, integral_spectralFlowKernel hp hδ]
  · exact integral_spectralFlowKernel_mul_exp hp hδ hω

end SpectralFilter
