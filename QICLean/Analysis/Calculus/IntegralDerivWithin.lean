/-
Copyright (c) 2027 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals of functions with a parameter in a convex set

Differentiation under the integral sign, for a derivative within a convex set of parameters such as
a closed interval, and the integral of a function with values in a subspace.

## Main results

* `hasDerivWithinAt_integral_of_dominated` — the derivative within a convex set of an integral.
* `Submodule.integral_mem_of_finiteDimensional` — an integral of elements of a subspace.
-/

public section

open MeasureTheory Set Filter Topology

/-- **Differentiation under the integral sign within a convex set.** If every `F t` has the
derivative `F' t s` within the convex set `I` at every `s ∈ I`, bounded by the integrable function
`b t`, then the integral has the integral of the derivatives as derivative within `I`. -/
theorem hasDerivWithinAt_integral_of_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} (hI : Convex ℝ I)
    {F F' : α → ℝ → E} {b : α → ℝ} (hF : ∀ s ∈ I, Integrable (fun t ↦ F t s) μ)
    (hF' : ∀ t, ∀ s ∈ I, HasDerivWithinAt (F t) (F' t s) I s)
    (hb : ∀ t, ∀ s ∈ I, ‖F' t s‖ ≤ b t) (hbi : Integrable b μ) {s : ℝ} (hs : s ∈ I) :
    HasDerivWithinAt (fun s ↦ ∫ t, F t s ∂μ) (∫ t, F' t s ∂μ) I s := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hmem : ∀ᶠ r in 𝓝[I \ {s}] s, r ∈ I \ {s} := eventually_mem_nhdsWithin
  have heq : (fun r ↦ ∫ t, slope (F t) s r ∂μ) =ᶠ[𝓝[I \ {s}] s]
      slope (fun s ↦ ∫ t, F t s ∂μ) s := by
    filter_upwards [hmem] with r hr
    simp only [slope_def_module]
    rw [integral_smul, integral_sub (hF r hr.1) (hF s hs)]
  refine Tendsto.congr' heq (tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hbi ?_)
  · filter_upwards [hmem] with r hr
    simp only [slope_def_module]
    exact (((hF r hr.1).sub (hF s hs)).smul (r - s)⁻¹).aestronglyMeasurable
  · filter_upwards [hmem] with r hr
    refine Eventually.of_forall fun t ↦ ?_
    have h := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (hF' t) (hb t) hs hr.1
    have hrs : 0 < ‖r - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr.2)
    rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ hrs]
    exact h.trans_eq (mul_comm _ _)
  · exact Eventually.of_forall fun t ↦ hasDerivWithinAt_iff_tendsto_slope.mp (hF' t s hs)

/-- The integral of a function with values in a subspace of a finite-dimensional space lies in the
subspace. -/
theorem Submodule.integral_mem_of_finiteDimensional {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (V : Submodule ℂ E) {f : α → E} (hf : ∀ t, f t ∈ V) : ∫ t, f t ∂μ ∈ V := by
  by_cases hi : Integrable f μ
  · have := FiniteDimensional.completeSpace ℂ E
    obtain ⟨p, hp⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
    set P : E →L[ℂ] E := (V.subtype ∘ₗ p).toContinuousLinearMap with hP
    have hPf (t) : P (f t) = f t := by
      have h := LinearMap.congr_fun hp ⟨f t, hf t⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at h
      simp [hP, h]
    have h := P.integral_comp_comm hi
    simp only [hPf] at h
    rw [h]
    simp [hP]
  · rw [integral_undef hi]
    exact V.zero_mem
