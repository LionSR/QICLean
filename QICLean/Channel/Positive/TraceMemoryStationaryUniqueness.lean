/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Positive.TraceMemoryMeasurability
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import QICLean.Channel.Positive.TraceMemoryStationaryState
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.Variational
import QICLean.Channel.Positive.TraceMemoryErgodicBlocks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Uniqueness and pullback error for measurable stationary states

A measure-preserving shift transports the forward finite-window comparison
to the corresponding pullback window. For measurable stationary states,
this proves a finite trace-distance bound, almost-everywhere uniqueness from
pullback decay, and the finite induced trace-norm replacement bound without
assuming invertibility of the shift.

See Pathirana, *Asymptotic Replacement for Quantum Channel Products*,
Section 4.3 (arXiv:2605.00157). The noninvertible pullback estimates here
use a two-sided covariant family and transfer measurable inequalities
through a measure-preserving map instead of iterating an inverse.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius Topology

noncomputable section

namespace Matrix

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

noncomputable local instance (n : ℕ) : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.frobeniusNormedAddCommGroup

noncomputable local instance (priority := high) (n : ℕ) :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.frobeniusNormedAddCommGroup : NormedAddCommGroup
    (Matrix (Fin n) (Fin n) ℂ)).toMetricSpace
    |>.toUniformSpace.toTopologicalSpace

noncomputable local instance (n : ℕ) : NormedSpace ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.frobeniusNormedSpace

private theorem continuous_traceNorm_frobenius :
    Continuous (fun X : Mat => traceNorm X) := by
  apply LipschitzWith.continuous (K := ⟨Real.sqrt d, Real.sqrt_nonneg _⟩)
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  rw [Real.dist_eq, dist_eq_norm]
  change |traceNorm X - traceNorm Y| ≤ Real.sqrt d * ‖X - Y‖
  have h (A B : Mat) : traceNorm A ≤ traceNorm B + Real.sqrt d * ‖A - B‖ := by
    calc
      traceNorm A = traceNorm (B + (A - B)) := by rw [add_comm, sub_add_cancel]
      _ ≤ traceNorm B + traceNorm (A - B) := traceNorm_add_le _ _
      _ ≤ traceNorm B + Real.sqrt d * ‖A - B‖ :=
        add_le_add (le_refl (traceNorm B))
          (by simpa only [Fintype.card_fin] using traceNorm_le_sqrt_dim_mul_frobenius_norm (A - B))
  refine abs_le.2 ⟨?_, ?_⟩
  · have hh := h Y X
    rw [norm_sub_rev] at hh
    linarith
  · linarith [h X Y]

/-- The induced trace norm is Lipschitz in the Frobenius operator norm. -/
theorem lipschitzWith_inducedTraceNorm_frobenius :
    LipschitzWith ⟨Real.sqrt d, Real.sqrt_nonneg _⟩
      (fun S : FrobeniusCLM d d => inducedTraceNorm S.toLinearMap) := by
  have hbound (S : FrobeniusCLM d d) : inducedTraceNorm S.toLinearMap ≤ Real.sqrt d * ‖S‖ :=
    inducedTraceNorm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (traceNorm_apply_le_frobenius_opNorm S)
  have hsub (S R : FrobeniusCLM d d) :
      inducedTraceNorm S.toLinearMap ≤ inducedTraceNorm R.toLinearMap + Real.sqrt d * ‖S - R‖ := by
    have h : R + (S - R) = S := by rw [add_comm, sub_add_cancel]
    have he : inducedTraceNorm S.toLinearMap =
        inducedTraceNorm (R.toLinearMap + (S - R).toLinearMap) := by
      rw [← ContinuousLinearMap.toLinearMap_add, h]
    rw [he]
    apply (inducedTraceNorm_add_le R.toLinearMap (S - R).toLinearMap).trans
    exact add_le_add (le_refl _) (hbound (S - R))
  apply LipschitzWith.of_dist_le_mul
  intro S R
  rw [Real.dist_eq, dist_eq_norm]
  change |inducedTraceNorm S.toLinearMap - inducedTraceNorm R.toLinearMap| ≤
    Real.sqrt d * ‖S - R‖
  refine abs_le.2 ⟨?_, sub_le_iff_le_add.mpr (by rw [add_comm]; exact hsub S R)⟩
  have hh := hsub R S
  rw [norm_sub_rev] at hh
  exact neg_le_sub_iff_le_add.mpr hh

private noncomputable def tracePrepareFrobeniusCLM :
    Mat →L[ℂ] FrobeniusCLM d d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun η => LinearMap.toContinuousLinearMap (tracePrepareMap η)
      map_add' := by
        intro η ζ
        ext X i j
        simp [tracePrepareMap_apply, mul_add]
      map_smul' := by
        intro a η
        ext X i j
        simp [tracePrepareMap_apply, mul_left_comm] }

variable [MeasurableSpace (Matrix (Fin d) (Fin d) ℂ)] [BorelSpace (Matrix (Fin d) (Fin d) ℂ)]
  [MeasurableSpace (FrobeniusCLM d d)] [BorelSpace (FrobeniusCLM d d)]
  {μ : Measure Ω} {T : ℤ → Ω → FrobeniusCLM d d}

local notation "W[" T "]" => fun ω n =>
  channelPullbackWindow (fun t => ContinuousLinearMap.toLinearMap (T t ω)) 0 n

/-- On a measure-preserving base, the distance between two measurable
stationary states is almost surely bounded by the coefficient of every
finite pullback window, without an inverse shift. -/
theorem ae_traceNorm_sub_stationary_states_le_channelPullback_coefficient {θ : Ω → Ω}
    (hT : ∀ t, Measurable (T t)) (hθ : MeasurePreserving θ μ μ)
    (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω)
    {η ζ : Ω → Mat} (hηm : Measurable η) (hζm : Measurable ζ)
    (hηstate : ∀ᵐ ω ∂μ, η ω ∈ densityMatrices d)
    (hζstate : ∀ᵐ ω ∂μ, ζ ω ∈ densityMatrices d)
    (hη : ∀ᵐ ω ∂μ, η (θ ω) = T 0 ω (η ω))
    (hζ : ∀ᵐ ω ∂μ, ζ (θ ω) = T 0 ω (ζ ω)) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, traceNorm (η ω - ζ ω) ≤ 2 * traceMemoryCoefficient (W[T] ω n) := by
  refine ae_all_iff.2 fun n => ?_
  have hd : Measurable (fun ω => traceNorm (η ω - ζ ω)) :=
    continuous_traceNorm_frobenius.measurable.comp (hηm.sub hζm)
  have hc : Measurable (fun ω => 2 * traceMemoryCoefficient (W[T] ω n)) :=
    measurable_const.mul (measurable_traceMemoryCoefficient_channelPullbackWindow hT 0 n)
  have he : MeasurableSet {ω | traceNorm (η ω - ζ ω) ≤ 2 * traceMemoryCoefficient (W[T] ω n)} :=
    measurableSet_le hd hc
  have hn := hθ.iterate n
  rw [← hn.map_eq, ae_map_iff hn.measurable.aemeasurable he]
  filter_upwards [hηstate, hζstate,
    ae_stationary_state_eq_channelTimeWindow_apply hθ hshift hη,
    ae_stationary_state_eq_channelTimeWindow_apply hθ hshift hζ] with ω hs ht hηw hζw
  have hw := channelPullbackWindow_iterate_eq_channelTimeWindow
    (T := fun x t => (T t x).toLinearMap)
    (fun x t => congrArg ContinuousLinearMap.toLinearMap (hshift x t)) ω n
  change traceNorm (η ((θ^[n]) ω) - ζ ((θ^[n]) ω)) ≤
    2 * traceMemoryCoefficient (channelPullbackWindow
      (fun t => (T t ((θ^[n]) ω)).toLinearMap) 0 n)
  rw [hηw n, hζw n, hw]
  exact traceNorm_map_sub_le_two_mul_traceMemoryCoefficient _ hs ht

/-- Pullback memory loss makes measurable stationary states unique up to
almost-everywhere equality even on a noninvertible base. -/
theorem ae_eq_measurable_stationary_states_of_channelPullback_decay {θ : Ω → Ω}
    (hT : ∀ t, Measurable (T t)) (hθ : MeasurePreserving θ μ μ)
    (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω)
    (hdecay : ∀ᵐ ω ∂μ, Tendsto (fun n => traceMemoryCoefficient (W[T] ω n))
      atTop (𝓝 0)) {η ζ : Ω → Mat} (hηm : Measurable η) (hζm : Measurable ζ)
    (hηstate : ∀ᵐ ω ∂μ, η ω ∈ densityMatrices d)
    (hζstate : ∀ᵐ ω ∂μ, ζ ω ∈ densityMatrices d)
    (hη : ∀ᵐ ω ∂μ, η (θ ω) = T 0 ω (η ω))
    (hζ : ∀ᵐ ω ∂μ, ζ (θ ω) = T 0 ω (ζ ω)) :
    η =ᵐ[μ] ζ := by
  filter_upwards [hdecay, ae_traceNorm_sub_stationary_states_le_channelPullback_coefficient
    hT hθ hshift hηm hζm hηstate hζstate hη hζ] with ω hd hle
  have ht : Tendsto (fun n => 2 * traceMemoryCoefficient (W[T] ω n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul 2
  apply sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))
  exact (frobenius_norm_le_traceNorm _).trans
    (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hle)

/-- Induced trace-norm error from a measurable replacement state is
measurable for each fixed pullback window. -/
theorem measurable_channelPullbackWindow_stationary_replacement_error (hT : ∀ t, Measurable (T t))
    {η : Ω → Mat} (hη : Measurable η) (n : ℕ) :
    Measurable (fun ω => inducedTraceNorm
      (W[T] ω n - tracePrepareMap (α := Fin d) (η ω))) := by
  have hw := measurable_channelTimeWindow hT (0 - (n : ℤ)) n
  have hm := (tracePrepareFrobeniusCLM (d := d)).continuous.measurable.comp hη
  have hi : Measurable (fun S : FrobeniusCLM d d => inducedTraceNorm S.toLinearMap) :=
    lipschitzWith_inducedTraceNorm_frobenius.continuous.measurable
  have hc := hi.comp (hw.sub hm)
  convert hc using 1
  funext ω
  rfl

/-- A measurable stationary state gives an all-length induced pullback
replacement error bound without requiring the shift to be invertible. -/
theorem ae_channelPullbackWindow_measurable_stationary_replacement_le {θ : Ω → Ω}
    (hT : ∀ t, Measurable (T t)) (hθ : MeasurePreserving θ μ μ)
    (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω)
    {η : Ω → Mat} (hηm : Measurable η) (hηstate : ∀ᵐ ω ∂μ, η ω ∈ densityMatrices d)
    (hη : ∀ᵐ ω ∂μ, η (θ ω) = T 0 ω (η ω)) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, inducedTraceNorm (W[T] ω n - tracePrepareMap (α := Fin d) (η ω)) ≤
      4 * traceMemoryCoefficient (W[T] ω n) := by
  refine ae_all_iff.2 fun n => ?_
  have hd := measurable_channelPullbackWindow_stationary_replacement_error hT hηm n
  have hc : Measurable (fun ω => 4 * traceMemoryCoefficient (W[T] ω n)) :=
    measurable_const.mul (measurable_traceMemoryCoefficient_channelPullbackWindow hT 0 n)
  have he := measurableSet_le hd hc
  have hn := hθ.iterate n
  rw [← hn.map_eq, ae_map_iff hn.measurable.aemeasurable he]
  filter_upwards [ae_channelTimeWindow_stationary_replacement_le hθ hshift hηstate hη] with ω hω
  have hw := channelPullbackWindow_iterate_eq_channelTimeWindow
    (T := fun x t => (T t x).toLinearMap)
    (fun x t => congrArg ContinuousLinearMap.toLinearMap (hshift x t)) ω n
  change inducedTraceNorm (channelPullbackWindow (fun t => (T t ((θ^[n]) ω)).toLinearMap) 0 n -
    tracePrepareMap (α := Fin d) (η ((θ^[n]) ω))) ≤
      4 * traceMemoryCoefficient (channelPullbackWindow
        (fun t => (T t ((θ^[n]) ω)).toLinearMap) 0 n)
  rw [hw]
  exact hω n

end Matrix
