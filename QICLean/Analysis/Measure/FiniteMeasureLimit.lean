/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import QICLean.Init.EmptyIndex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Finite measures on compact spaces: weighted images and weak limits

Two constructions used to pass from densities to representing measures, as in the Loewner and
Herglotz representations.

## Main results

* `MeasureTheory.exists_finiteMeasure_integral_eq`: the image under a measurable map of a measure
  with a nonnegative integrable weight, described by its integrals of continuous functions.
* `MeasureTheory.exists_finiteMeasure_tendsto_integral`: a sequence of finite measures of bounded
  mass on a compact Hausdorff space converges weakly along an ultrafilter.
-/

@[expose] public section

open Filter Topology
open scoped NNReal

namespace MeasureTheory

/-- A continuous function on a compact space is integrable for every finite measure. -/
theorem integrable_of_continuous_of_compactSpace {β E : Type*} [TopologicalSpace β]
    [CompactSpace β] [MeasurableSpace β] [OpensMeasurableSpace β] [NormedAddCommGroup E]
    [SecondCountableTopologyEither β E] {k : β → E} (hk : Continuous k) (ρ : Measure β)
    [IsFiniteMeasure ρ] : Integrable k ρ :=
  hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The image under `φ` of the measure `ν` with a nonnegative integrable weight `w`. -/
theorem exists_finiteMeasure_integral_eq {α β : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [OpensMeasurableSpace β] {ν : Measure α} {w : α → ℝ}
    (hw : Integrable w ν) (hw0 : ∀ a, 0 ≤ w a) {φ : α → β} (hφ : Measurable φ) :
    ∃ ρ : FiniteMeasure β, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [SecondCountableTopologyEither β E] (k : β → E), Continuous k →
      ∫ u, k u ∂(ρ : Measure β) = ∫ a, w a • k (φ a) ∂ν := by
  have : IsFiniteMeasure (ν.withDensity fun a ↦ ENNReal.ofReal (w a)) :=
    isFiniteMeasure_withDensity_ofReal hw.hasFiniteIntegral
  refine ⟨⟨(ν.withDensity fun a ↦ ENNReal.ofReal (w a)).map φ,
    Measure.isFiniteMeasure_map _ _⟩, fun k hk ↦ ?_⟩
  change ∫ u, k u ∂((ν.withDensity fun a ↦ ENNReal.ofReal (w a)).map φ) = _
  rw [integral_map hφ.aemeasurable hk.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hw.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw0 _)]

/-- Finite measures of bounded mass on a compact Hausdorff space converge weakly along an
ultrafilter. -/
theorem exists_finiteMeasure_tendsto_integral {β : Type*} [TopologicalSpace β] [CompactSpace β]
    [T2Space β] [MeasurableSpace β] [BorelSpace β] {ρ : ℕ → FiniteMeasure β} {C : ℝ≥0}
    (hC : ∀ n, (ρ n).mass ≤ C) :
    ∃ σ : FiniteMeasure β, ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∀ k : β → ℝ, Continuous k →
        Tendsto (fun n ↦ ∫ u, k u ∂(ρ n : Measure β)) U (𝓝 (∫ u, k u ∂(σ : Measure β))) := by
  obtain ⟨σ, -, hσ⟩ :=
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace β C).ultrafilter_le_nhds'
      ((hyperfilter ℕ).map ρ) (Ultrafilter.mem_map.mpr (univ_mem' hC))
  exact ⟨σ, hyperfilter ℕ, Nat.hyperfilter_le_atTop, fun k hk ↦
    ((FiniteMeasure.continuous_integral_continuousMap (⟨k, hk⟩ : C(β, ℝ))).tendsto σ).comp hσ⟩

end MeasureTheory
