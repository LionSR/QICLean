/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Positive.TraceMemoryMeasurability
import Mathlib.Dynamics.Ergodic.Conservative
import QICLean.Channel.Positive.TraceMemoryErgodicBlocks
import QICLean.Channel.Positive.TraceMemoryRates
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Trace-memory loss on the saturation of strict contraction

A finite measure-preserving environment need not be ergodic. Almost every
path loses forward memory exactly when some positive-length window on that
path contracts strictly. For invertible shifts the same event characterizes
pullback memory loss, including existence of pathwise replacement.

This is the almost-sure memory-loss version of the saturation condition in
Pathirana (arXiv:2605.00157), Section 4.2, without a Lyapunov limit or a rate.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Matrix.Norms.Frobenius Topology

noncomputable section

namespace Matrix

variable {Ω : Type*} {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "End" => FrobeniusCLM d d

/-- The sequence of linear maps that the environment `ω` selects at the successive integer times. -/
abbrev path (T : ℤ → Ω → End) (ω : Ω) : ℤ → Module.End ℂ Mat :=
  fun t => (T t ω).toLinearMap

/-- The saturation contains each path with at least one strictly contracting
positive-length window, at any integer start. For an invertible stationary
environment this is the two-sided orbit saturation of the corresponding
event at time zero. -/
def channelStrictContractionSaturation (T : ℤ → Ω → End) : Set Ω :=
  {ω | ∃ (s : ℤ) (L : ℕ), 0 < L ∧ traceMemoryCoefficient
    (channelTimeWindow (path T ω) s L) < 1}

variable {T : ℤ → Ω → FrobeniusCLM d d}

/-- Every strict-contraction saturation is measurable if the step maps are
measurable, since there are countably many starts and lengths. -/
theorem measurableSet_channelStrictContractionSaturation
    [MeasurableSpace Ω] [MeasurableSpace (FrobeniusCLM d d)] [BorelSpace (FrobeniusCLM d d)]
    (hT : ∀ t, Measurable (T t)) :
    MeasurableSet (channelStrictContractionSaturation T) := by
  have he : channelStrictContractionSaturation T =
      ⋃ s : ℤ, ⋃ L : ℕ, {ω | 0 < L ∧ traceMemoryCoefficient
        (channelTimeWindow (path T ω) s L) < 1} := by
    ext ω
    simp only [channelStrictContractionSaturation, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [he]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun L => ?_
  by_cases hL : 0 < L
  · simpa only [hL, true_and] using
      measurableSet_lt (measurable_traceMemoryCoefficient_channelTimeWindow hT s L)
        (measurable_const (a := (1 : ℝ)))
  · simp [hL]

private theorem timeWindow_iterate_shift {θ : Ω → Ω} {a : ℤ}
    (hshift : ∀ ω t, T t (θ ω) = T (t + a) ω) (ω : Ω) (s : ℤ) (L n : ℕ) :
    channelTimeWindow (path T ((θ^[n]) ω)) s L =
      channelTimeWindow (path T ω) (s + (n : ℤ) * a) L :=
  channelTimeWindow_eq_of_shift
    (T := path T ω) (U := path T ((θ^[n]) ω)) (a := (n : ℤ) * a)
    (fun t => congrArg ContinuousLinearMap.toLinearMap
      (channelTimeIndex_iterate_covariant hshift ω n t)) s L

private theorem covariance_symm [MeasurableSpace Ω] {θ : Ω ≃ᵐ Ω}
    (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω) (ω : Ω) (t : ℤ) :
    T t (θ.symm ω) = T (t + (-1 : ℤ)) ω := by
  have h : T t (((θ.symm : Ω → Ω)^[1]) ω) = T (t - (1 : ℕ)) ω :=
    channelTimeIndex_symm_iterate_covariant (θ := θ.toEquiv) hshift ω 1 t
  simpa only [Function.iterate_one, Nat.cast_one, sub_eq_add_neg] using h

/-- Translating the base point by one step does not change membership in
the saturation. This needs only time covariance, not invertibility. -/
theorem preimage_channelStrictContractionSaturation
    {θ : Ω → Ω} (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω) :
    θ ⁻¹' channelStrictContractionSaturation T = channelStrictContractionSaturation T := by
  ext ω
  change (∃ (s : ℤ) (L : ℕ), 0 < L ∧ traceMemoryCoefficient
    (channelTimeWindow (path T (θ ω)) s L) < 1) ↔ _
  have eh (s : ℤ) (L : ℕ) :
      channelTimeWindow (path T (θ ω)) s L = channelTimeWindow (path T ω) (s + 1) L :=
    channelTimeWindow_eq_of_shift
      (T := path T ω) (U := path T (θ ω)) (a := 1)
      (fun t => congrArg ContinuousLinearMap.toLinearMap (hshift ω t)) s L
  constructor
  · rintro ⟨s, L, hL, h⟩
    rw [eh] at h
    exact ⟨s + 1, L, hL, h⟩
  · rintro ⟨s, L, hL, h⟩
    refine ⟨s - 1, L, hL, ?_⟩
    simpa only [eh, sub_add_cancel] using h

/-- With an invertible stationary shift, the signed-start definition is
exactly the forward-or-backward orbit saturation of the time-zero event. -/
theorem channelStrictContractionSaturation_eq_orbit_saturation
    [MeasurableSpace Ω] {θ : Ω ≃ᵐ Ω} (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω) :
    let E := {ω | ∃ L : ℕ, 0 < L ∧ traceMemoryCoefficient
      (channelTimeWindow (path T ω) 0 L) < 1}
    channelStrictContractionSaturation T =
      (⋃ n : ℕ, ((θ : Ω → Ω)^[n]) ⁻¹' E) ∪
        (⋃ n : ℕ, ((θ.symm : Ω → Ω)^[n]) ⁻¹' E) := by
  intro E
  ext ω
  have hf (n : ℕ) : ((θ : Ω → Ω)^[n]) ω ∈ E ↔
      ∃ L : ℕ, 0 < L ∧ traceMemoryCoefficient (channelTimeWindow (path T ω) (n : ℤ) L) < 1 := by
    change (∃ L : ℕ, 0 < L ∧ traceMemoryCoefficient
      (channelTimeWindow (path T (((θ : Ω → Ω)^[n]) ω)) 0 L) < 1) ↔ _
    simp only [timeWindow_iterate_shift hshift, mul_one, zero_add]
  have hb (n : ℕ) : ((θ.symm : Ω → Ω)^[n]) ω ∈ E ↔
      ∃ L : ℕ, 0 < L ∧ traceMemoryCoefficient (channelTimeWindow (path T ω) (-(n : ℤ)) L) < 1 := by
    change (∃ L : ℕ, 0 < L ∧ traceMemoryCoefficient
      (channelTimeWindow (path T (((θ.symm : Ω → Ω)^[n]) ω)) 0 L) < 1) ↔ _
    simp only [timeWindow_iterate_shift (covariance_symm hshift), mul_neg, mul_one, zero_add]
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, hf, hb]
  constructor
  · rintro ⟨s, L, hL, h⟩
    cases s with
    | ofNat n => exact Or.inl ⟨n, L, hL, h⟩
    | negSucc n => exact Or.inr ⟨n + 1, L, hL, h⟩
  · rintro (⟨n, L, hL, h⟩ | ⟨n, L, hL, h⟩)
    · exact ⟨(n : ℤ), L, hL, h⟩
    · exact ⟨-(n : ℤ), L, hL, h⟩

section Recurrence

variable [MeasurableSpace Ω] {μ : Measure Ω}
  [MeasurableSpace (FrobeniusCLM d d)] [BorelSpace (FrobeniusCLM d d)]

/-- Almost every path returns infinitely often to every rational sublevel
that contains it. The shift may translate windows forwards or backwards,
according to its covariance identity. -/
theorem ae_frequently_channelTimeWindow_le_of_le
    [IsFiniteMeasure μ] {θ : Ω → Ω} {a : ℤ} (hT : ∀ t, Measurable (T t))
    (hθ : MeasurePreserving θ μ μ) (hshift : ∀ ω t, T t (θ ω) = T (t + a) ω) :
    ∀ᵐ ω ∂μ, ∀ (s : ℤ) (L : ℕ) (q : ℚ),
      traceMemoryCoefficient (channelTimeWindow (path T ω) s L) ≤ (q : ℝ) →
      ∃ᶠ n : ℕ in atTop, traceMemoryCoefficient
        (channelTimeWindow (path T ω) (s + (n : ℤ) * a) L) ≤ (q : ℝ) := by
  rw [ae_all_iff]
  intro s
  rw [ae_all_iff]
  intro L
  rw [ae_all_iff]
  intro q
  let G := {ω | traceMemoryCoefficient (channelTimeWindow (path T ω) s L) ≤ (q : ℝ)}
  have hG : MeasurableSet G :=
    measurableSet_le (measurable_traceMemoryCoefficient_channelTimeWindow hT s L) measurable_const
  filter_upwards [hθ.conservative.ae_mem_imp_frequently_image_mem hG.nullMeasurableSet] with ω hω
  intro hwin
  exact (hω hwin).mono fun n hn => by
    change traceMemoryCoefficient (channelTimeWindow (path T ((θ^[n]) ω)) s L) ≤ (q : ℝ) at hn
    rwa [timeWindow_iterate_shift hshift] at hn

end Recurrence

private theorem mem_saturation_of_forward_limit
    {ω : Ω} {s : ℤ}
    (h : Tendsto (fun n => traceMemoryCoefficient (channelTimeWindow (path T ω) s n))
      atTop (𝓝 0)) :
    ω ∈ channelStrictContractionSaturation T := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_lt_const zero_lt_one)
  exact ⟨s, N + 1, Nat.succ_pos _, hN (N + 1) (Nat.le_succ _)⟩

private theorem mem_saturation_of_pullback_limit
    {ω : Ω} {t : ℤ}
    (h : Tendsto (fun n => traceMemoryCoefficient (channelPullbackWindow (path T ω) t n))
      atTop (𝓝 0)) :
    ω ∈ channelStrictContractionSaturation T := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_lt_const zero_lt_one)
  exact ⟨t - ((N + 1 : ℕ) : ℤ), N + 1, Nat.succ_pos _, hN (N + 1) (Nat.le_succ _)⟩

/-- On a path outside the saturation, no positive-length window
contracts at all: every such coefficient is exactly one. -/
theorem not_mem_channelStrictContractionSaturation_iff_coefficients_eq_one
    {ω : Ω}
    (hstate : ∀ t, Set.MapsTo (T t ω) (densityMatrices d) (densityMatrices d)) :
    ω ∉ channelStrictContractionSaturation T ↔
      ∀ (s : ℤ) (L : ℕ), 0 < L → traceMemoryCoefficient
        (channelTimeWindow (path T ω) s L) = 1 := by
  constructor
  · intro hn s L hL
    apply le_antisymm (traceMemoryCoefficient_channelTimeWindow_le_one (path T ω) hstate s L)
    exact le_of_not_gt fun hlt => hn ⟨s, L, hL, hlt⟩
  · rintro he ⟨s, L, hL, hlt⟩
    exact (lt_irrefl (1 : ℝ)) ((he s L hL) ▸ hlt)

section Limits

variable [MeasurableSpace Ω] {μ : Measure Ω}
  [MeasurableSpace (FrobeniusCLM d d)] [BorelSpace (FrobeniusCLM d d)]

/-- Almost surely, forward trace memory vanishes from every integer start
if and only if the path belongs to the strict-contraction saturation.
Ergodicity and invertibility are not required. -/
theorem ae_forward_memory_loss_iff_mem_channelStrictContractionSaturation
    [IsFiniteMeasure μ] {θ : Ω → Ω} (hT : ∀ t, Measurable (T t))
    (hθ : MeasurePreserving θ μ μ) (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω)
    (hstate : ∀ ω t, Set.MapsTo (T t ω) (densityMatrices d) (densityMatrices d)) :
    ∀ᵐ ω ∂μ, (∀ s : ℤ, Tendsto (fun n => traceMemoryCoefficient
        (channelTimeWindow (path T ω) s n)) atTop (𝓝 0)) ↔
      ω ∈ channelStrictContractionSaturation T := by
  filter_upwards [ae_frequently_channelTimeWindow_le_of_le hT hθ hshift] with ω hω
  refine ⟨fun h => mem_saturation_of_forward_limit (h 0), ?_⟩
  rintro ⟨s₀, L, _, hgood⟩ s
  obtain ⟨q, hq, hq₁⟩ := exists_rat_btwn hgood
  have hq₀ := (traceMemoryCoefficient_nonneg _).trans hq.le
  apply tendsto_traceMemoryCoefficient_channelTimeWindow_of_recurrent_good_blocks
    (path T ω) (hstate ω) s hq₀ hq₁ (L := L)
  intro N
  obtain ⟨n, hn, hblock⟩ := frequently_atTop.1 (hω s₀ L q hq.le)
    ((s + (N : ℤ) - s₀).toNat)
  let j := (s₀ + (n : ℤ) - s).toNat
  have hj : N ≤ j := by dsimp [j]; omega
  have he : s + (j : ℤ) = s₀ + (n : ℤ) * 1 := by dsimp [j]; simp; omega
  exact ⟨j, hj, by rw [he]; exact hblock⟩

/-- For an invertible measure-preserving environment, the same measurable
saturation exactly describes almost-sure pullback memory loss at every
terminal. The proof applies recurrence to the inverse shift. -/
theorem ae_pullback_memory_loss_iff_mem_channelStrictContractionSaturation
    [IsFiniteMeasure μ] {θ : Ω ≃ᵐ Ω} (hT : ∀ t, Measurable (T t))
    (hθ : MeasurePreserving θ μ μ) (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω)
    (hstate : ∀ ω t, Set.MapsTo (T t ω) (densityMatrices d) (densityMatrices d)) :
    ∀ᵐ ω ∂μ, (∀ t : ℤ, Tendsto (fun n => traceMemoryCoefficient
        (channelPullbackWindow (path T ω) t n)) atTop (𝓝 0)) ↔
      ω ∈ channelStrictContractionSaturation T := by
  filter_upwards [ae_frequently_channelTimeWindow_le_of_le hT (MeasurePreserving.symm θ hθ)
    (covariance_symm hshift)]    with ω hω
  refine ⟨fun h => mem_saturation_of_pullback_limit (h 0), ?_⟩
  rintro ⟨s₀, L, _, hgood⟩ t
  obtain ⟨q, hq, hq₁⟩ := exists_rat_btwn hgood
  have hq₀ := (traceMemoryCoefficient_nonneg _).trans hq.le
  apply tendsto_traceMemoryCoefficient_channelPullbackWindow_of_recurrent_good_blocks
    (path T ω) (hstate ω) t hq₀ hq₁ (L := L)
  intro N
  obtain ⟨n, hn, hblock⟩ := frequently_atTop.1 (hω s₀ L q hq.le)
    (((N : ℤ) + s₀ - t).toNat)
  let j := (t - s₀ + (n : ℤ)).toNat
  have hj : N ≤ j := by dsimp [j]; omega
  have he : t - (j : ℤ) = s₀ + (n : ℤ) * (-1) := by dsimp [j]; simp; omega
  exact ⟨j, hj, by rw [he]; exact hblock⟩

/-- On an invertible stationary path, the saturation is also precisely
where a unique pullback replacement family exists, almost surely. -/
theorem ae_existsUnique_replacement_iff_mem_channelStrictContractionSaturation
    [IsFiniteMeasure μ] {θ : Ω ≃ᵐ Ω} (hT : ∀ t, Measurable (T t))
    (hθ : MeasurePreserving θ μ μ) (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω)
    (hstate : ∀ ω t, Set.MapsTo (T t ω) (densityMatrices d) (densityMatrices d))
    {τ : Mat} (hτ : τ ∈ densityMatrices d) :
    ∀ᵐ ω ∂μ, (∃! η, IsChannelPullbackReplacement (path T ω) η) ↔
      ω ∈ channelStrictContractionSaturation T := by
  filter_upwards [ae_pullback_memory_loss_iff_mem_channelStrictContractionSaturation
    hT hθ hshift hstate] with ω hω
  exact (channelPullback_decay_iff_existsUnique_replacement (path T ω) (hstate ω) hτ).symm.trans hω

end Limits

end Matrix
