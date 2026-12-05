/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.Positive.TraceMemoryStationaryUniqueness

/-!
# Forward and pullback decay in stationary environments

The coefficients of forward and pullback windows are nonincreasing with
the length. Under a measure-preserving shift, the finite-window laws
therefore determine the same almost-sure decay criterion. In particular,
on a finite measure space a forward decay hypothesis suffices for both
asymptotic replacements and uniqueness of the measurable stationary state.
Neither ergodicity nor an inverse shift is required.
-/

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius Topology

noncomputable section

namespace Matrix

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "End" => Module.End ℂ Mat

noncomputable local instance (n : ℕ) : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.frobeniusNormedAddCommGroup

noncomputable local instance (priority := high) (n : ℕ) :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.frobeniusNormedAddCommGroup : NormedAddCommGroup
    (Matrix (Fin n) (Fin n) ℂ)).toMetricSpace
    |>.toUniformSpace.toTopologicalSpace

noncomputable local instance (n : ℕ) : NormedSpace ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.frobeniusNormedSpace

/-- Extending a forward window on the left by the next chronological
step cannot increase its memory coefficient. -/
theorem antitone_traceMemoryCoefficient_channelTimeWindow (T : ℤ → End)
    (hT : ∀ t, Set.MapsTo (T t) (densityMatrices d) (densityMatrices d)) (s : ℤ) :
    Antitone (fun n => traceMemoryCoefficient (channelTimeWindow T s n)) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [channelTimeWindow]
  have h := traceMemoryCoefficient_comp_le (T (s + (n : ℤ))) (channelTimeWindow T s n)
    (channelTimeWindow_mapsTo T hT s n)
  exact h.trans (mul_le_of_le_one_left (traceMemoryCoefficient_nonneg _)
    (traceMemoryCoefficient_le_one_of_mapsTo (hT _)))

/-- Prepending earlier steps to a pullback window preserves its terminal
time and cannot increase its memory coefficient. -/
theorem antitone_traceMemoryCoefficient_channelPullbackWindow (T : ℤ → End)
    (hT : ∀ t, Set.MapsTo (T t) (densityMatrices d) (densityMatrices d)) (t : ℤ) :
    Antitone (fun n => traceMemoryCoefficient (channelPullbackWindow T t n)) := by
  apply antitone_nat_of_succ_le
  intro n
  change traceMemoryCoefficient (channelPullbackWindow T t (n + 1)) ≤ _
  rw [add_comm n 1, channelPullbackWindow_add]
  have h := traceMemoryCoefficient_comp_le (channelPullbackWindow T t n)
    (channelTimeWindow T (t - ((1 + n : ℕ) : ℤ)) 1)
    (channelTimeWindow_mapsTo T hT _ _)
  exact h.trans (mul_le_of_le_one_right (traceMemoryCoefficient_nonneg _)
    (traceMemoryCoefficient_le_one_of_mapsTo (channelTimeWindow_mapsTo T hT _ _)))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem tendsto_zero_iff_hits_positive_rational {u : ℕ → ℝ}
    (hu : Antitone u) (hn : ∀ n, 0 ≤ u n) :
    Tendsto u atTop (𝓝 0) ↔ ∀ q : ℚ, 0 < q → ∃ n, u n < q := by
  constructor
  · intro h q hq
    have hr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    obtain ⟨n, hn'⟩ := eventually_atTop.1 (h.eventually_lt_const hr)
    exact ⟨n, hn' n le_rfl⟩
  · intro h
    refine tendsto_order.2 ⟨fun r hr => Eventually.of_forall fun n => hr.trans_le (hn n), ?_⟩
    intro r hr
    obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
    have hq' : 0 < q := by exact_mod_cast hq
    obtain ⟨n, hqn⟩ := h q hq'
    exact eventually_atTop.2 ⟨n, fun m hm => (hu hm).trans_lt (hqn.trans hqr)⟩

private theorem ae_tendsto_zero_iff_ae_hits_positive_rational {f : ℕ → Ω → ℝ}
    (hf : ∀ ω, Antitone (fun n => f n ω)) (hn : ∀ n ω, 0 ≤ f n ω) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0)) ↔
      ∀ q : ℚ, 0 < q → ∀ᵐ ω ∂μ, ∃ n, f n ω < q := by
  constructor
  · intro h q hq
    exact h.mono fun ω hω => (tendsto_zero_iff_hits_positive_rational (hf ω)
      (fun n => hn n ω)).1 hω q hq
  · intro h
    have he : ∀ᵐ ω ∂μ, ∀ q : ℚ, 0 < q → ∃ n, f n ω < q :=
      ae_all_iff.2 fun q => by
        by_cases hq : 0 < q
        · exact (h q hq).mono fun _ hω _ => hω
        · exact Eventually.of_forall fun _ hq' => (hq hq').elim
    exact he.mono fun ω hω =>
      (tendsto_zero_iff_hits_positive_rational (hf ω) (fun n => hn n ω)).2 hω

private theorem ae_exists_lt_iff_of_sublevel_measure_eq [IsFiniteMeasure μ]
    {f g : ℕ → Ω → ℝ} (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hfmono : ∀ ω, Antitone (fun n => f n ω))
    (hgmono : ∀ ω, Antitone (fun n => g n ω)) {r : ℝ}
    (heq : ∀ n, μ {ω | f n ω < r} = μ {ω | g n ω < r}) :
    (∀ᵐ ω ∂μ, ∃ n, f n ω < r) ↔ ∀ᵐ ω ∂μ, ∃ n, g n ω < r := by
  let A (n : ℕ) := {ω | f n ω < r}
  let B (n : ℕ) := {ω | g n ω < r}
  have hA : Monotone A := fun _ _ hnm ω hω => (hfmono ω hnm).trans_lt hω
  have hB : Monotone B := fun _ _ hnm ω hω => (hgmono ω hnm).trans_lt hω
  have hmA : MeasurableSet (⋃ n, A n) :=
    MeasurableSet.iUnion fun n => measurableSet_lt (hf n) measurable_const
  have hmB : MeasurableSet (⋃ n, B n) :=
    MeasurableSet.iUnion fun n => measurableSet_lt (hg n) measurable_const
  have hm : μ (⋃ n, A n) = μ (⋃ n, B n) := by
    rw [hA.measure_iUnion, hB.measure_iUnion]
    exact congrArg iSup (funext heq)
  have h : (∀ᵐ ω ∂μ, ω ∈ ⋃ n, A n) ↔ (∀ᵐ ω ∂μ, ω ∈ ⋃ n, B n) := by
    rw [ae_mem_iff_measure_eq hmA.nullMeasurableSet,
      ae_mem_iff_measure_eq hmB.nullMeasurableSet, hm]
  simpa only [A, B, Set.mem_iUnion, Set.mem_ofPred_eq] using h

variable [MeasurableSpace (FrobeniusCLM d d)] [BorelSpace (FrobeniusCLM d d)]
  {T : ℤ → Ω → FrobeniusCLM d d}

/-- At time zero, almost-sure forward and pullback memory loss are
equivalent on a finite measure space with a measure-preserving shift. The
shift need not be invertible or ergodic. -/
theorem ae_channelPullback_decay_iff_channelTimeWindow_decay [IsFiniteMeasure μ]
    {θ : Ω → Ω} (hT : ∀ t, Measurable (T t))
    (hstate : ∀ ω t, Set.MapsTo (T t ω) (densityMatrices d) (densityMatrices d))
    (hθ : MeasurePreserving θ μ μ) (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => traceMemoryCoefficient
      (channelPullbackWindow (fun t => (T t ω).toLinearMap) 0 n)) atTop (𝓝 0)) ↔
      (∀ᵐ ω ∂μ, Tendsto (fun n => traceMemoryCoefficient
      (channelTimeWindow (fun t => (T t ω).toLinearMap) 0 n)) atTop (𝓝 0)) := by
  have hp (ω : Ω) : Antitone (fun n => traceMemoryCoefficient
      (channelPullbackWindow (fun t => (T t ω).toLinearMap) 0 n)) :=
    antitone_traceMemoryCoefficient_channelPullbackWindow _ (hstate ω) 0
  have hf (ω : Ω) : Antitone (fun n => traceMemoryCoefficient
      (channelTimeWindow (fun t => (T t ω).toLinearMap) 0 n)) :=
    antitone_traceMemoryCoefficient_channelTimeWindow _ (hstate ω) 0
  rw [ae_tendsto_zero_iff_ae_hits_positive_rational hp
    (fun _ _ => traceMemoryCoefficient_nonneg _),
    ae_tendsto_zero_iff_ae_hits_positive_rational hf
    (fun _ _ => traceMemoryCoefficient_nonneg _)]
  refine forall_congr' fun q => imp_congr_right fun _ => ?_
  exact ae_exists_lt_iff_of_sublevel_measure_eq
    (fun n => measurable_traceMemoryCoefficient_channelPullbackWindow hT 0 n)
    (fun n => measurable_traceMemoryCoefficient_channelTimeWindow hT 0 n)
    hp hf (fun n => measure_channelPullbackWindow_coefficient_mem_eq_forward hT hθ hshift n
      (B := Set.Iio (q : ℝ)) measurableSet_Iio)

/-- Almost-sure pullback decay at time zero propagates to all integer
terminal times on one conull event, without invertibility. -/
theorem ae_channelPullback_decay_all_terminals_iff_zero {θ : Ω → Ω}
    (hT : ∀ t, Measurable (T t))
    (hstate : ∀ ω t, Set.MapsTo (T t ω) (densityMatrices d) (densityMatrices d))
    (hθ : MeasurePreserving θ μ μ) (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω) :
    (∀ᵐ ω ∂μ, ∀ t : ℤ, Tendsto (fun n => traceMemoryCoefficient
      (channelPullbackWindow (fun s => (T s ω).toLinearMap) t n)) atTop (𝓝 0)) ↔
    (∀ᵐ ω ∂μ, Tendsto (fun n => traceMemoryCoefficient
      (channelPullbackWindow (fun s => (T s ω).toLinearMap) 0 n)) atTop (𝓝 0)) := by
  let f (t : ℤ) (n : ℕ) (ω : Ω) := traceMemoryCoefficient
    (channelPullbackWindow (fun s => (T s ω).toLinearMap) t n)
  let P (t : ℤ) (ω : Ω) := Tendsto (fun n => f t n ω) atTop (𝓝 0)
  change (∀ᵐ ω ∂μ, ∀ t, P t ω) ↔ (∀ᵐ ω ∂μ, P 0 ω)
  have hm (t : ℤ) : MeasurableSet {ω | P t ω} := by
    have heq : {ω | P t ω} =
        ⋂ q : {q : ℚ // 0 < q}, ⋃ n : ℕ, {ω | f t n ω < (q.1 : ℝ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Subtype.forall]
      exact tendsto_zero_iff_hits_positive_rational
        (antitone_traceMemoryCoefficient_channelPullbackWindow _ (hstate ω) t)
        (fun _ => traceMemoryCoefficient_nonneg _)
    rw [heq]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun n =>
      measurableSet_lt (measurable_traceMemoryCoefficient_channelPullbackWindow hT t n)
        measurable_const
  have hstep (t : ℤ) : (∀ᵐ ω ∂μ, P t ω) ↔ (∀ᵐ ω ∂μ, P (t + 1) ω) := by
    have he (ω : Ω) : P t (θ ω) ↔ P (t + 1) ω := by
      simp only [P, f, channelPullbackWindow_shift hshift]
    rw [← hθ.map_eq, ae_map_iff hθ.measurable.aemeasurable (hm t), hθ.map_eq]
    exact eventually_congr (Eventually.of_forall he)
  constructor
  · exact fun h => h.mono fun _ hw => hw 0
  · intro h
    apply ae_all_iff.2
    intro t
    induction t using Int.induction_on with
    | zero => exact h
    | succ t ih => exact (hstep t).mp ih
    | pred t ih =>
      apply (hstep (-(t : ℤ) - 1)).mpr
      simpa only [sub_add_cancel] using ih

/-- The intrinsic positive-measure good-block criterion characterizes
pullback decay at every terminal for an ergodic shift even without an inverse. -/
theorem ae_channelPullback_decay_all_terminals_iff_posMeasure_lt_of_ergodic [IsFiniteMeasure μ]
    {θ : Ω → Ω} (hT : ∀ t, Measurable (T t))
    (hstate : ∀ ω t, Set.MapsTo (T t ω) (densityMatrices d) (densityMatrices d))
    (hθ : Ergodic θ μ) (hμ : μ ≠ 0) (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω) :
    (∀ᵐ ω ∂μ, ∀ t : ℤ, Tendsto (fun n => traceMemoryCoefficient
      (channelPullbackWindow (fun s => (T s ω).toLinearMap) t n)) atTop (𝓝 0)) ↔
      ∃ L > 0, 0 < μ {ω | traceMemoryCoefficient
        (channelTimeWindow (fun t => (T t ω).toLinearMap) 0 L) < 1} := by
  rw [ae_channelPullback_decay_all_terminals_iff_zero hT hstate hθ.toMeasurePreserving hshift,
    ae_channelPullback_decay_iff_channelTimeWindow_decay hT hstate hθ.toMeasurePreserving hshift]
  constructor
  · intro h
    obtain ⟨L, hL, hhalf⟩ :=
      exists_posMeasure_half_channelTimeWindow_of_ae_tendsto (s := 0) hμ h
    refine ⟨L, hL, hhalf.trans_le (measure_mono ?_)⟩
    exact fun _ hx => lt_of_le_of_lt hx (by norm_num : (1 : ℝ) / 2 < 1)
  · intro h
    exact ((ae_tendsto_traceMemoryCoefficient_channelTimeWindow_iff_posMeasure_lt
      hT hstate hθ hμ hshift).2 h).mono fun _ hω => hω 0

section Replacement

variable [MeasurableSpace (Matrix (Fin d) (Fin d) ℂ)]
  [BorelSpace (Matrix (Fin d) (Fin d) ℂ)]

/-- Almost-sure forward decay alone gives both asymptotic replacements and
a measurable stationary state. Every other measurable stationary state
agrees with it almost everywhere. -/
theorem exists_measurable_stationary_twoSided_replacement_of_forward_decay
    [IsFiniteMeasure μ] {θ : Ω → Ω} (hT : ∀ t, Measurable (T t))
    (hstate : ∀ ω t, Set.MapsTo (T t ω) (densityMatrices d) (densityMatrices d))
    (hθ : MeasurePreserving θ μ μ) (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω)
    {τ : Mat} (hτ : τ ∈ densityMatrices d)
    (hf : ∀ᵐ ω ∂μ, Tendsto (fun n => traceMemoryCoefficient
      (channelTimeWindow (fun t => (T t ω).toLinearMap) 0 n)) atTop (𝓝 0)) :
    ∃ η : Ω → Mat, Measurable η ∧ (∀ ω, η ω ∈ densityMatrices d) ∧
      (∀ᵐ ω ∂μ, η (θ ω) = T 0 ω (η ω) ∧
        Tendsto (fun n => inducedTraceNorm
          (channelPullbackWindow (fun s => (T s ω).toLinearMap) 0 n -
            tracePrepareMap (α := Fin d) (η ω))) atTop (𝓝 0) ∧
        Tendsto (fun n => inducedTraceNorm
          (channelTimeWindow (fun s => (T s ω).toLinearMap) 0 n -
            tracePrepareMap (α := Fin d) (η ((θ^[n]) ω)))) atTop (𝓝 0)) ∧
      ∀ ζ : Ω → Mat, Measurable ζ → (∀ᵐ ω ∂μ, ζ ω ∈ densityMatrices d) →
        (∀ᵐ ω ∂μ, ζ (θ ω) = T 0 ω (ζ ω)) → η =ᵐ[μ] ζ := by
  have hp := (ae_channelPullback_decay_iff_channelTimeWindow_decay hT hstate hθ hshift).2 hf
  obtain ⟨η, hm, hs, hη⟩ :=
    exists_measurable_stationary_twoSided_replacement hT hstate hθ hshift hτ hp hf
  refine ⟨η, hm, hs, hη, fun ζ hζm hζs hζ => ?_⟩
  exact ae_eq_measurable_stationary_states_of_channelPullback_decay hT hθ hshift hp hm hζm
    (Eventually.of_forall hs) hζs (hη.mono fun _ hw => hw.1) hζ

end Replacement

end Matrix
