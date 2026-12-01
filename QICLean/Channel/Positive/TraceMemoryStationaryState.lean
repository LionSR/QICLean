/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QICLean.Channel.Positive.TraceMemoryMeasurability
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Measurable stationary states from pullback memory loss

At each terminal time, almost-sure trace-memory decay gives a measurable
state which represents the pullback limit in induced trace norm. For a
stationary sequence, the time-zero representative satisfies the stationary
state equation almost everywhere. This construction needs neither
ergodicity nor completeness of the probability space.

See Pathirana, *Asymptotic Replacement for Quantum Channel Products*,
Section 4.3 (arXiv:2605.00157).
-/

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius Topology

noncomputable section

namespace Matrix

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "End" => FrobeniusCLM d d

noncomputable local instance (n : ℕ) : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.frobeniusNormedAddCommGroup

-- Use the metric topology when elaborating measurable maps and their limits.
noncomputable local instance (priority := high) (n : ℕ) :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.frobeniusNormedAddCommGroup : NormedAddCommGroup
    (Matrix (Fin n) (Fin n) ℂ)).toMetricSpace
    |>.toUniformSpace.toTopologicalSpace

noncomputable local instance (n : ℕ) : NormedSpace ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.frobeniusNormedSpace

variable {μ : Measure Ω} {T : ℤ → Ω → FrobeniusCLM d d}

local notation "W[" T "]" => fun ω t n =>
  channelPullbackWindow (fun s => ContinuousLinearMap.toLinearMap (T s ω)) t n

omit [MeasurableSpace Ω] in
/-- Translating the sample by one shift advances the terminal time of
every pullback window by one, without changing its length. -/
theorem channelPullbackWindow_shift {θ : Ω → Ω}
    (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω) (ω : Ω) (t : ℤ) (n : ℕ) :
    W[T] (θ ω) t n = W[T] ω (t + 1) n := by
  change channelTimeWindow (fun s => (T s (θ ω)).toLinearMap) (t - (n : ℤ)) n =
    channelTimeWindow (fun s => (T s ω).toLinearMap) (t + 1 - (n : ℤ)) n
  rw [channelTimeWindow_eq_of_shift (T := fun s => (T s ω).toLinearMap) (a := 1)
    (fun s => congrArg ContinuousLinearMap.toLinearMap (hshift ω s))]
  congr 1
  omega

section MeasurableStates

variable [MeasurableSpace (Matrix (Fin d) (Fin d) ℂ)]
  [BorelSpace (Matrix (Fin d) (Fin d) ℂ)]
  [MeasurableSpace (FrobeniusCLM d d)] [BorelSpace (FrobeniusCLM d d)]

/-- Applying a fixed pullback window to a fixed matrix gives a measurable
matrix-valued function of the environment. -/
theorem measurable_channelPullbackWindow_apply (hT : ∀ t, Measurable (T t))
    (t : ℤ) (n : ℕ) (X : Mat) : Measurable (fun ω => W[T] ω t n X) := by
  exact (ContinuousLinearMap.apply ℂ Mat X).continuous.measurable.comp
    (measurable_channelTimeWindow hT (t - (n : ℤ)) n)

/-- Almost-sure memory loss at a fixed terminal time gives a measurable
version of the state limit, taking values in the density matrices everywhere. -/
theorem exists_measurable_channelPullback_state_limit
    (hT : ∀ t, Measurable (T t))
    (hstate : ∀ ω t, Set.MapsTo (T t ω) (densityMatrices d) (densityMatrices d))
    {τ : Mat} (hτ : τ ∈ densityMatrices d) (t : ℤ)
    (hdecay : ∀ᵐ ω ∂μ, Tendsto (fun n => traceMemoryCoefficient (W[T] ω t n))
      atTop (𝓝 0)) :
    ∃ η : Ω → Mat, Measurable η ∧ (∀ ω, η ω ∈ densityMatrices d) ∧
      ∀ᵐ ω ∂μ, ∀ σ ∈ densityMatrices d,
        Tendsto (fun n => W[T] ω t n σ) atTop (𝓝 (η ω)) := by
  have hex : ∀ᵐ ω ∂μ, ∃ l : Mat, Tendsto (fun n => W[T] ω t n τ) atTop (𝓝 l) :=
    hdecay.mono fun ω hw => by
      obtain ⟨l, _, hl⟩ :=
        exists_channelPullback_state_limit (fun s => (T s ω).toLinearMap)
          (hstate ω) t hw hτ
      exact ⟨l, hl τ hτ⟩
  obtain ⟨f, hf, hlim⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n => (measurable_channelPullbackWindow_apply hT t n τ).aemeasurable) hex
  classical
  let G := {ω | f ω ∈ densityMatrices d}
  have : OpensMeasurableSpace Mat := ⟨BorelSpace.measurable_eq.ge⟩
  have hclosed : IsClosed (densityMatrices d) := densityMatrices_isCompact.isClosed
  have hG : MeasurableSet G := hf hclosed.measurableSet
  let η : Ω → Mat := G.piecewise f (fun _ => τ)
  refine ⟨η, hf.piecewise hG measurable_const, ?_, ?_⟩
  · intro ω
    by_cases hw : ω ∈ G
    · rw [show η ω = f ω from Set.piecewise_eq_of_mem G f _ hw]
      exact hw
    · rw [show η ω = τ from Set.piecewise_eq_of_notMem G f _ hw]
      exact hτ
  · filter_upwards [hlim, hdecay] with ω hw hd
    obtain ⟨l, hlstate, hl⟩ :=
      exists_channelPullback_state_limit (fun s => (T s ω).toLinearMap)
        (hstate ω) t hd hτ
    have hlf : l = f ω := tendsto_nhds_unique (hl τ hτ) hw
    have hwG : ω ∈ G := by
      change f ω ∈ densityMatrices d
      rw [← hlf]
      exact hlstate
    rw [show η ω = f ω from Set.piecewise_eq_of_mem G f _ hwG, ← hlf]
    exact hl

/-- With almost-sure memory loss at all integer terminals, the limiting
replacement states can be chosen measurably at every terminal. A single
conull event carries the induced trace-norm convergence and the one-step
evolution law simultaneously at all terminals. -/
theorem exists_measurable_channelPullbackReplacement
    (hT : ∀ t, Measurable (T t))
    (hstate : ∀ ω t, Set.MapsTo (T t ω) (densityMatrices d) (densityMatrices d))
    {τ : Mat} (hτ : τ ∈ densityMatrices d)
    (hdecay : ∀ᵐ ω ∂μ, ∀ t, Tendsto (fun n => traceMemoryCoefficient (W[T] ω t n))
      atTop (𝓝 0)) :
    ∃ η : ℤ → Ω → Mat, (∀ t, Measurable (η t)) ∧
      (∀ ω t, η t ω ∈ densityMatrices d) ∧
      ∀ᵐ ω ∂μ, IsChannelPullbackReplacement (fun s => (T s ω).toLinearMap) (fun t => η t ω) ∧
        ∀ t, η (t + 1) ω = T t ω (η t ω) := by
  choose η hηmeas hηstate hηlim using fun t =>
    exists_measurable_channelPullback_state_limit hT hstate hτ t (hdecay.mono fun _ hw => hw t)
  refine ⟨η, hηmeas, fun ω t => hηstate t ω, ?_⟩
  filter_upwards [hdecay, ae_all_iff.2 hηlim] with ω hd hlim
  have hrep : IsChannelPullbackReplacement (fun s => (T s ω).toLinearMap) (fun t => η t ω) :=
    ⟨fun t => hηstate t ω, fun t =>
      tendsto_channelPullbackWindow_inducedTraceNorm_sub (fun s => (T s ω).toLinearMap)
        t (hd t) hτ (hlim t τ hτ)⟩
  exact ⟨hrep, hrep.step⟩

/-- Pullback memory loss at time zero yields a measurable stationary state.
It is a density matrix on every sample, satisfies the stationary equation
almost everywhere, and is the induced trace-norm pullback replacement
at time zero almost everywhere. Ergodicity and invertibility are not needed. -/
theorem exists_measurable_stationary_channelPullback_state {θ : Ω → Ω}
    (hT : ∀ t, Measurable (T t))
    (hstate : ∀ ω t, Set.MapsTo (T t ω) (densityMatrices d) (densityMatrices d))
    (hθ : MeasurePreserving θ μ μ) (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω)
    {τ : Mat} (hτ : τ ∈ densityMatrices d)
    (hdecay : ∀ᵐ ω ∂μ, Tendsto (fun n => traceMemoryCoefficient (W[T] ω 0 n))
      atTop (𝓝 0)) :
    ∃ η : Ω → Mat, Measurable η ∧ (∀ ω, η ω ∈ densityMatrices d) ∧
      ∀ᵐ ω ∂μ, η (θ ω) = T 0 ω (η ω) ∧
        Tendsto (fun n => inducedTraceNorm (W[T] ω 0 n - tracePrepareMap (α := Fin d) (η ω)))
          atTop (𝓝 0) := by
  obtain ⟨η, hηmeas, hηstate, hηlim⟩ :=
    exists_measurable_channelPullback_state_limit hT hstate hτ 0 hdecay
  refine ⟨η, hηmeas, hηstate, ?_⟩
  filter_upwards [hdecay, hηlim, hθ.quasiMeasurePreserving.ae hηlim] with ω hd hw hb
  refine ⟨?_, tendsto_channelPullbackWindow_inducedTraceNorm_sub
    (fun s => (T s ω).toLinearMap) 0 hd hτ (hw τ hτ)⟩
  have hb' := (hb τ hτ).comp (tendsto_add_atTop_nat 1)
  have hc := (T 0 ω).continuous.continuousAt.tendsto.comp (hw τ hτ)
  apply tendsto_nhds_unique hb'
  simpa only [Function.comp_def, channelPullbackWindow_shift hshift,
    channelPullbackWindow_succ_terminal, Module.End.mul_apply,
    ContinuousLinearMap.coe_coe] using hc

end MeasurableStates

/-- A stationary orbit is represented at time zero by the finite
pullback of its state at the corresponding inverse iterate, simultaneously
for every length. Only almost-sure stationarity is required. -/
theorem ae_stationary_state_eq_channelPullbackWindow_apply {θ : Ω ≃ᵐ Ω}
    (hθ : MeasurePreserving θ μ μ) (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω)
    {η : Ω → Mat} (hη : ∀ᵐ ω ∂μ, η (θ ω) = T 0 ω (η ω)) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, η ω = W[T] ω 0 n (η (((θ.symm : Ω → Ω)^[n]) ω)) := by
  let back := (θ.symm : Ω → Ω)
  have hback : ∀ ω t, T t (back ω) = T (t - 1) ω := by
    intro ω t
    have h := hshift (back ω) (t - 1)
    change T (t - 1) (θ (θ.symm ω)) = T (t - 1 + 1) (back ω) at h
    simpa only [θ.apply_symm_apply, sub_add_cancel] using h.symm
  have hiter (ω : Ω) (n : ℕ) (t : ℤ) :
      T t ((back^[n]) ω) = T (t - (n : ℤ)) ω := by
    induction n generalizing t with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hback, ih]
      congr 1
      omega
  have hpaths : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      η (θ ((back^[n]) ω)) = T 0 ((back^[n]) ω) (η ((back^[n]) ω)) :=
    ae_all_iff.2 fun n => ((hθ.symm θ).iterate n).quasiMeasurePreserving.ae hη
  filter_upwards [hpaths] with ω hw
  intro n
  induction n with
  | zero => simp [channelPullbackWindow, channelTimeWindow]
  | succ n ih =>
    have hstep := hw (n + 1)
    rw [hiter ω (n + 1) 0] at hstep
    rw [show θ ((back^[n + 1]) ω) = (back^[n]) ω by
      rw [Function.iterate_succ_apply']; exact θ.apply_symm_apply _] at hstep
    calc
      η ω = W[T] ω 0 n (η ((back^[n]) ω)) := ih
      _ = W[T] ω 0 (n + 1) (η ((back^[n + 1]) ω)) := by
        change channelPullbackWindow _ 0 n _ = channelPullbackWindow _ 0 (n + 1) _
        rw [show n + 1 = 1 + n by omega, channelPullbackWindow_add, channelTimeWindow,
          channelTimeWindow, Nat.cast_zero, add_zero, mul_one, Module.End.mul_apply]
        rw [show n + 1 = 1 + n by omega] at hstep
        rw [hstep]
        rfl

/-- On an invertible stationary base, pullback memory loss makes the
stationary state unique almost everywhere. The comparison only needs
the two state functions to be density-valued almost everywhere. -/
theorem ae_eq_stationary_state_of_channelPullback_decay {θ : Ω ≃ᵐ Ω}
    (hθ : MeasurePreserving θ μ μ) (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω)
    (hdecay : ∀ᵐ ω ∂μ, Tendsto (fun n => traceMemoryCoefficient (W[T] ω 0 n))
      atTop (𝓝 0)) {η ζ : Ω → Mat}
    (hηstate : ∀ᵐ ω ∂μ, η ω ∈ densityMatrices d)
    (hζstate : ∀ᵐ ω ∂μ, ζ ω ∈ densityMatrices d)
    (hη : ∀ᵐ ω ∂μ, η (θ ω) = T 0 ω (η ω))
    (hζ : ∀ᵐ ω ∂μ, ζ (θ ω) = T 0 ω (ζ ω)) :
    η =ᵐ[μ] ζ := by
  let back := (θ.symm : Ω → Ω)
  have href : ∀ᵐ ω ∂μ, ∀ n : ℕ, η ((back^[n]) ω) ∈ densityMatrices d ∧
      ζ ((back^[n]) ω) ∈ densityMatrices d := ae_all_iff.2 fun n =>
    ((hθ.symm θ).iterate n).quasiMeasurePreserving.ae (hηstate.and hζstate)
  filter_upwards [hdecay, href, ae_stationary_state_eq_channelPullbackWindow_apply hθ hshift hη,
    ae_stationary_state_eq_channelPullbackWindow_apply hθ hshift hζ] with ω hd hstates hηw hζw
  have hle (n : ℕ) : ‖η ω - ζ ω‖ ≤ 2 * traceMemoryCoefficient (W[T] ω 0 n) := by
    rw [hηw n, hζw n]
    exact (frobenius_norm_le_traceNorm _).trans
      (traceNorm_map_sub_le_two_mul_traceMemoryCoefficient _ (hstates n).1 (hstates n).2)
  have ht : Tendsto (fun n => 2 * traceMemoryCoefficient (W[T] ω 0 n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul 2
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hle) (norm_nonneg _)))

/-- The pullback error to any stationary state on an invertible base is
bounded by four times the memory coefficient at every length on one
conull event, regardless of whether the coefficients converge to zero. -/
theorem ae_channelPullbackWindow_stationary_replacement_le {θ : Ω ≃ᵐ Ω}
    (hθ : MeasurePreserving θ μ μ) (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω)
    {η : Ω → Mat} (hstate : ∀ᵐ ω ∂μ, η ω ∈ densityMatrices d)
    (hη : ∀ᵐ ω ∂μ, η (θ ω) = T 0 ω (η ω)) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ,
      inducedTraceNorm (W[T] ω 0 n - tracePrepareMap (α := Fin d) (η ω)) ≤
        4 * traceMemoryCoefficient (W[T] ω 0 n) := by
  have href : ∀ᵐ ω ∂μ, ∀ n : ℕ, η (((θ.symm : Ω → Ω)^[n]) ω) ∈ densityMatrices d :=
    ae_all_iff.2 fun n => ((hθ.symm θ).iterate n).quasiMeasurePreserving.ae hstate
  filter_upwards [href, ae_stationary_state_eq_channelPullbackWindow_apply hθ hshift hη] with
    ω hs hw
  intro n
  rw [hw n]
  exact inducedTraceNorm_sub_tracePrepare_le_four_mul_traceMemoryCoefficient _ (hs n)

/-- A finite forward window carries the stationary state to the state at
the shifted environment, on one conull event for all lengths. -/
theorem ae_stationary_state_eq_channelTimeWindow_apply {θ : Ω → Ω}
    (hθ : MeasurePreserving θ μ μ) (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω)
    {η : Ω → Mat} (hη : ∀ᵐ ω ∂μ, η (θ ω) = T 0 ω (η ω)) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, η ((θ^[n]) ω) =
      channelTimeWindow (fun s => (T s ω).toLinearMap) 0 n (η ω) := by
  have hiter (ω : Ω) (n : ℕ) (t : ℤ) :
      T t ((θ^[n]) ω) = T (t + (n : ℤ)) ω := by
    induction n generalizing t with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hshift, ih]
      congr 1
      omega
  have hpath : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      η (θ ((θ^[n]) ω)) = T 0 ((θ^[n]) ω) (η ((θ^[n]) ω)) :=
    ae_all_iff.2 fun n => (hθ.iterate n).quasiMeasurePreserving.ae hη
  filter_upwards [hpath] with ω hw
  intro n
  induction n with
  | zero => simp [channelTimeWindow]
  | succ n ih =>
    rw [Function.iterate_succ_apply', hw n, hiter, ih, channelTimeWindow,
      Module.End.mul_apply]
    rfl

/-- The forward replacement error to the stationary state at the shifted
environment is bounded by four times the forward memory coefficient.
This estimate does not need an invertible base. -/
theorem ae_channelTimeWindow_stationary_replacement_le {θ : Ω → Ω}
    (hθ : MeasurePreserving θ μ μ) (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω)
    {η : Ω → Mat} (hstate : ∀ᵐ ω ∂μ, η ω ∈ densityMatrices d)
    (hη : ∀ᵐ ω ∂μ, η (θ ω) = T 0 ω (η ω)) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ,
      inducedTraceNorm (channelTimeWindow (fun s => (T s ω).toLinearMap) 0 n -
        tracePrepareMap (α := Fin d) (η ((θ^[n]) ω))) ≤
        4 * traceMemoryCoefficient (channelTimeWindow (fun s => (T s ω).toLinearMap) 0 n) := by
  filter_upwards [hstate, ae_stationary_state_eq_channelTimeWindow_apply hθ hshift hη] with
    ω hs hw
  intro n
  rw [hw n]
  exact inducedTraceNorm_sub_tracePrepare_le_four_mul_traceMemoryCoefficient _ hs

section TwoSidedReplacement

variable [MeasurableSpace (Matrix (Fin d) (Fin d) ℂ)]
  [BorelSpace (Matrix (Fin d) (Fin d) ℂ)]
  [MeasurableSpace (FrobeniusCLM d d)] [BorelSpace (FrobeniusCLM d d)]

/-- When both coefficients vanish almost surely, the same measurable stationary
state gives the pullback replacement at time zero and the forward replacement
at the evolving shifted environment (Pathirana, Corollary 4.15). -/
theorem exists_measurable_stationary_twoSided_replacement {θ : Ω → Ω}
    (hT : ∀ t, Measurable (T t))
    (hstate : ∀ ω t, Set.MapsTo (T t ω) (densityMatrices d) (densityMatrices d))
    (hθ : MeasurePreserving θ μ μ) (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω)
    {τ : Mat} (hτ : τ ∈ densityMatrices d)
    (hpast : ∀ᵐ ω ∂μ, Tendsto (fun n => traceMemoryCoefficient (W[T] ω 0 n))
      atTop (𝓝 0))
    (hfut : ∀ᵐ ω ∂μ, Tendsto (fun n => traceMemoryCoefficient
      (channelTimeWindow (fun s => (T s ω).toLinearMap) 0 n)) atTop (𝓝 0)) :
    ∃ η : Ω → Mat, Measurable η ∧ (∀ ω, η ω ∈ densityMatrices d) ∧
      ∀ᵐ ω ∂μ, η (θ ω) = T 0 ω (η ω) ∧
        Tendsto (fun n => inducedTraceNorm (W[T] ω 0 n - tracePrepareMap (α := Fin d) (η ω)))
          atTop (𝓝 0) ∧
        Tendsto (fun n => inducedTraceNorm (channelTimeWindow (fun s => (T s ω).toLinearMap) 0 n -
          tracePrepareMap (α := Fin d) (η ((θ^[n]) ω)))) atTop (𝓝 0) := by
  obtain ⟨η, hm, hs, hη⟩ :=
    exists_measurable_stationary_channelPullback_state hT hstate hθ hshift hτ hpast
  have hb := ae_channelTimeWindow_stationary_replacement_le hθ hshift
    (Eventually.of_forall hs) (hη.mono fun _ hw => hw.1)
  refine ⟨η, hm, hs, ?_⟩
  filter_upwards [hη, hfut, hb] with ω hw hf hbound
  exact ⟨hw.1, hw.2, squeeze_zero (fun _ => inducedTraceNorm_nonneg _) hbound
    (by simpa only [mul_zero] using hf.const_mul 4)⟩

end TwoSidedReplacement

end Matrix
