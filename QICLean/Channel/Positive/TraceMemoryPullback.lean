/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QICLean.Channel.Positive.TraceMemoryReplacement

/-!
# Pullback replacement for two-sided channel products

At fixed terminal time, trace-memory decay makes the images of every
reference state converge to one state. The induced trace norm converges to
replacement by that state. The limiting states are unique and obey the
one-step evolution law.

See Pathirana, *Asymptotic Replacement for Quantum Channel Products*,
Theorem 2. Pullback limits are indexed by the natural length of the window:
at terminal time `t`, length `n` starts at `t - n`.
-/

open Filter
open scoped Matrix Matrix.Norms.Frobenius Topology

noncomputable section

namespace Matrix

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "End" => Module.End ℂ Mat

/-- A chronological product of `n` maps starting at the integer time `s`.
The last step is on the left. -/
def channelTimeWindow (T : ℤ → End) (s : ℤ) : ℕ → End
  | 0 => 1
  | n + 1 => T (s + (n : ℤ)) * channelTimeWindow T s n

/-- Splitting a time window composes the later window after the earlier one. -/
theorem channelTimeWindow_add (T : ℤ → End) (s : ℤ) (m n : ℕ) :
    channelTimeWindow T s (m + n) =
      channelTimeWindow T (s + (m : ℤ)) n * channelTimeWindow T s m := by
  induction n with
  | zero => simp [channelTimeWindow]
  | succ n ih =>
    rw [Nat.add_succ, channelTimeWindow, channelTimeWindow, ih, mul_assoc]
    rw [Nat.cast_add, add_assoc]

/-- Every chronological window preserves states if each step does. -/
theorem channelTimeWindow_mapsTo (T : ℤ → End)
    (hT : ∀ t, Set.MapsTo (T t) (densityMatrices d) (densityMatrices d))
    (s : ℤ) (n : ℕ) :
    Set.MapsTo (channelTimeWindow T s n) (densityMatrices d) (densityMatrices d) := by
  induction n with
  | zero => intro X hX; exact hX
  | succ n ih =>
    intro X hX
    exact hT (s + n) (ih hX)

/-- The length-`n` window ending at time `t`. -/
def channelPullbackWindow (T : ℤ → End) (t : ℤ) (n : ℕ) : End :=
  channelTimeWindow T (t - (n : ℤ)) n

/-- The window from start time `s` to terminal time `t`.
For `s > t` this definition gives the identity rather than reversing time. -/
def channelPastWindow (T : ℤ → End) (t s : ℤ) : End :=
  channelTimeWindow T s (t - s).toNat

/-- Natural lengths and integer initial times tending to the remote past
give the same pullback convergence for every observable of the window. -/
theorem tendsto_channelPastWindow_iff {α : Type*} (T : ℤ → End) (t : ℤ)
    (F : End → α) (l : Filter α) :
    Tendsto (fun s => F (channelPastWindow T t s)) atBot l ↔
      Tendsto (fun n => F (channelPullbackWindow T t n)) atTop l := by
  have hs : Tendsto (fun n : ℕ => t - (n : ℤ)) atTop atBot := by
    refine tendsto_atBot.2 fun b => eventually_atTop.2 ⟨(t - b).toNat, ?_⟩
    intro n hn
    omega
  have hn : Tendsto (fun s : ℤ => (t - s).toNat) atBot atTop := by
    refine tendsto_atTop.2 fun b => eventually_atBot.2 ⟨t - (b : ℤ), ?_⟩
    intro s h
    omega
  constructor
  · intro h
    have hex (n : ℕ) : channelPastWindow T t (t - (n : ℤ)) = channelPullbackWindow T t n := by
      simp [channelPastWindow, channelPullbackWindow, show t - (t - (n : ℤ)) = n by omega]
    simpa only [Function.comp_def, hex] using h.comp hs
  · intro h
    apply (h.comp hn).congr'
    filter_upwards [eventually_atBot.2 ⟨t, fun s hs' => hs'⟩] with s hst
    change F (channelPullbackWindow T t (t - s).toNat) = F (channelPastWindow T t s)
    rw [channelPullbackWindow, channelPastWindow, Int.toNat_of_nonneg (sub_nonneg.mpr hst)]
    rw [sub_sub_cancel]

/-- A longer pullback window is the same terminal suffix applied after
an earlier window. -/
theorem channelPullbackWindow_add (T : ℤ → End) (t : ℤ) (m n : ℕ) :
    channelPullbackWindow T t (m + n) =
      channelPullbackWindow T t n * channelTimeWindow T (t - ((m + n : ℕ) : ℤ)) m := by
  unfold channelPullbackWindow
  rw [channelTimeWindow_add]
  rw [show t - ((m + n : ℕ) : ℤ) + (m : ℤ) = t - (n : ℤ) by omega]

/-- Advancing the terminal time and increasing the length by one appends
one step on the left, while leaving the start time unchanged. -/
theorem channelPullbackWindow_succ_terminal (T : ℤ → End) (t : ℤ) (n : ℕ) :
    channelPullbackWindow T (t + 1) (n + 1) = T t * channelPullbackWindow T t n := by
  unfold channelPullbackWindow
  rw [show t + 1 - ((n + 1 : ℕ) : ℤ) = t - (n : ℤ) by omega, channelTimeWindow]
  rw [sub_add_cancel]

/-- If two windows at the same terminal time are at least as long as a
common suffix, the trace-norm distance of their evolved states is bounded
by twice the memory coefficient of the suffix. -/
theorem traceNorm_channelPullbackWindow_sub_le (T : ℤ → End)
    (hT : ∀ t, Set.MapsTo (T t) (densityMatrices d) (densityMatrices d))
    (t : ℤ) {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    {ρ σ : Mat} (hρ : ρ ∈ densityMatrices d) (hσ : σ ∈ densityMatrices d) :
    traceNorm (channelPullbackWindow T t m ρ - channelPullbackWindow T t n σ) ≤
      2 * traceMemoryCoefficient (channelPullbackWindow T t k) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm k i, add_comm k j, channelPullbackWindow_add, channelPullbackWindow_add]
  simp only [Module.End.mul_apply]
  exact traceNorm_map_sub_le_two_mul_traceMemoryCoefficient _
    (channelTimeWindow_mapsTo T hT _ _ hρ) (channelTimeWindow_mapsTo T hT _ _ hσ)

private theorem cauchySeq_channelPullbackWindow_apply (T : ℤ → End)
    (hT : ∀ t, Set.MapsTo (T t) (densityMatrices d) (densityMatrices d))
    (t : ℤ) (hdecay : Tendsto (fun n => traceMemoryCoefficient (channelPullbackWindow T t n))
      atTop (nhds 0)) {τ : Mat} (hτ : τ ∈ densityMatrices d) :
    CauchySeq (fun n => channelPullbackWindow T t n τ) := by
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  have hsmall : ∀ᶠ n in atTop, traceMemoryCoefficient (channelPullbackWindow T t n) < ε / 2 :=
    hdecay.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨k, hk⟩ := eventually_atTop.1 hsmall
  refine ⟨k, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  exact (frobenius_norm_le_traceNorm _).trans_lt
    ((traceNorm_channelPullbackWindow_sub_le T hT t hm hn hτ hτ).trans_lt
      (by linarith only [hk k le_rfl]))

private theorem tendsto_traceNorm_sub_zero {u : ℕ → Mat} {A : Mat}
    (h : Tendsto u atTop (nhds A)) :
    Tendsto (fun n => traceNorm (u n - A)) atTop (nhds 0) := by
  have hn := tendsto_iff_norm_sub_tendsto_zero.1 h
  have hc : Tendsto (fun _ : ℕ => Real.sqrt d) atTop (nhds (Real.sqrt d)) := tendsto_const_nhds
  apply squeeze_zero (fun _ => traceNorm_nonneg _) (fun n =>
    traceNorm_le_sqrt_dim_mul_frobenius_norm (u n - A))
  simpa only [mul_zero] using hc.mul hn

/-- At fixed terminal time, trace-memory loss produces a unique state
limit that is independent of the reference state. -/
theorem exists_channelPullback_state_limit (T : ℤ → End)
    (hT : ∀ t, Set.MapsTo (T t) (densityMatrices d) (densityMatrices d))
    (t : ℤ) (hdecay : Tendsto (fun n => traceMemoryCoefficient (channelPullbackWindow T t n))
      atTop (nhds 0)) {τ : Mat} (hτ : τ ∈ densityMatrices d) :
    ∃ η ∈ densityMatrices d, ∀ σ ∈ densityMatrices d,
      Tendsto (fun n => channelPullbackWindow T t n σ) atTop (nhds η) := by
  obtain ⟨η, hη⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_channelPullbackWindow_apply T hT t hdecay hτ)
  have hηstate : η ∈ densityMatrices d :=
    densityMatrices_isCompact.isClosed.mem_of_tendsto hη
      (Eventually.of_forall fun n => channelTimeWindow_mapsTo T hT _ n hτ)
  refine ⟨η, hηstate, fun σ hσ => ?_⟩
  have h2 : Tendsto (fun n => 2 * traceMemoryCoefficient (channelPullbackWindow T t n))
      atTop (nhds 0) := by
    have hc : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds 2) := tendsto_const_nhds
    simpa only [mul_zero] using hc.mul hdecay
  have hd : Tendsto (fun n => ‖channelPullbackWindow T t n σ -
      channelPullbackWindow T t n τ‖) atTop (nhds 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      (frobenius_norm_le_traceNorm _).trans
        (traceNorm_channelPullbackWindow_sub_le T hT t (k := n) le_rfl le_rfl hσ hτ)) h2
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hlim := hd.add (tendsto_iff_norm_sub_tendsto_zero.1 hη)
  have he (n : ℕ) :
      ‖channelPullbackWindow T t n σ - η‖ ≤
        ‖channelPullbackWindow T t n σ - channelPullbackWindow T t n τ‖ +
        ‖channelPullbackWindow T t n τ - η‖ := by
    calc
      _ = ‖(channelPullbackWindow T t n σ - channelPullbackWindow T t n τ) +
          (channelPullbackWindow T t n τ - η)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  exact squeeze_zero (fun _ => norm_nonneg _) he (by simpa only [add_zero] using hlim)

/-- The state limit and trace-memory decay give induced-norm convergence to
replacement by that limit. -/
theorem tendsto_channelPullbackWindow_inducedTraceNorm_sub (T : ℤ → End) (t : ℤ)
    (hdecay : Tendsto (fun n => traceMemoryCoefficient (channelPullbackWindow T t n))
      atTop (nhds 0)) {τ η : Mat} (hτ : τ ∈ densityMatrices d)
    (hη : Tendsto (fun n => channelPullbackWindow T t n τ) atTop (nhds η)) :
    Tendsto (fun n => inducedTraceNorm
      (channelPullbackWindow T t n - tracePrepareMap (α := Fin d) η)) atTop (nhds 0) := by
  let W := channelPullbackWindow T t
  let R (X : Mat) : End := tracePrepareMap X
  have h4 : Tendsto (fun n => 4 * traceMemoryCoefficient (W n)) atTop (nhds 0) := by
    have hc : Tendsto (fun _ : ℕ => (4 : ℝ)) atTop (nhds 4) := tendsto_const_nhds
    simpa only [mul_zero] using hc.mul hdecay
  have hstate := tendsto_traceNorm_sub_zero hη
  refine squeeze_zero (g := fun n => 4 * traceMemoryCoefficient (W n) + traceNorm (W n τ - η))
    (fun _ => inducedTraceNorm_nonneg _) (fun n => ?_) ?_
  · change inducedTraceNorm (W n - R η) ≤
      4 * traceMemoryCoefficient (W n) + traceNorm (W n τ - η)
    rw [show W n - R η = (W n - R (W n τ)) + (R (W n τ) - R η) by abel]
    apply (inducedTraceNorm_add_le _ _).trans
    apply add_le_add (inducedTraceNorm_sub_tracePrepare_le_four_mul_traceMemoryCoefficient _ hτ)
    exact (inducedTraceNorm_sub_tracePrepare_eq _ _ hτ).le
  · simpa only [add_zero] using h4.add hstate

/-- Testing convergence to a replacement on a density input recovers
convergence of the evolved input to the prepared state. -/
theorem tendsto_channelPullbackWindow_apply_of_inducedTraceNorm (T : ℤ → End) (t : ℤ)
    {τ η : Mat} (hτ : τ ∈ densityMatrices d)
    (hη : Tendsto (fun n => inducedTraceNorm
      (channelPullbackWindow T t n - tracePrepareMap (α := Fin d) η)) atTop (nhds 0)) :
    Tendsto (fun n => channelPullbackWindow T t n τ) atTop (nhds η) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hη
  have h := traceNorm_map_le_inducedTraceNorm
    (channelPullbackWindow T t n - tracePrepareMap (α := Fin d) η) τ
  rw [LinearMap.sub_apply, tracePrepareMap_apply, hτ.2, one_smul,
    traceNorm_eq_one_of_density hτ, mul_one] at h
  exact (frobenius_norm_le_traceNorm _).trans h

/-- A pullback replacement family consists of one state per terminal time,
with convergence of the corresponding windows in induced trace norm. -/
def IsChannelPullbackReplacement (T : ℤ → End) (η : ℤ → Mat) : Prop :=
  (∀ t, η t ∈ densityMatrices d) ∧
    ∀ t, Tendsto (fun n => inducedTraceNorm
      (channelPullbackWindow T t n - tracePrepareMap (α := Fin d) (η t))) atTop (nhds 0)

/-- Trace-memory decay for every fixed terminal time is equivalent to the
existence of a unique family of pullback replacements (Pathirana, Theorem 2). -/
theorem channelPullback_decay_iff_existsUnique_replacement (T : ℤ → End)
    (hT : ∀ t, Set.MapsTo (T t) (densityMatrices d) (densityMatrices d))
    {τ : Mat} (hτ : τ ∈ densityMatrices d) :
    (∀ t, Tendsto (fun n => traceMemoryCoefficient (channelPullbackWindow T t n))
      atTop (nhds 0)) ↔ ∃! η, IsChannelPullbackReplacement T η := by
  constructor
  · intro h
    choose η hηstate hη using fun t => exists_channelPullback_state_limit T hT t (h t) hτ
    refine ⟨η, ⟨hηstate, fun t =>
      tendsto_channelPullbackWindow_inducedTraceNorm_sub T t (h t) hτ (hη t τ hτ)⟩, ?_⟩
    intro ζ hζ
    funext t
    exact tendsto_nhds_unique
      (tendsto_channelPullbackWindow_apply_of_inducedTraceNorm T t hτ (hζ.2 t)) (hη t τ hτ)
  · rintro ⟨η, hη, _⟩ t
    exact squeeze_zero (fun _ => traceMemoryCoefficient_nonneg _) (fun n =>
      traceMemoryCoefficient_le_inducedTraceNorm_sub_tracePrepare
        (channelPullbackWindow T t n) (η t)) (hη.2 t)

/-- Pullback centers evolve by the original one-step channel. -/
theorem IsChannelPullbackReplacement.step {T : ℤ → End} {η : ℤ → Mat}
    (hη : IsChannelPullbackReplacement T η) (t : ℤ) :
    η (t + 1) = T t (η t) := by
  have hhere := tendsto_channelPullbackWindow_apply_of_inducedTraceNorm T t (hη.1 t) (hη.2 t)
  have hnext :=
    (tendsto_channelPullbackWindow_apply_of_inducedTraceNorm T (t + 1) (hη.1 t)
      (hη.2 (t + 1))).comp (tendsto_add_atTop_nat 1)
  have hstep := (T t).continuous_of_finiteDimensional.continuousAt.tendsto.comp hhere
  apply tendsto_nhds_unique hnext
  simpa only [Function.comp_def, channelPullbackWindow_succ_terminal, Module.End.mul_apply]
    using hstep

/-- The one-step law transports a pullback center through any forward window. -/
theorem IsChannelPullbackReplacement.apply_window {T : ℤ → End} {η : ℤ → Mat}
    (hη : IsChannelPullbackReplacement T η) (t : ℤ) (n : ℕ) :
    channelTimeWindow T t n (η t) = η (t + (n : ℤ)) := by
  induction n with
  | zero => simp [channelTimeWindow]
  | succ n ih =>
    rw [channelTimeWindow, Module.End.mul_apply, ih, ← hη.step, Nat.cast_succ, add_assoc]

/-- The state at the earlier endpoint is transported to the terminal center. -/
theorem IsChannelPullbackReplacement.apply_pullback_window {T : ℤ → End} {η : ℤ → Mat}
    (hη : IsChannelPullbackReplacement T η) (t : ℤ) (n : ℕ) :
    channelPullbackWindow T t n (η (t - (n : ℤ))) = η t := by
  rw [channelPullbackWindow, hη.apply_window, sub_add_cancel]

/-- Every input state is within twice the suffix coefficient of the
canonical terminal state (Pathirana, Proposition 3.6). -/
theorem IsChannelPullbackReplacement.state_error_le {T : ℤ → End} {η : ℤ → Mat}
    (hη : IsChannelPullbackReplacement T η) (t : ℤ) (n : ℕ)
    {τ : Mat} (hτ : τ ∈ densityMatrices d) :
    traceNorm (channelPullbackWindow T t n τ - η t) ≤
      2 * traceMemoryCoefficient (channelPullbackWindow T t n) := by
  rw [← hη.apply_pullback_window t n]
  exact traceNorm_map_sub_le_two_mul_traceMemoryCoefficient _ hτ (hη.1 _)

/-- The earlier boundary state serves as the reference for a quantitative
induced-norm bound to the canonical terminal replacement. -/
theorem IsChannelPullbackReplacement.pullback_error_le {T : ℤ → End} {η : ℤ → Mat}
    (hη : IsChannelPullbackReplacement T η) (t : ℤ) (n : ℕ) :
    inducedTraceNorm (channelPullbackWindow T t n - tracePrepareMap (α := Fin d) (η t)) ≤
      4 * traceMemoryCoefficient (channelPullbackWindow T t n) := by
  rw [← hη.apply_pullback_window t n]
  exact inducedTraceNorm_sub_tracePrepare_le_four_mul_traceMemoryCoefficient _ (hη.1 _)

/-- Pullback centers also approximate forward windows whenever their
forward trace-memory coefficients are small. -/
theorem IsChannelPullbackReplacement.forward_error_le {T : ℤ → End} {η : ℤ → Mat}
    (hη : IsChannelPullbackReplacement T η) (t : ℤ) (n : ℕ) :
    inducedTraceNorm (channelTimeWindow T t n -
      tracePrepareMap (α := Fin d) (η (t + (n : ℤ)))) ≤
        4 * traceMemoryCoefficient (channelTimeWindow T t n) := by
  rw [← hη.apply_window]
  exact inducedTraceNorm_sub_tracePrepare_le_four_mul_traceMemoryCoefficient _ (hη.1 t)

/-- Replacement by any evolved reference state converges to replacement
by the canonical terminal state. -/
theorem IsChannelPullbackReplacement.tendsto_reference_replacement
    {T : ℤ → End} {η : ℤ → Mat} (hη : IsChannelPullbackReplacement T η)
    (t : ℤ) {τ : Mat} (hτ : τ ∈ densityMatrices d) :
    Tendsto (fun n => inducedTraceNorm
      (tracePrepareMap (α := Fin d) (channelPullbackWindow T t n τ) -
        tracePrepareMap (η t))) atTop (nhds 0) := by
  simpa only [inducedTraceNorm_sub_tracePrepare_eq _ _ hτ] using tendsto_traceNorm_sub_zero
    (tendsto_channelPullbackWindow_apply_of_inducedTraceNorm T t hτ (hη.2 t))

/-- If the forward window also loses memory, the same pullback boundary
family gives its asymptotic replacement channels. -/
theorem IsChannelPullbackReplacement.tendsto_forward_replacement
    {T : ℤ → End} {η : ℤ → Mat} (hη : IsChannelPullbackReplacement T η) (t : ℤ)
    (hforward : Tendsto (fun n => traceMemoryCoefficient (channelTimeWindow T t n))
      atTop (nhds 0)) :
    Tendsto (fun n => inducedTraceNorm (channelTimeWindow T t n -
      tracePrepareMap (α := Fin d) (η (t + (n : ℤ))))) atTop (nhds 0) := by
  apply squeeze_zero (fun _ => inducedTraceNorm_nonneg _) (hη.forward_error_le t)
  have hc : Tendsto (fun _ : ℕ => (4 : ℝ)) atTop (nhds 4) := tendsto_const_nhds
  simpa only [mul_zero] using hc.mul hforward

end Matrix
