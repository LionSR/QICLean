/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import QICLean.Channel.Positive.TraceMemoryPullback
import QICLean.Channel.Positive.TraceMemoryRates

/-!
# Trace-memory loss from recurrent good blocks

A positive-probability good block in an ergodic environment is visited
arbitrarily far in the future, and also in the past for an invertible
environment. The window split inequalities turn successive disjoint
visits into a power bound in the number of good blocks.
This is the almost-sure memory-loss part of the good-block criterion in
Pathirana (arXiv:2605.00157, Section 4.2). No rate in elapsed time or
Lyapunov exponent is asserted here.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Ergodic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {θ : Ω → Ω} {G : Set Ω}

/-- An ergodic orbit visits every fixed positive-measure measurable set
arbitrarily late, without an ergodicity assumption on powers. -/
theorem ae_arbitrarily_late_visits (hθ : Ergodic θ μ)
    (hG : MeasurableSet G) (hpos : μ G ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ j ≥ N, (θ^[j]) ω ∈ G := by
  let H : Set Ω := ⋃ j : ℕ, (θ^[j]) ⁻¹' G
  have hH : MeasurableSet H :=
    MeasurableSet.iUnion (fun j ↦ hG.preimage (hθ.measurable.iterate j))
  have hGH : G ⊆ H := fun ω hω ↦ mem_iUnion.2 ⟨0, hω⟩
  have hforward : θ ⁻¹' H ⊆ H := by
    intro ω hω
    obtain ⟨j, hj⟩ := mem_iUnion.1 hω
    exact mem_iUnion.2 ⟨j + 1, by simpa only [mem_preimage, Function.iterate_succ_apply] using hj⟩
  have hfull : ∀ᵐ ω ∂μ, ω ∈ H := by
    rcases hθ.ae_empty_or_univ_of_preimage_ae_le hH.nullMeasurableSet
      hforward.eventuallySubset with hz | hu
    · have hzero : μ H = 0 := (measure_congr hz).trans measure_empty
      exact (hpos (nonpos_iff_eq_zero.mp (hzero ▸ measure_mono hGH))).elim
    · exact hu.mono fun ω h ↦ h.mpr (mem_univ ω)
  rw [ae_all_iff]
  intro N
  have h := (hθ.toMeasurePreserving.iterate N).quasiMeasurePreserving.ae hfull
  filter_upwards [h] with ω hω
  obtain ⟨j, hj⟩ := mem_iUnion.1 hω
  exact ⟨j + N, by omega, by simpa only [mem_preimage, Function.iterate_add_apply] using hj⟩

end Ergodic

namespace Matrix

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "End" => Module.End ℂ Mat

private theorem tendsto_zero_of_eventually_le_powers {u : ℕ → ℝ} {q : ℝ} (hq : q < 1)
    (hu : ∀ n, 0 ≤ u n) (hpow : ∀ k : ℕ, ∃ N, ∀ n ≥ N, u n ≤ q ^ k) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hq
  obtain ⟨N, hN⟩ := hpow k
  refine ⟨N, fun n hn ↦ ?_⟩
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hu n)] using (hN n hn).trans_lt hk

/-- Each new good block beyond an earlier prefix yields another factor of
the good-block bound. The estimate holds for every extension of that prefix. -/
theorem eventually_channelTimeWindow_le_pow_of_recurrent_good_blocks
    (T : ℤ → End) (hT : ∀ t, MapsTo (T t) (densityMatrices d) (densityMatrices d))
    (s : ℤ) {L : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hgood : ∀ N : ℕ, ∃ j ≥ N,
      traceMemoryCoefficient (channelTimeWindow T (s + (j : ℤ)) L) ≤ q)
    (k : ℕ) :
    ∃ N, ∀ n ≥ N, traceMemoryCoefficient (channelTimeWindow T s n) ≤ q ^ k := by
  induction k with
  | zero =>
    exact ⟨0, fun n _ ↦ by
      simpa only [pow_zero] using traceMemoryCoefficient_channelTimeWindow_le_one T hT s n⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨j, hj, hjgood⟩ := hgood N
    have hsplit := traceMemoryCoefficient_channelTimeWindow_add_le T hT s j L
    have hk : traceMemoryCoefficient (channelTimeWindow T s (j + L)) ≤ q ^ (k + 1) := by
      rw [pow_succ, mul_comm]
      exact hsplit.trans (mul_le_mul hjgood (hN j hj) (traceMemoryCoefficient_nonneg _) hq)
    refine ⟨j + L, fun n hn ↦ ?_⟩
    have hsub := traceMemoryCoefficient_channelTimeWindow_le_subwindow T hT s
      (n := n) (offset := 0) (len := j + L) (by omega)
    rw [Nat.cast_zero, add_zero] at hsub
    exact hsub.trans hk

/-- Recurrent future good blocks with a common bound below one erase
forward trace memory, without a uniform bound on the waiting times. -/
theorem tendsto_traceMemoryCoefficient_channelTimeWindow_of_recurrent_good_blocks
    (T : ℤ → End) (hT : ∀ t, MapsTo (T t) (densityMatrices d) (densityMatrices d))
    (s : ℤ) {L : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hgood : ∀ N : ℕ, ∃ j ≥ N,
      traceMemoryCoefficient (channelTimeWindow T (s + (j : ℤ)) L) ≤ q) :
    Tendsto (fun n ↦ traceMemoryCoefficient (channelTimeWindow T s n)) atTop (𝓝 0) :=
  tendsto_zero_of_eventually_le_powers hq₁
    (fun _ ↦ traceMemoryCoefficient_nonneg _)
    (eventually_channelTimeWindow_le_pow_of_recurrent_good_blocks T hT s hq hgood)

private theorem traceMemoryCoefficient_channelPullbackWindow_add_le
    (T : ℤ → End) (hT : ∀ t, MapsTo (T t) (densityMatrices d) (densityMatrices d))
    (t : ℤ) (m n : ℕ) :
    traceMemoryCoefficient (channelPullbackWindow T t (m + n)) ≤
      traceMemoryCoefficient (channelPullbackWindow T t n) *
        traceMemoryCoefficient (channelTimeWindow T (t - ((m + n : ℕ) : ℤ)) m) := by
  rw [channelPullbackWindow_add]
  exact traceMemoryCoefficient_comp_le _ _ (channelTimeWindow_mapsTo T hT _ m)

/-- Adding disjoint good blocks farther into the past gives one more power
of the good-block coefficient without changing the terminal time. -/
theorem eventually_channelPullbackWindow_le_pow_of_recurrent_good_blocks
    (T : ℤ → End) (hT : ∀ t, MapsTo (T t) (densityMatrices d) (densityMatrices d))
    (t : ℤ) {L : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hgood : ∀ N : ℕ, ∃ j ≥ N,
      traceMemoryCoefficient (channelTimeWindow T (t - (j : ℤ)) L) ≤ q)
    (k : ℕ) :
    ∃ N, ∀ n ≥ N, traceMemoryCoefficient (channelPullbackWindow T t n) ≤ q ^ k := by
  induction k with
  | zero =>
    exact ⟨0, fun n _ ↦ by simpa only [pow_zero, channelPullbackWindow] using
      traceMemoryCoefficient_channelTimeWindow_le_one T hT (t - (n : ℤ)) n⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨j, hj, hjgood⟩ := hgood (N + L)
    let m := j - N
    have hm : m + N = j := by dsimp [m]; omega
    have hsub := traceMemoryCoefficient_channelTimeWindow_le_subwindow T hT (t - (j : ℤ))
      (n := m) (offset := 0) (len := L) (by dsimp [m]; omega)
    rw [Nat.cast_zero, add_zero] at hsub
    have hnew := hsub.trans hjgood
    have hsplit := traceMemoryCoefficient_channelPullbackWindow_add_le T hT t m N
    rw [hm] at hsplit
    have hk := hsplit.trans
      (mul_le_mul (hN N le_rfl) hnew (traceMemoryCoefficient_nonneg _) (pow_nonneg hq k))
    refine ⟨j, fun n hn ↦ ?_⟩
    have hsplit' := traceMemoryCoefficient_channelPullbackWindow_add_le T hT t (n - j) j
    rw [Nat.sub_add_cancel hn] at hsplit'
    exact hsplit'.trans ((mul_le_of_le_one_right (traceMemoryCoefficient_nonneg _)
      (traceMemoryCoefficient_channelTimeWindow_le_one T hT _ _)).trans (by
        simpa only [pow_succ] using hk))

/-- Recurrent past good blocks with a common strictly contracting bound
erase memory at a fixed terminal time. -/
theorem tendsto_traceMemoryCoefficient_channelPullbackWindow_of_recurrent_good_blocks
    (T : ℤ → End) (hT : ∀ t, MapsTo (T t) (densityMatrices d) (densityMatrices d))
    (t : ℤ) {L : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hgood : ∀ N : ℕ, ∃ j ≥ N,
      traceMemoryCoefficient (channelTimeWindow T (t - (j : ℤ)) L) ≤ q) :
    Tendsto (fun n ↦ traceMemoryCoefficient (channelPullbackWindow T t n)) atTop (𝓝 0) :=
  tendsto_zero_of_eventually_le_powers hq₁
    (fun _ ↦ traceMemoryCoefficient_nonneg _)
    (eventually_channelPullbackWindow_le_pow_of_recurrent_good_blocks T hT t hq hgood)

/-- Translating all step maps by an integer translates the start of
every chronological window by the same amount. -/
theorem channelTimeWindow_eq_of_shift {T U : ℤ → End} {a : ℤ}
    (h : ∀ t, U t = T (t + a)) (s : ℤ) (n : ℕ) :
    channelTimeWindow U s n = channelTimeWindow T (s + a) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [channelTimeWindow, channelTimeWindow, ih, h]
    rw [show s + (n : ℤ) + a = s + a + (n : ℤ) by omega]

/-- If one shift of the environment moves the schedule by an integer
time step, its natural iterates move it by the corresponding multiples. -/
theorem channelTimeIndex_iterate_covariant {Ω α : Type*} {θ : Ω → Ω}
    {T : ℤ → Ω → α} {a : ℤ} (hshift : ∀ ω t, T t (θ ω) = T (t + a) ω)
    (ω : Ω) (n : ℕ) (t : ℤ) :
    T t ((θ^[n]) ω) = T (t + (n : ℤ) * a) ω := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hshift, ih]
    congr 1
    push_cast
    ring

/-- On an invertible base with unit forward covariance, each inverse
iterate moves the time index back by one. -/
theorem channelTimeIndex_symm_iterate_covariant {Ω α : Type*} {θ : Ω ≃ Ω}
    {T : ℤ → Ω → α} (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω)
    (ω : Ω) (n : ℕ) (t : ℤ) :
    T t (((θ.symm : Ω → Ω)^[n]) ω) = T (t - (n : ℤ)) ω := by
  have hback (x : Ω) (s : ℤ) : T s (θ.symm x) = T (s + (-1)) x := by
    have h := hshift (θ.symm x) (s + (-1))
    rw [θ.apply_symm_apply, show s + (-1) + 1 = s by omega] at h
    exact h.symm
  simpa only [mul_neg, mul_one, sub_eq_add_neg] using
    channelTimeIndex_iterate_covariant hback ω n t

/-- The window ending at zero after shifting the environment forward
by its length is the original window starting at zero. -/
theorem channelPullbackWindow_iterate_eq_channelTimeWindow {Ω : Type*}
    {θ : Ω → Ω} {T : Ω → ℤ → End}
    (hshift : ∀ ω t, T (θ ω) t = T ω (t + 1)) (ω : Ω) (n : ℕ) :
    channelPullbackWindow (T ((θ^[n]) ω)) 0 n = channelTimeWindow (T ω) 0 n := by
  have hiter (s : ℤ) : T ((θ^[n]) ω) s = T ω (s + (n : ℤ)) := by
    simpa only [mul_one] using
      channelTimeIndex_iterate_covariant (T := fun t x => T x t) hshift ω n s
  rw [channelPullbackWindow, channelTimeWindow_eq_of_shift hiter, sub_add_cancel]

section ErgodicEnvironment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {G : Set Ω} {T : Ω → ℤ → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)}
  (hT : ∀ ω t, MapsTo (T ω t) (densityMatrices d) (densityMatrices d))
include hT

/-- A measurable positive-measure good-block event for an ergodic
shift yields almost-sure memory loss at every fixed start time. -/
theorem ae_tendsto_traceMemoryCoefficient_channelTimeWindow_of_ergodic_good_block
    {θ : Ω → Ω} (hθ : Ergodic θ μ)
    (hshift : ∀ ω t, T (θ ω) t = T ω (t + 1))
    (hG : MeasurableSet G) (hpos : μ G ≠ 0)
    {L : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hgood : ∀ ω ∈ G, traceMemoryCoefficient (channelTimeWindow (T ω) 0 L) ≤ q) :
    ∀ᵐ ω ∂μ, ∀ s : ℤ,
      Tendsto (fun n ↦ traceMemoryCoefficient (channelTimeWindow (T ω) s n)) atTop (𝓝 0) := by
  have hiter (ω : Ω) (j : ℕ) (t : ℤ) : T ((θ^[j]) ω) t = T ω (t + (j : ℤ)) := by
    simpa only [mul_one] using
      channelTimeIndex_iterate_covariant (T := fun t ω => T ω t) hshift ω j t
  filter_upwards [hθ.ae_arbitrarily_late_visits hG hpos] with ω hω
  intro s
  apply tendsto_traceMemoryCoefficient_channelTimeWindow_of_recurrent_good_blocks
    (T ω) (hT ω) s hq hq₁ (L := L)
  intro N
  obtain ⟨j, hj, hjG⟩ := hω (s + (N : ℤ)).toNat
  have hg := hgood _ hjG
  rw [channelTimeWindow_eq_of_shift (hiter ω j) 0 L, zero_add] at hg
  refine ⟨((j : ℤ) - s).toNat, by omega, ?_⟩
  have he : s + ((((j : ℤ) - s).toNat : ℕ) : ℤ) = (j : ℤ) := by omega
  rw [he]
  exact hg

/-- For an invertible ergodic shift, the same measurable good-block event
gives pullback memory loss at every fixed terminal time, almost surely. -/
theorem ae_tendsto_traceMemoryCoefficient_channelPullbackWindow_of_ergodic_good_block
    {θ : Ω ≃ᵐ Ω} (hθ : Ergodic θ μ)
    (hshift : ∀ ω t, T (θ ω) t = T ω (t + 1))
    (hG : MeasurableSet G) (hpos : μ G ≠ 0)
    {L : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hgood : ∀ ω ∈ G, traceMemoryCoefficient (channelTimeWindow (T ω) 0 L) ≤ q) :
    ∀ᵐ ω ∂μ, ∀ t : ℤ,
      Tendsto (fun n ↦ traceMemoryCoefficient (channelPullbackWindow (T ω) t n)) atTop (𝓝 0) := by
  have hiter (ω : Ω) (j : ℕ) (t : ℤ) :
      T (((θ.symm : Ω → Ω)^[j]) ω) t = T ω (t - (j : ℤ)) :=
    channelTimeIndex_symm_iterate_covariant
      (θ := θ.toEquiv) (T := fun t ω => T ω t) hshift ω j t
  filter_upwards [hθ.symm.ae_arbitrarily_late_visits hG hpos] with ω hω
  intro t
  apply tendsto_traceMemoryCoefficient_channelPullbackWindow_of_recurrent_good_blocks
    (T ω) (hT ω) t hq hq₁ (L := L)
  intro N
  obtain ⟨j, hj, hjG⟩ := hω ((N : ℤ) - t).toNat
  have hg := hgood _ hjG
  have hwin := channelTimeWindow_eq_of_shift
    (fun s ↦ (hiter ω j s).trans (by rw [sub_eq_add_neg])) 0 L
  rw [hwin, zero_add] at hg
  refine ⟨(t + (j : ℤ)).toNat, by omega, ?_⟩
  have he : t - (((t + (j : ℤ)).toNat : ℕ) : ℤ) = -(j : ℤ) := by omega
  rw [he]
  exact hg

/-- The good-block criterion produces a unique pathwise family of pullback
replacement channels almost surely. -/
theorem ae_existsUnique_channelPullbackReplacement_of_ergodic_good_block
    {θ : Ω ≃ᵐ Ω} (hθ : Ergodic θ μ)
    (hshift : ∀ ω t, T (θ ω) t = T ω (t + 1))
    (hG : MeasurableSet G) (hpos : μ G ≠ 0)
    {L : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hgood : ∀ ω ∈ G, traceMemoryCoefficient (channelTimeWindow (T ω) 0 L) ≤ q)
    {τ : Mat} (hτ : τ ∈ densityMatrices d) :
    ∀ᵐ ω ∂μ, ∃! η, IsChannelPullbackReplacement (T ω) η := by
  filter_upwards [ae_tendsto_traceMemoryCoefficient_channelPullbackWindow_of_ergodic_good_block
    hT hθ hshift hG hpos hq hq₁ hgood] with ω hω
  exact (channelPullback_decay_iff_existsUnique_replacement (T ω) (hT ω) hτ).1 hω

end ErgodicEnvironment

end Matrix
