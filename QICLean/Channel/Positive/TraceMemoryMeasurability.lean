/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.Dynamics.Ergodic.Ergodic
public import QICLean.Channel.Positive.TraceMemoryPullback
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import QICLean.Channel.Positive.TraceMemoryErgodicBlocks
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.Variational
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurable trace-memory coefficients and intrinsic ergodic block criterion

The trace-memory coefficient is Lipschitz in the Frobenius operator norm,
even for maps that do not preserve states. In particular, forward and
pullback coefficients of measurable finite products are measurable, and
time-zero forward and pullback coefficients share the same distribution
under a measure-preserving shift. Combining measurability with the ergodic
good-block theorem yields an intrinsic positive-measure block criterion
characterizing almost-sure forward and pullback trace-memory loss.

See Pathirana, *Asymptotic Replacement for Quantum Channel Products*,
Sections 4.1--4.2 (arXiv:2605.00157).
-/

@[expose] public section

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace Matrix

variable {a b d : ℕ}

local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ

noncomputable local instance (n : ℕ) : NormedAddCommGroup (Mat n) :=
  Matrix.frobeniusNormedAddCommGroup

-- Override `Matrix`'s default entrywise `TopologicalSpace` so `BorelSpace` and `Measurable`
-- resolution stay diamond-consistent with `frobeniusNormedAddCommGroup`.
noncomputable local instance (priority := high) (n : ℕ) : TopologicalSpace (Mat n) :=
  (Matrix.frobeniusNormedAddCommGroup : NormedAddCommGroup (Mat n)).toMetricSpace
    |>.toUniformSpace.toTopologicalSpace

noncomputable local instance (n : ℕ) : NormedSpace ℂ (Mat n) :=
  Matrix.frobeniusNormedSpace

/-- Complex matrix maps with the topology and operator norm induced by
the Frobenius norms on the input and output spaces. -/
abbrev FrobeniusCLM (a b : ℕ) := Mat a →L[ℂ] Mat b

local notation "End " n:max => FrobeniusCLM n n

/-- An operator norm formed with Frobenius norms bounds trace-norm
amplification, with only the output dimension contributing a factor. -/
theorem traceNorm_apply_le_frobenius_opNorm (T : FrobeniusCLM a b) (A : Mat a) :
    traceNorm (T A) ≤ Real.sqrt b * ‖T‖ * traceNorm A := calc
  _ ≤ Real.sqrt b * ‖T A‖ := by
    simpa only [Fintype.card_fin] using traceNorm_le_sqrt_dim_mul_frobenius_norm (T A)
  _ ≤ Real.sqrt b * (‖T‖ * ‖A‖) :=
    mul_le_mul_of_nonneg_left (T.le_opNorm A) (Real.sqrt_nonneg _)
  _ = (Real.sqrt b * ‖T‖) * ‖A‖ := (mul_assoc _ _ _).symm
  _ ≤ _ := mul_le_mul_of_nonneg_left (frobenius_norm_le_traceNorm _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

private theorem traceMemoryCoefficient_le_add_norm_sub (S T : FrobeniusCLM a b) :
    traceMemoryCoefficient S.toLinearMap ≤
      traceMemoryCoefficient T.toLinearMap + Real.sqrt b * ‖S - T‖ := by
  apply traceMemoryCoefficient_le_of_density S.toLinearMap
    (add_nonneg (traceMemoryCoefficient_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  intro P hP Q hQ
  rw [← map_sub]
  change traceNorm (S (P - Q)) ≤ _
  calc
    _ = traceNorm (T (P - Q) + (S - T) (P - Q)) := by
      rw [_root_.sub_apply, ← add_sub_assoc, add_comm (T (P - Q)) (S (P - Q)),
        add_sub_cancel_right]
    _ ≤ traceNorm (T (P - Q)) + traceNorm ((S - T) (P - Q)) := traceNorm_add_le _ _
    _ ≤ traceMemoryCoefficient T.toLinearMap * traceNorm (P - Q) +
          Real.sqrt b * ‖S - T‖ * traceNorm (P - Q) := by
      apply add_le_add _ (traceNorm_apply_le_frobenius_opNorm _ _)
      change traceNorm (T.toLinearMap (P - Q)) ≤ _
      rw [map_sub]
      exact traceNorm_map_sub_le_traceMemoryCoefficient _ hP hQ
    _ = _ := (add_mul _ _ _).symm

/-- The trace-memory coefficient is Lipschitz, including in dimensions
where there are no distinct input states. -/
theorem lipschitzWith_traceMemoryCoefficient :
    LipschitzWith ⟨Real.sqrt b, Real.sqrt_nonneg _⟩
      (fun T : FrobeniusCLM a b => traceMemoryCoefficient T.toLinearMap) := by
  apply LipschitzWith.of_dist_le_mul
  intro S T
  rw [Real.dist_eq, dist_eq_norm]
  change |traceMemoryCoefficient S.toLinearMap - traceMemoryCoefficient T.toLinearMap| ≤
    Real.sqrt b * ‖S - T‖
  refine abs_le.2 ⟨?_, ?_⟩
  · have h := traceMemoryCoefficient_le_add_norm_sub T S
    rw [norm_sub_rev] at h
    linarith
  · have h := traceMemoryCoefficient_le_add_norm_sub S T
    linarith

/-- The trace-memory coefficient is continuous in the Frobenius operator norm. -/
theorem continuous_traceMemoryCoefficient :
    Continuous (fun T : FrobeniusCLM a b => traceMemoryCoefficient T.toLinearMap) :=
  lipschitzWith_traceMemoryCoefficient.continuous

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A Borel-measurable random map has a measurable trace-memory coefficient. -/
theorem measurable_traceMemoryCoefficient [MeasurableSpace (FrobeniusCLM a b)]
    [BorelSpace (FrobeniusCLM a b)] {T : Ω → (FrobeniusCLM a b)} (hT : Measurable T) :
    Measurable (fun ω => traceMemoryCoefficient (T ω).toLinearMap) :=
  continuous_traceMemoryCoefficient.measurable.comp hT

section Windows

variable [MeasurableSpace (End d)] [BorelSpace (End d)]

/-- Finite chronological products are measurable in the Frobenius operator
topology provided the map at each time is measurable. -/
theorem measurable_channelTimeWindow {T : ℤ → Ω → End d} (hT : ∀ t, Measurable (T t))
    (s : ℤ) (n : ℕ) :
    Measurable (fun ω =>
      LinearMap.toContinuousLinearMap (channelTimeWindow (fun t => (T t ω).toLinearMap) s n)) := by
  induction n with
  | zero =>
    change Measurable (fun _ : Ω => (1 : End d))
    exact measurable_const
  | succ n ih =>
    change Measurable (fun ω => T (s + (n : ℤ)) ω *
      LinearMap.toContinuousLinearMap (channelTimeWindow (fun t => (T t ω).toLinearMap) s n))
    exact (hT _).mul ih

/-- The trace-memory coefficient of a fixed forward window is measurable. -/
theorem measurable_traceMemoryCoefficient_channelTimeWindow {T : ℤ → Ω → End d}
    (hT : ∀ t, Measurable (T t)) (s : ℤ) (n : ℕ) :
    Measurable (fun ω => traceMemoryCoefficient
      (channelTimeWindow (fun t => (T t ω).toLinearMap) s n)) := by
  have hm := measurable_traceMemoryCoefficient (measurable_channelTimeWindow hT s n)
  simpa only [LinearMap.coe_toContinuousLinearMap] using hm

/-- The trace-memory coefficient of a fixed pullback window is measurable. -/
theorem measurable_traceMemoryCoefficient_channelPullbackWindow {T : ℤ → Ω → End d}
    (hT : ∀ t, Measurable (T t)) (t : ℤ) (n : ℕ) :
    Measurable (fun ω => traceMemoryCoefficient
      (channelPullbackWindow (fun s => (T s ω).toLinearMap) t n)) :=
  measurable_traceMemoryCoefficient_channelTimeWindow hT (t - (n : ℤ)) n

end Windows

section PositiveMeasure

variable {μ : Measure Ω}

/-- A positive-measure strict sublevel contains a positive-measure closed
sublevel at a threshold strictly below the original one. -/
private theorem exists_posMeasure_le_of_lt {f : Ω → ℝ} {r : ℝ}
    (h : 0 < μ {ω | f ω < r}) :
    ∃ q < r, 0 < μ {ω | f ω ≤ q} := by
  let E (q : {q : ℚ // (q : ℝ) < r}) := {ω | f ω ≤ (q.val : ℝ)}
  have hcover : {ω | f ω < r} ⊆ ⋃ q, E q := by
    intro ω hω
    obtain ⟨q, hqω, hqr⟩ := exists_rat_btwn (show f ω < r from hω)
    exact Set.mem_iUnion.2 ⟨⟨q, hqr⟩, hqω.le⟩
  obtain ⟨q, hq⟩ :=
    exists_measure_pos_of_not_measure_iUnion_null (h.trans_le (measure_mono hcover)).ne'
  exact ⟨q.val, q.property, hq⟩

/-- A positive-measure set of strictly contractive maps admits a measurable
positive-measure event on which the contraction is bounded by one constant
strictly below one. -/
theorem exists_measurable_uniform_traceMemoryCoefficient_of_posMeasure_lt
    {T : Ω → (FrobeniusCLM a b)}
    [MeasurableSpace (FrobeniusCLM a b)] [BorelSpace (FrobeniusCLM a b)]
    (hT : Measurable T) (h : 0 < μ {ω | traceMemoryCoefficient (T ω).toLinearMap < 1}) :
    ∃ (q : ℝ) (G : Set Ω), 0 ≤ q ∧ q < 1 ∧ MeasurableSet G ∧ 0 < μ G ∧
      ∀ ω ∈ G, traceMemoryCoefficient (T ω).toLinearMap ≤ q := by
  obtain ⟨q, hq, hG⟩ := exists_posMeasure_le_of_lt h
  have hn : ({ω | traceMemoryCoefficient (T ω).toLinearMap ≤ q} : Set Ω).Nonempty :=
    nonempty_of_measure_ne_zero hG.ne'
  obtain ⟨ω, hω⟩ := hn
  refine ⟨q, _, (traceMemoryCoefficient_nonneg (T ω).toLinearMap).trans hω, hq, ?_, hG, ?_⟩
  · exact measurableSet_le (measurable_traceMemoryCoefficient hT) measurable_const
  · exact fun _ hx => hx

/-- Almost-sure convergence of a real sequence to zero forces a fixed
positive index at which its value is at most any prescribed positive
threshold with positive measure. No independence or invariance is needed. -/
private theorem exists_succ_posMeasure_le_of_ae_tendsto_zero {f : ℕ → Ω → ℝ} (hμ : μ ≠ 0)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < μ {ω | f (n + 1) ω ≤ r} := by
  let E (n : ℕ) := {ω | f (n + 1) ω ≤ r}
  have hae : ∀ᵐ ω ∂μ, ω ∈ ⋃ n, E n := by
    filter_upwards [h] with ω hω
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hω.eventually_lt_const hr)
    exact Set.mem_iUnion.2 ⟨n, (hn (n + 1) (Nat.le_succ n)).le⟩
  have hunion_ne : μ (⋃ n, E n) ≠ 0 := fun h0 =>
    (Measure.measure_univ_pos.2 hμ).ne'
      (by rw [← Set.union_compl_self (⋃ n, E n)]; exact measure_union_null h0 (mem_ae_iff.1 hae))
  exact exists_measure_pos_of_not_measure_iUnion_null hunion_ne

/-- If the forward coefficient tends to zero almost surely at a fixed
start, some fixed nonempty window contracts by at least a factor of two
on an event of positive measure. -/
theorem exists_posMeasure_half_channelTimeWindow_of_ae_tendsto {T : ℤ → Ω → End d}
    {s : ℤ} (hμ : μ ≠ 0)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => traceMemoryCoefficient
      (channelTimeWindow (fun t => (T t ω).toLinearMap) s n)) atTop (𝓝 0)) :
    ∃ L > 0, 0 < μ {ω | traceMemoryCoefficient
      (channelTimeWindow (fun t => (T t ω).toLinearMap) s L) ≤ 1 / 2} := by
  obtain ⟨n, hn⟩ := exists_succ_posMeasure_le_of_ae_tendsto_zero hμ h
    (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨n + 1, Nat.succ_pos _, hn⟩

end PositiveMeasure

section ErgodicCriterion

variable {μ : Measure Ω}
  [MeasurableSpace (End d)] [BorelSpace (End d)]
  {T : ℤ → Ω → End d}

/-- A positive-measure strict contraction event for one fixed forward
window provides a measurable event with a common contraction factor. -/
theorem exists_measurable_uniform_channelTimeWindow_of_posMeasure_lt
    (hT : ∀ t, Measurable (T t)) (s : ℤ) (L : ℕ)
    (h : 0 < μ {ω | traceMemoryCoefficient
      (channelTimeWindow (fun t => (T t ω).toLinearMap) s L) < 1}) :
    ∃ (q : ℝ) (G : Set Ω), 0 ≤ q ∧ q < 1 ∧ MeasurableSet G ∧ 0 < μ G ∧
      ∀ ω ∈ G, traceMemoryCoefficient
        (channelTimeWindow (fun t => (T t ω).toLinearMap) s L) ≤ q := by
  let W : Ω → End d := fun ω =>
    LinearMap.toContinuousLinearMap (channelTimeWindow (fun t => (T t ω).toLinearMap) s L)
  have hW : Measurable W := measurable_channelTimeWindow hT s L
  have hw : 0 < μ {ω | traceMemoryCoefficient (W ω).toLinearMap < 1} := by
    simpa only [W, LinearMap.coe_toContinuousLinearMap] using h
  obtain ⟨q, G, hq, hq₁, hG, hpos, hgood⟩ :=
    exists_measurable_uniform_traceMemoryCoefficient_of_posMeasure_lt hW hw
  exact ⟨q, G, hq, hq₁, hG, hpos, fun ω hω => hgood ω hω⟩

/-- In a nonzero finite ergodic environment, almost-sure memory loss
from every integer start is equivalent to strict contraction of one
fixed positive-length block with positive measure. The converse in fact
needs decay only at time zero. -/
theorem ae_tendsto_traceMemoryCoefficient_channelTimeWindow_iff_posMeasure_lt
    [IsFiniteMeasure μ] {θ : Ω → Ω} (hT : ∀ t, Measurable (T t))
    (hstate : ∀ ω t, Set.MapsTo (T t ω) (densityMatrices d) (densityMatrices d))
    (hθ : Ergodic θ μ) (hμ : μ ≠ 0)
    (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω) :
    (∀ᵐ ω ∂μ, ∀ s : ℤ, Tendsto (fun n => traceMemoryCoefficient
      (channelTimeWindow (fun t => (T t ω).toLinearMap) s n)) atTop (𝓝 0)) ↔
      ∃ L > 0, 0 < μ {ω | traceMemoryCoefficient
        (channelTimeWindow (fun t => (T t ω).toLinearMap) 0 L) < 1} := by
  constructor
  · intro hae
    have hzero : ∀ᵐ ω ∂μ, Tendsto (fun n => traceMemoryCoefficient
        (channelTimeWindow (fun t => (T t ω).toLinearMap) 0 n)) atTop (𝓝 0) :=
      hae.mono fun _ hw => hw 0
    obtain ⟨L, hL, hhalf⟩ := exists_posMeasure_half_channelTimeWindow_of_ae_tendsto hμ hzero
    refine ⟨L, hL, hhalf.trans_le (measure_mono ?_)⟩
    exact fun _ hx => lt_of_le_of_lt hx (by norm_num : (1 : ℝ) / 2 < 1)
  · rintro ⟨L, _, hL⟩
    obtain ⟨q, G, hq, hq₁, hG, hpos, hgood⟩ :=
      exists_measurable_uniform_channelTimeWindow_of_posMeasure_lt hT 0 L hL
    exact ae_tendsto_traceMemoryCoefficient_channelTimeWindow_of_ergodic_good_block
      hstate hθ (fun ω t => congrArg ContinuousLinearMap.toLinearMap (hshift ω t)) hG hpos.ne'
      hq hq₁ hgood

/-- At time zero the length-`L` pullback and forward coefficients have
the same distribution under a measure-preserving shift. In particular
this statement does not require the shift to be invertible. -/
theorem measure_channelPullbackWindow_coefficient_mem_eq_forward
    {θ : Ω → Ω} (hT : ∀ t, Measurable (T t)) (hθ : MeasurePreserving θ μ μ)
    (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω)
    (L : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    μ {ω | traceMemoryCoefficient
      (channelPullbackWindow (fun t => (T t ω).toLinearMap) 0 L) ∈ B} =
    μ {ω | traceMemoryCoefficient
      (channelTimeWindow (fun t => (T t ω).toLinearMap) 0 L) ∈ B} := by
  let G := {ω | traceMemoryCoefficient
    (channelPullbackWindow (fun t => (T t ω).toLinearMap) 0 L) ∈ B}
  have hG : MeasurableSet G :=
    measurable_traceMemoryCoefficient_channelPullbackWindow hT 0 L hB
  have hm : μ ((θ^[L]) ⁻¹' G) = μ G :=
    (hθ.iterate L).measure_preimage hG.nullMeasurableSet
  have heq : (θ^[L]) ⁻¹' G = {ω | traceMemoryCoefficient
      (channelTimeWindow (fun t => (T t ω).toLinearMap) 0 L) ∈ B} := by
    ext ω
    change traceMemoryCoefficient
      (channelPullbackWindow (fun t => (T t ((θ^[L]) ω)).toLinearMap) 0 L) ∈ B ↔
      traceMemoryCoefficient (channelTimeWindow (fun t => (T t ω).toLinearMap) 0 L) ∈ B
    rw [channelPullbackWindow_iterate_eq_channelTimeWindow
      (T := fun x t => (T t x).toLinearMap)
      (fun x t => congrArg ContinuousLinearMap.toLinearMap (hshift x t)) ω L]
  exact hm.symm.trans (congrArg (fun S : Set Ω => μ S) heq)

/-- For an invertible ergodic shift, the same intrinsic block criterion
also gives almost-sure memory loss from the remote past at every terminal.
Kept here as the direct elementary route via `θ⁻¹`-recurrence in
`TraceMemoryErgodicBlocks`; see
`ae_channelPullback_decay_all_terminals_iff_posMeasure_lt_of_ergodic` in
`TraceMemoryStationaryDecay` for the noninvertible generalization. -/
theorem ae_tendsto_traceMemoryCoefficient_channelPullbackWindow_of_posMeasure_lt
    [IsFiniteMeasure μ] {θ : Ω ≃ᵐ Ω} (hT : ∀ t, Measurable (T t))
    (hstate : ∀ ω t, Set.MapsTo (T t ω) (densityMatrices d) (densityMatrices d))
    (hθ : Ergodic θ μ)
    (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω) {L : ℕ}
    (h : 0 < μ {ω | traceMemoryCoefficient
      (channelTimeWindow (fun t => (T t ω).toLinearMap) 0 L) < 1}) :
    ∀ᵐ ω ∂μ, ∀ t : ℤ, Tendsto (fun n => traceMemoryCoefficient
      (channelPullbackWindow (fun s => (T s ω).toLinearMap) t n)) atTop (𝓝 0) := by
  obtain ⟨q, G, hq, hq₁, hG, hpos, hgood⟩ :=
    exists_measurable_uniform_channelTimeWindow_of_posMeasure_lt hT 0 L h
  exact ae_tendsto_traceMemoryCoefficient_channelPullbackWindow_of_ergodic_good_block
    hstate hθ (fun ω t => congrArg ContinuousLinearMap.toLinearMap (hshift ω t)) hG hpos.ne'
    hq hq₁ hgood

/-- For an invertible ergodic shift, the intrinsic criterion is equivalent
also to almost-sure memory loss from the remote past at every terminal.
Kept here as the direct elementary invertible-shift route; see
`ae_channelPullback_decay_all_terminals_iff_posMeasure_lt_of_ergodic` in
`TraceMemoryStationaryDecay` for the strictly more general noninvertible version. -/
theorem ae_tendsto_traceMemoryCoefficient_channelPullbackWindow_iff_posMeasure_lt
    [IsFiniteMeasure μ] {θ : Ω ≃ᵐ Ω} (hT : ∀ t, Measurable (T t))
    (hstate : ∀ ω t, Set.MapsTo (T t ω) (densityMatrices d) (densityMatrices d))
    (hθ : Ergodic θ μ) (hμ : μ ≠ 0)
    (hshift : ∀ ω t, T t (θ ω) = T (t + 1) ω) :
    (∀ᵐ ω ∂μ, ∀ t : ℤ, Tendsto (fun n => traceMemoryCoefficient
      (channelPullbackWindow (fun s => (T s ω).toLinearMap) t n)) atTop (𝓝 0)) ↔
      ∃ L > 0, 0 < μ {ω | traceMemoryCoefficient
        (channelTimeWindow (fun t => (T t ω).toLinearMap) 0 L) < 1} := by
  constructor
  · intro hae
    let f (n : ℕ) (ω : Ω) := traceMemoryCoefficient
      (channelPullbackWindow (fun t => (T t ω).toLinearMap) 0 n)
    have hzero : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0) :=
      hae.mono fun _ hw => hw 0
    obtain ⟨n, hn⟩ := exists_succ_posMeasure_le_of_ae_tendsto_zero hμ hzero
      (by norm_num : (0 : ℝ) < 1 / 2)
    have hpos : 0 < μ {ω | f (n + 1) ω ∈ Set.Iio 1} :=
      hn.trans_le (measure_mono (fun _ hx => lt_of_le_of_lt hx
        (by norm_num : (1 : ℝ) / 2 < 1)))
    refine ⟨n + 1, Nat.succ_pos _, ?_⟩
    rwa [show μ {ω | f (n + 1) ω ∈ Set.Iio 1} = _ from
      measure_channelPullbackWindow_coefficient_mem_eq_forward hT hθ.toMeasurePreserving hshift
        (n + 1) measurableSet_Iio] at hpos
  · rintro ⟨L, _, hL⟩
    exact ae_tendsto_traceMemoryCoefficient_channelPullbackWindow_of_posMeasure_lt
      hT hstate hθ hshift hL

end ErgodicCriterion

end Matrix
