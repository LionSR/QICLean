/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.POVM.ProjectiveDiameter
public import QICLean.Channel.Positive.TraceMemoryCoefficient
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import QICLean.Channel.Positive.MeasurePrepareBinary
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Trace memory of finite measurement readout

The trace-memory coefficient of a finite POVM readout is the largest
spectral width of an event effect, the sum of the effects in a subset of
outcomes. The finite event maximum and the output diameter are attained.
-/

@[expose] public section

open Matrix
open scoped BigOperators ComplexOrder Matrix MatrixOrder

noncomputable section

namespace Finset

/-- For a signed vector of total mass zero, half its absolute sum is the
greatest sum over a subset. Nonnegative coordinates form a maximizing set. -/
theorem isGreatest_sum_subset_of_sum_eq_zero {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (hx : ∑ i, x i = 0) :
    IsGreatest (Set.range fun s : Finset ι ↦ ∑ i ∈ s, x i) ((∑ i, |x i|) / 2) := by
  classical
  let s := univ.filter fun i ↦ 0 ≤ x i
  have ha (i : ι) : |x i| = 2 * max (x i) 0 - x i := by
    rcases le_total 0 (x i) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  have hsum : (∑ i, |x i|) / 2 = ∑ i, max (x i) 0 := by
    simp only [ha, sum_sub_distrib, ← mul_sum, hx, sub_zero]
    ring
  have hs : (∑ i ∈ s, x i) = ∑ i, max (x i) 0 := by
    rw [show s = univ.filter (fun i ↦ 0 ≤ x i) by rfl, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : 0 ≤ x i
    · simp [h]
    · simp [h, max_eq_right (le_of_not_ge h)]
  refine ⟨⟨s, hs.trans hsum.symm⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [hsum]
  exact (sum_le_sum fun i _ ↦ le_max_left (x i) 0).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ t) fun i _ _ ↦ le_max_right (x i) 0)

end Finset

variable {d n : ℕ}

local notation "Mat " m:max => Matrix (Fin m) (Fin m) ℂ

namespace Matrix

/-- The trace norm of a diagonal matrix with real coordinates is their absolute sum. -/
theorem traceNorm_diagonal_ofReal (x : Fin n → ℝ) :
    traceNorm (diagonal (fun i ↦ (x i : ℂ))) = ∑ i, |x i| := by
  let A : Mat n := diagonal (fun i ↦ (x i : ℂ))
  let B : Mat n := diagonal (fun i ↦ ((|x i| : ℝ) : ℂ))
  have hA : star A = A := by
    simp [A, Matrix.star_eq_conjTranspose, diagonal_conjTranspose]
  have hBp : B.PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    exact Complex.nonneg_iff.mpr ⟨abs_nonneg (x i), Complex.ofReal_im (|x i|)⟩
  have hB : 0 ≤ B := hBp.nonneg
  have hsq : B * B = star A * A := by
    rw [hA]
    simp only [A, B, diagonal_mul_diagonal, ← Complex.ofReal_mul]
    congr 1
    funext i
    rw [← sq, sq_abs, sq]
  have habs : CFC.abs A = B := CFC.sqrt_unique hsq hB
  change traceNorm A = _
  rw [traceNorm_eq_re_trace_abs, habs]
  simp [B, trace_diagonal, Complex.re_sum]

/-- Embedding nonnegative real coordinates of unit sum gives a diagonal density matrix. -/
theorem diagonal_ofReal_mem_densityMatrices {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) : diagonal (fun i ↦ (p i : ℂ)) ∈ densityMatrices n := by
  constructor
  · exact posSemidef_diagonal_iff.mpr fun i ↦ Complex.nonneg_iff.mpr ⟨hp i, rfl⟩
  · rw [trace_diagonal, ← Complex.ofReal_sum, hs, Complex.ofReal_one]

end Matrix

namespace POVM

variable (E : POVM d n)

/-- An event combines the effects of its outcomes. -/
def eventEffect (s : Finset (Fin n)) : Mat d := ∑ i ∈ s, E.ops i

/-- Every event has a positive semidefinite effect. -/
theorem eventEffect_posSemidef (s : Finset (Fin n)) : (E.eventEffect s).PosSemidef :=
  posSemidef_sum s fun i _ ↦ E.posSemidef i

/-- The real probability of an event is the sum of the probabilities of its outcomes. -/
theorem re_trace_eventEffect_mul (s : Finset (Fin n)) (X : Mat d) :
    (E.eventEffect s * X).trace.re = ∑ i ∈ s, (E.ops i * X).trace.re := by
  simp [eventEffect, Finset.sum_mul, trace_sum, Complex.re_sum]

/-- The diagonal readout of a density matrix has real coordinates. -/
theorem effectReadoutMap_apply_density {P : Mat d} (hP : P ∈ densityMatrices d) :
    effectReadoutMap E.ops P = diagonal (fun i ↦ (((E.ops i * P).trace.re : ℝ) : ℂ)) := by
  rw [effectReadoutMap_apply]
  congr 1
  funext i
  have hi : (((E.ops i * P).trace.re : ℝ) : ℂ) = (E.ops i * P).trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp ((E.posSemidef i).trace_mul_nonneg hP.1)).2
  exact hi.symm

/-- The readout probabilities of a density matrix sum to one. -/
theorem sum_effectReadout_probabilities {P : Mat d} (hP : P ∈ densityMatrices d) :
    ∑ i, (E.ops i * P).trace.re = 1 := by
  rw [← E.re_trace_eventEffect_mul Finset.univ, eventEffect, E.sum_eq_one, one_mul, hP.2]
  exact Complex.one_re

/-- Relative to real diagonal coordinates summing to one, half the trace-norm
error is the greatest difference of event masses. The center can be signed. -/
theorem isGreatest_eventDifference_eq_half_traceNorm_readout_sub_diagonal {P : Mat d}
    (hP : P ∈ densityMatrices d) (p : Fin n → ℝ) (hp : ∑ i, p i = 1) :
    IsGreatest (Set.range fun s : Finset (Fin n) ↦
      (E.eventEffect s * P).trace.re - ∑ i ∈ s, p i)
      (traceNorm (effectReadoutMap E.ops P - diagonal (fun i ↦ (p i : ℂ))) / 2) := by
  let x : Fin n → ℝ := fun i ↦ (E.ops i * P).trace.re - p i
  have hx : ∑ i, x i = 0 := by
    simp [x, Finset.sum_sub_distrib, E.sum_effectReadout_probabilities hP, hp]
  have hdiag : effectReadoutMap E.ops P - diagonal (fun i ↦ (p i : ℂ)) =
      diagonal (fun i ↦ (x i : ℂ)) := by
    rw [E.effectReadoutMap_apply_density hP, diagonal_sub]
    congr 1
    funext i
    exact (Complex.ofReal_sub _ _).symm
  simpa only [hdiag, traceNorm_diagonal_ofReal, E.re_trace_eventEffect_mul,
    ← Finset.sum_sub_distrib, x] using Finset.isGreatest_sum_subset_of_sum_eq_zero x hx

/-- On density inputs, the trace-norm readout difference is twice the greatest
probability difference of an event (finite total variation). -/
theorem isGreatest_eventDifference_eq_half_traceNorm_readout {P Q : Mat d}
    (hP : P ∈ densityMatrices d) (hQ : Q ∈ densityMatrices d) :
    IsGreatest (Set.range fun s : Finset (Fin n) ↦
      (E.eventEffect s * P).trace.re - (E.eventEffect s * Q).trace.re)
      (traceNorm (effectReadoutMap E.ops P - effectReadoutMap E.ops Q) / 2) := by
  rw [E.effectReadoutMap_apply_density hQ]
  simpa only [← E.re_trace_eventEffect_mul] using
    E.isGreatest_eventDifference_eq_half_traceNorm_readout_sub_diagonal hP
      (fun i ↦ (E.ops i * Q).trace.re) (E.sum_effectReadout_probabilities hQ)

variable [Nonempty (Fin d)]

/-- The spectral width of an event effect. -/
def eventSpectralWidth (s : Finset (Fin n)) : ℝ :=
  maxEigenvalue (E.eventEffect_posSemidef s).isHermitian -
    minEigenvalue (E.eventEffect_posSemidef s).isHermitian

/-- Largest event spectral width, including the empty event. -/
def maxEventSpectralWidth : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty E.eventSpectralWidth

theorem eventSpectralWidth_le_maxEventSpectralWidth (s : Finset (Fin n)) :
    E.eventSpectralWidth s ≤ E.maxEventSpectralWidth :=
  Finset.le_sup' E.eventSpectralWidth (Finset.mem_univ s)

private theorem eventDifference_le_eventSpectralWidth (s : Finset (Fin n))
    {P Q : Mat d} (hP : P ∈ densityMatrices d) (hQ : Q ∈ densityMatrices d) :
    (E.eventEffect s * P).trace.re - (E.eventEffect s * Q).trace.re ≤
      E.eventSpectralWidth s := by
  have hH := (E.eventEffect_posSemidef s).isHermitian
  have hr := hH.image_re_trace_mul_densityMatrices
  have hp := hr ▸ Set.mem_image_of_mem (fun ρ : Mat d ↦ (E.eventEffect s * ρ).trace.re) hP
  have hq := hr ▸ Set.mem_image_of_mem (fun ρ : Mat d ↦ (E.eventEffect s * ρ).trace.re) hQ
  exact sub_le_sub hp.2 hq.1

private theorem exists_eventDifference_eq_width (s : Finset (Fin n)) :
    ∃ P ∈ densityMatrices d, ∃ Q ∈ densityMatrices d,
      (E.eventEffect s * P).trace.re - (E.eventEffect s * Q).trace.re =
        E.eventSpectralWidth s := by
  let hH := (E.eventEffect_posSemidef s).isHermitian
  have horder := (minEigenvalue_le hH (Classical.choice inferInstance)).trans
    (le_maxEigenvalue hH _)
  have hr := hH.image_re_trace_mul_densityMatrices
  obtain ⟨P, hP, hp⟩ := hr.symm ▸ (show maxEigenvalue hH ∈ Set.Icc _ _ from ⟨horder, le_rfl⟩)
  obtain ⟨Q, hQ, hq⟩ := hr.symm ▸ (show minEigenvalue hH ∈ Set.Icc _ _ from ⟨le_rfl, horder⟩)
  exact ⟨P, hP, Q, hQ, congrArg₂ (· - ·) hp hq⟩

private theorem traceNorm_readout_sub_le {P Q : Mat d}
    (hP : P ∈ densityMatrices d) (hQ : Q ∈ densityMatrices d) :
    traceNorm (effectReadoutMap E.ops P - effectReadoutMap E.ops Q) ≤
      2 * E.maxEventSpectralWidth := by
  obtain ⟨s, hs⟩ := (E.isGreatest_eventDifference_eq_half_traceNorm_readout hP hQ).1
  have h := (E.eventDifference_le_eventSpectralWidth s hP hQ).trans
    (E.eventSpectralWidth_le_maxEventSpectralWidth s)
  dsimp only at hs
  rw [hs] at h
  linarith

/-- Two density inputs attain the output trace diameter, twice the largest
event-effect width. They can be taken from the extreme eigenspaces of a
maximizing event effect. -/
theorem isGreatest_outputStateTraceNorms_effectReadout :
    IsGreatest (outputStateTraceNorms (effectReadoutMap E.ops))
      (2 * E.maxEventSpectralWidth) := by
  constructor
  · obtain ⟨s, _, hs⟩ :=
      Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty E.eventSpectralWidth
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := E.exists_eventDifference_eq_width s
    refine ⟨P, hP, Q, hQ, le_antisymm ?_ (E.traceNorm_readout_sub_le hP hQ)⟩
    have h := (E.isGreatest_eventDifference_eq_half_traceNorm_readout hP hQ).2 ⟨s, rfl⟩
    dsimp only at h
    rw [hPQ, ← hs] at h
    change E.maxEventSpectralWidth ≤ _ at h
    linarith
  · rintro t ⟨P, hP, Q, hQ, rfl⟩
    exact E.traceNorm_readout_sub_le hP hQ

/-- The readout trace-memory coefficient is the maximum spectral width
over all events, not in general just over single outcomes. -/
theorem traceMemoryCoefficient_effectReadout :
    traceMemoryCoefficient (effectReadoutMap E.ops) = E.maxEventSpectralWidth := by
  have h := E.isGreatest_outputStateTraceNorms_effectReadout.csSup_eq
  rw [sSup_outputStateTraceNorms] at h
  linarith

/-- Worst event excess over fixed real diagonal coordinates. -/
def maxEventExcess (p : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun s : Finset (Fin n) ↦
    maxEigenvalue (E.eventEffect_posSemidef s).isHermitian - ∑ i ∈ s, p i

private theorem eventExcess_le_maxEventExcess (p : Fin n → ℝ) (s : Finset (Fin n))
    {P : Mat d} (hP : P ∈ densityMatrices d) :
    (E.eventEffect s * P).trace.re - ∑ i ∈ s, p i ≤ E.maxEventExcess p := by
  have hH := (E.eventEffect_posSemidef s).isHermitian
  have hr := hH.image_re_trace_mul_densityMatrices
  have hp := hr ▸ Set.mem_image_of_mem (fun ρ : Mat d ↦ (E.eventEffect s * ρ).trace.re) hP
  exact (sub_le_sub_right hp.2 _).trans (Finset.le_sup'
    (fun s : Finset (Fin n) ↦
      maxEigenvalue (E.eventEffect_posSemidef s).isHermitian - ∑ i ∈ s, p i)
    (Finset.mem_univ s))

private theorem traceNorm_readout_sub_diagonal_le_maxEventExcess (p : Fin n → ℝ)
    (hp : ∑ i, p i = 1) {P : Mat d} (hP : P ∈ densityMatrices d) :
    traceNorm (effectReadoutMap E.ops P - diagonal (fun i ↦ (p i : ℂ))) ≤
      2 * E.maxEventExcess p := by
  obtain ⟨s, hs⟩ := (E.isGreatest_eventDifference_eq_half_traceNorm_readout_sub_diagonal
    hP p hp).1
  dsimp only at hs
  have h := E.eventExcess_le_maxEventExcess p s hP
  rw [hs] at h
  linarith

/-- For a fixed unit-trace diagonal center, the greatest ordinary error is
twice the largest event excess. For a probability center this directly
gives a finite set of linear inequalities for any target error. -/
theorem isGreatest_traceNorm_effectReadout_sub_diagonal (p : Fin n → ℝ)
    (hp : ∑ i, p i = 1) :
    IsGreatest ((fun P ↦ traceNorm (effectReadoutMap E.ops P -
      diagonal (fun i ↦ (p i : ℂ)))) '' densityMatrices d) (2 * E.maxEventExcess p) := by
  constructor
  · obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
        (fun s : Finset (Fin n) ↦
          maxEigenvalue (E.eventEffect_posSemidef s).isHermitian - ∑ i ∈ s, p i)
    let hH := (E.eventEffect_posSemidef s).isHermitian
    have horder := (minEigenvalue_le hH (Classical.choice inferInstance)).trans
      (le_maxEigenvalue hH _)
    obtain ⟨P, hP, hmax⟩ := hH.image_re_trace_mul_densityMatrices.symm ▸
      (show maxEigenvalue hH ∈ Set.Icc _ _ from ⟨horder, le_rfl⟩)
    refine ⟨P, hP, le_antisymm (E.traceNorm_readout_sub_diagonal_le_maxEventExcess p hp hP) ?_⟩
    have h := (E.isGreatest_eventDifference_eq_half_traceNorm_readout_sub_diagonal
      hP p hp).2 ⟨s, rfl⟩
    dsimp only at h hs hmax
    rw [hmax, ← hs] at h
    change E.maxEventExcess p ≤ _ at h
    linarith
  · rintro _ ⟨P, hP, rfl⟩
    exact E.traceNorm_readout_sub_diagonal_le_maxEventExcess p hp hP

/-- A trace-norm error target for every input is equivalent to one affine
inequality per measurement event. -/
theorem forall_traceNorm_effectReadout_sub_diagonal_le_iff (p : Fin n → ℝ)
    (hp : ∑ i, p i = 1) (r : ℝ) :
    (∀ P ∈ densityMatrices d,
      traceNorm (effectReadoutMap E.ops P - diagonal (fun i ↦ (p i : ℂ))) ≤ 2 * r) ↔
    ∀ s : Finset (Fin n),
      maxEigenvalue (E.eventEffect_posSemidef s).isHermitian - ∑ i ∈ s, p i ≤ r := by
  have hg := E.isGreatest_traceNorm_effectReadout_sub_diagonal p hp
  have hb : (∀ P ∈ densityMatrices d,
      traceNorm (effectReadoutMap E.ops P - diagonal (fun i ↦ (p i : ℂ))) ≤ 2 * r) ↔
      E.maxEventExcess p ≤ r := by
    constructor
    · intro h
      obtain ⟨P, hP, hEq⟩ := hg.1
      have hh := h P hP
      dsimp only at hEq
      rw [hEq] at hh
      linarith
    · intro h P hP
      have hh := E.traceNorm_readout_sub_diagonal_le_maxEventExcess p hp hP
      linarith
  rw [hb]
  simp [maxEventExcess, Finset.sup'_le_iff]

end POVM
