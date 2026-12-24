/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.POVM.TraceMemory
import QICLean.Analysis.Optimization.MixedStrategyMinimax
import QICLean.Channel.Positive.MeasurePrepareBinary

/-!
# Dual certificates for the ordinary POVM trace radius

The best density-matrix replacement of a finite readout has a diagonal optimizer.
Its half-radius equals the maximum, over probability distributions on events, of
the mean largest event eigenvalue minus the greatest outcome inclusion probability.
The proof gives both optimizers and a finite certificate for the exact radius.
-/

@[expose] public section

open Matrix
open scoped BigOperators ComplexOrder Matrix MatrixOrder

noncomputable section

namespace POVM

variable {d n : ℕ} [Nonempty (Fin d)] (E : POVM d n)

local notation "Mat " m:max => Matrix (Fin m) (Fin m) ℂ

/-- The probability that an event drawn from the event weights contains the outcome. -/
def eventCoverage (w : Finset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  ∑ s with i ∈ s, w s

/-- Weighted upper event probability, using the largest eigenvalue of each effect. -/
def weightedEventMax (w : Finset (Fin n) → ℝ) : ℝ :=
  ∑ s, w s * maxEigenvalue (E.eventEffect_posSemidef s).isHermitian

/-- The lower bound on the half-radius certified by the event weights. -/
def eventDualValue [Nonempty (Fin n)] (w : Finset (Fin n) → ℝ) : ℝ :=
  E.weightedEventMax w - Finset.univ.sup' Finset.univ_nonempty (eventCoverage w)

private theorem rowPayoff (w : Finset (Fin n) → ℝ) (i : Fin n) :
    (∑ s, w s * (maxEigenvalue (E.eventEffect_posSemidef s).isHermitian -
      if i ∈ s then 1 else 0)) = E.weightedEventMax w - eventCoverage w i := by
  simp [mul_sub, Finset.sum_sub_distrib, eventCoverage, weightedEventMax, Finset.sum_filter]

private theorem columnPayoff (p : Fin n → ℝ) (hp : ∑ i, p i = 1) (s : Finset (Fin n)) :
    (∑ i, p i * (maxEigenvalue (E.eventEffect_posSemidef s).isHermitian -
      if i ∈ s then 1 else 0)) =
      maxEigenvalue (E.eventEffect_posSemidef s).isHermitian - ∑ i ∈ s, p i := by
  have heq : Finset.univ.filter (fun i ↦ i ∈ s) = s := by ext i; simp
  have hsum : (∑ i ∈ s, p i) = ∑ i, if i ∈ s then p i else 0 := by
    conv_lhs => rw [← heq, Finset.sum_filter]
  rw [hsum]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul, mul_ite, mul_one,
    mul_zero]

private theorem weightedEventMax_sub_le [Nonempty (Fin n)] (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (w : Finset (Fin n) → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hw1 : ∑ s, w s = 1) (r : ℝ)
    (hr : ∀ s : Finset (Fin n),
      maxEigenvalue (E.eventEffect_posSemidef s).isHermitian - ∑ i ∈ s, p i ≤ r) :
    E.eventDualValue w ≤ r := by
  let A (i : Fin n) (s : Finset (Fin n)) :=
    maxEigenvalue (E.eventEffect_posSemidef s).isHermitian - if i ∈ s then 1 else 0
  have hrw (i : Fin n) : E.eventDualValue w ≤ ∑ s, w s * A i s := by
    rw [show (∑ s, w s * A i s) = _ from E.rowPayoff w i]
    exact sub_le_sub_left (Finset.le_sup' (eventCoverage w) (Finset.mem_univ i)) _
  exact FiniteGame.le_of_probability_certificates A p w hp hp1 hw hw1 hrw
    (fun s ↦ (E.columnPayoff p hp1 s).trans_le (hr s))

private theorem eventUpper_of_density_center {C : Mat n} (hC : C ∈ densityMatrices n)
    (r : ℝ) (h : ∀ P ∈ densityMatrices d,
      traceNorm (effectReadoutMap E.ops P - C) ≤ 2 * r) (s : Finset (Fin n)) :
    maxEigenvalue (E.eventEffect_posSemidef s).isHermitian - ∑ i ∈ s, (C i i).re ≤ r := by
  let Q : Mat n := diagonal (fun i ↦ if i ∈ s then 1 else 0)
  have hQ (X : Mat n) : (Q * X).trace.re = ∑ i ∈ s, (X i i).re := by
    simp [Q, Matrix.trace, diag, diagonal_mul, Complex.re_sum]
  have hQ0 : 0 ≤ Q := (posSemidef_diagonal_iff.mpr fun i ↦ by
    split <;> simp).nonneg
  have hQ1 : Q ≤ 1 := by
    rw [← sub_nonneg]
    change 0 ≤ diagonal (fun _ : Fin n ↦ (1 : ℂ)) - Q
    dsimp only [Q]
    rw [diagonal_sub]
    apply PosSemidef.nonneg
    apply posSemidef_diagonal_iff.mpr
    intro i
    change 0 ≤ (1 : ℂ) - (if i ∈ s then 1 else 0)
    split <;> simp
  let H := (E.eventEffect_posSemidef s).isHermitian
  have hminmax := (minEigenvalue_le H (Classical.choice ‹Nonempty (Fin d)›)).trans
    (le_maxEigenvalue H _)
  obtain ⟨P, hP, hEq⟩ := H.image_re_trace_mul_densityMatrices.symm ▸
    (show maxEigenvalue H ∈ Set.Icc (minEigenvalue H) (maxEigenvalue H) from ⟨hminmax, le_rfl⟩)
  let A := effectReadoutMap E.ops P
  have hA := (effectReadoutMap_positive E.ops E.posSemidef P hP.1).isHermitian
  have ht : A.trace = C.trace := by
    rw [trace_effectReadoutMap_of_sum_eq_one E.ops E.sum_eq_one, hP.2, hC.2]
  have hqa : (Q * A).trace.re = maxEigenvalue H := by
    rw [hQ]
    dsimp only [A]
    rw [E.effectReadoutMap_apply_density hP]
    simp only [diagonal_apply_eq, Complex.ofReal_re, ← E.re_trace_eventEffect_mul]
    exact hEq
  have hh := re_trace_mul_sub_le_traceDistance hA hC.1.isHermitian ht hQ0 hQ1
  rw [hqa, hQ, traceDistance_eq_traceNorm] at hh
  exact hh.trans (by linarith [h P hP])

variable [Nonempty (Fin n)]

/-- Any event distribution supplies a lower bound against every density center,
including nondiagonal centers. The bound is for half the trace-norm error. -/
theorem eventDualValue_le_of_density_center (w : Finset (Fin n) → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1) {C : Mat n} (hC : C ∈ densityMatrices n)
    (r : ℝ) (h : ∀ P ∈ densityMatrices d, traceNorm (effectReadoutMap E.ops P - C) ≤ 2 * r) :
    E.eventDualValue w ≤ r := by
  have hp (i : Fin n) : 0 ≤ (C i i).re :=
    (Complex.nonneg_iff.mp (hC.1.diag_nonneg (i := i))).1
  have hp1 : ∑ i, (C i i).re = 1 := by
    simpa only [Matrix.trace, diag, Complex.re_sum, Complex.one_re] using congrArg Complex.re hC.2
  exact E.weightedEventMax_sub_le _ hp hp1 w hw hw1 r (E.eventUpper_of_density_center hC r h)

/-- The optimal worst-case ordinary trace-norm error to a density matrix is attained
by a diagonal density. Its half is the attained maximum event dual value. -/
theorem exists_isLeast_densityTraceRadius_isGreatest_eventDualValue :
    ∃ r : ℝ,
      (∃ (p : Fin n → ℝ), (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
        ∀ P ∈ densityMatrices d,
          traceNorm (effectReadoutMap E.ops P - diagonal (fun i ↦ (p i : ℂ))) ≤ 2 * r) ∧
      IsLeast {R : ℝ | ∃ C ∈ densityMatrices n,
        ∀ P ∈ densityMatrices d, traceNorm (effectReadoutMap E.ops P - C) ≤ R} (2 * r) ∧
      IsGreatest {r' : ℝ | ∃ w : Finset (Fin n) → ℝ,
        (∀ s, 0 ≤ w s) ∧ (∑ s, w s) = 1 ∧ E.eventDualValue w = r'} r := by
  let A (i : Fin n) (s : Finset (Fin n)) :=
    maxEigenvalue (E.eventEffect_posSemidef s).isHermitian - if i ∈ s then 1 else 0
  obtain ⟨p, w, r, hp, hp1, hw, hw1, hcol, hrow⟩ := FiniteGame.exists_probability_saddle A
  have hcol' (s : Finset (Fin n)) :=
    (E.columnPayoff p hp1 s).symm.trans_le (hcol s)
  have hrow' (i : Fin n) :=
    (hrow i).trans_eq (E.rowPayoff w i)
  have hdual : r ≤ E.eventDualValue w := by
    rw [eventDualValue, le_sub_iff_add_le, add_comm r, ← le_sub_iff_add_le]
    apply Finset.sup'_le
    intro i _
    linarith [hrow' i]
  have hC : diagonal (fun i ↦ (p i : ℂ)) ∈ densityMatrices n := by
    refine ⟨posSemidef_diagonal_iff.mpr fun i ↦ Complex.nonneg_iff.mpr ⟨hp i, rfl⟩, ?_⟩
    rw [trace_diagonal, ← Complex.ofReal_sum, hp1, Complex.ofReal_one]
  have herr := (E.forall_traceNorm_effectReadout_sub_diagonal_le_iff p hp1 r).mpr hcol'
  have heq := le_antisymm (E.eventDualValue_le_of_density_center w hw hw1 hC r herr) hdual
  refine ⟨r, ⟨p, hp, hp1, herr⟩, ⟨⟨_, hC, herr⟩, ?_⟩, ⟨⟨w, hw, hw1, heq⟩, ?_⟩⟩
  · rintro R ⟨C, hC', h⟩
    have hh := E.eventDualValue_le_of_density_center w hw hw1 hC' (R / 2)
      (by intro P hP; linarith [h P hP])
    linarith
  · rintro r' ⟨w', hw', hw1', rfl⟩
    exact E.eventDualValue_le_of_density_center w' hw' hw1' hC r herr

end POVM
