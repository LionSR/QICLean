/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.Independence.Basic
public import QICLean.Channel.Positive.TraceMemoryDephasing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Exact memory-loss law for independently sampled qubit dephasing

The two complementary dephasing maps in Pathirana, *Asymptotic Replacement
for Quantum Channel Products*, Example 1, jointly erase input memory at
the first basis change. Independent Bernoulli choices therefore give an
exact finite-window survival law, not just an upper bound.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace Matrix

variable {Ω : Type*}

/-- The event that every basis in the window is the specified basis. -/
def qubitConstantBasisEvent (b : ℤ → Ω → Bool) (s : ℤ) (n : ℕ) (v : Bool) : Set Ω :=
  {ω | ∀ j : Fin n, b (s + (j.val : ℤ)) ω = v}

/-- All bases agree, including the empty window. -/
def qubitNoBasisSwitchEvent (b : ℤ → Ω → Bool) (s : ℤ) (n : ℕ) : Set Ω :=
  qubitConstantBasisEvent b s n true ∪ qubitConstantBasisEvent b s n false

private theorem mem_qubitNoBasisSwitchEvent_iff
    (b : ℤ → Ω → Bool) (s : ℤ) (n : ℕ) (ω : Ω) :
    ω ∈ qubitNoBasisSwitchEvent b s n ↔ ∀ j < n, b (s + (j : ℤ)) ω = b s ω := by
  by_cases hn : n = 0
  · subst n
    simp [qubitNoBasisSwitchEvent, qubitConstantBasisEvent]
  have hzero : 0 < n := Nat.pos_of_ne_zero hn
  change (∀ j : Fin n, b (s + (j.val : ℤ)) ω = true) ∨
    (∀ j : Fin n, b (s + (j.val : ℤ)) ω = false) ↔ _
  constructor
  · rintro (ht | hf) j hj
    · exact (ht ⟨j, hj⟩).trans (by simpa using (ht ⟨0, hzero⟩).symm)
    · exact (hf ⟨j, hj⟩).trans (by simpa using (hf ⟨0, hzero⟩).symm)
  · intro h
    cases hv : b s ω with
    | false => exact Or.inr fun j => (h j.val j.isLt).trans hv
    | true => exact Or.inl fun j => (h j.val j.isLt).trans hv

private theorem exists_adjacent_switch_of_not_mem
    {b : ℤ → Ω → Bool} {s : ℤ} {n : ℕ} {ω : Ω}
    (h : ω ∉ qubitNoBasisSwitchEvent b s n) :
    ∃ j : ℕ, j + 2 ≤ n ∧ b (s + (j : ℤ)) ω ≠ b (s + (j : ℤ) + 1) ω := by
  by_contra! hsame
  apply h
  exact (mem_qubitNoBasisSwitchEvent_iff b s n ω).2
    (qubitBasisDephasing_constant_of_no_adjacent_switch (fun t => b t ω) s n hsame)

/-- The coefficient of the window is the indicator of the event that
no basis change has yet occurred. -/
theorem traceMemoryCoefficient_qubitBasisDephasing_eq_indicator
    (b : ℤ → Ω → Bool) (s : ℤ) (n : ℕ) (ω : Ω) :
    traceMemoryCoefficient (channelTimeWindow (fun t => qubitBasisDephasing (b t ω)) s n) =
      (qubitNoBasisSwitchEvent b s n).indicator (fun _ => (1 : ℝ)) ω := by
  by_cases h : ω ∈ qubitNoBasisSwitchEvent b s n
  · rw [Set.indicator_of_mem h]
    exact traceMemoryCoefficient_qubitBasisDephasing_of_constant (fun t => b t ω) s n
      ((mem_qubitNoBasisSwitchEvent_iff b s n ω).1 h)
  · rw [Set.indicator_of_notMem h]
    obtain ⟨j, hj, hne⟩ := exists_adjacent_switch_of_not_mem h
    exact traceMemoryCoefficient_qubitBasisDephasing_of_switch (fun t => b t ω) s hj hne

/-- Not yet being the maximally mixed replacement is exactly the event
that the bases have not switched. -/
theorem qubitBasisDephasing_not_replacement_iff_mem_no_switch
    (b : ℤ → Ω → Bool) (s : ℤ) (n : ℕ) (ω : Ω) :
    channelTimeWindow (fun t => qubitBasisDephasing (b t ω)) s n ≠
      tracePrepareMap (α := Fin 2) maximallyMixedOn ↔ ω ∈ qubitNoBasisSwitchEvent b s n := by
  constructor
  · intro hne
    by_contra h
    obtain ⟨j, hj, hs⟩ := exists_adjacent_switch_of_not_mem h
    exact hne (qubitBasisDephasing_window_eq_replacement_of_switch (fun t => b t ω) s hj hs)
  · intro h he
    have hc := traceMemoryCoefficient_qubitBasisDephasing_eq_indicator b s n ω
    have hτ : (maximallyMixedOn : Matrix (Fin 2) (Fin 2) ℂ) ∈ densityMatrices 2 :=
      ⟨maximallyMixedOn_posSemidef, maximallyMixedOn_trace⟩
    let R : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
      tracePrepareMap (α := Fin 2) maximallyMixedOn
    have hr : R maximallyMixedOn = maximallyMixedOn := by
      simp only [R, tracePrepareMap_apply, maximallyMixedOn_trace, one_smul]
    have hz : traceMemoryCoefficient R = 0 :=
      (traceMemoryCoefficient_eq_zero_iff_eq_tracePrepare R hτ).2 (by rw [hr])
    have hh := congrArg (traceMemoryCoefficient (a := 2) (b := 2)) he
    rw [Set.indicator_of_mem h] at hc
    exact zero_ne_one (hz.symm.trans (hh.symm.trans hc))

section Probability

variable [MeasurableSpace Ω] {μ : Measure Ω}
variable {b : ℤ → Ω → Bool} (hb : ∀ t, Measurable (b t))

omit [MeasurableSpace Ω] in
private theorem qubitConstantBasisEvent_eq_iInter (s : ℤ) (n : ℕ) (v : Bool) :
    qubitConstantBasisEvent b s n v =
      ⋂ j : Fin n, b (s + (j.val : ℤ)) ⁻¹' ({v} : Set Bool) := by
  ext ω
  simp [qubitConstantBasisEvent]

include hb in
/-- A constant-basis cylinder is measurable. -/
theorem measurableSet_qubitConstantBasisEvent (s : ℤ) (n : ℕ) (v : Bool) :
    MeasurableSet (qubitConstantBasisEvent b s n v) := by
  rw [qubitConstantBasisEvent_eq_iInter]
  exact MeasurableSet.iInter fun j => (measurableSet_singleton v).preimage (hb _)

include hb in
/-- The survival event is measurable. -/
theorem measurableSet_qubitNoBasisSwitchEvent (s : ℤ) (n : ℕ) :
    MeasurableSet (qubitNoBasisSwitchEvent b s n) :=
  (measurableSet_qubitConstantBasisEvent hb s n true).union
    (measurableSet_qubitConstantBasisEvent hb s n false)

include hb in
/-- The coefficient is a measurable real random variable. -/
theorem measurable_traceMemoryCoefficient_qubitBasisDephasing (s : ℤ) (n : ℕ) :
    Measurable (fun ω =>
      traceMemoryCoefficient (channelTimeWindow (fun t => qubitBasisDephasing (b t ω)) s n)) := by
  simp_rw [traceMemoryCoefficient_qubitBasisDephasing_eq_indicator]
  exact measurable_const.indicator (measurableSet_qubitNoBasisSwitchEvent hb s n)

/-- Independence multiplies the one-site probabilities for the constant
cylinder. The one-site probability may depend on the time. -/
theorem measure_qubitConstantBasisEvent (hind : iIndepFun b μ)
    (s : ℤ) (n : ℕ) (v : Bool) :
    μ (qubitConstantBasisEvent b s n v) =
      ∏ j : Fin n, μ {ω | b (s + (j.val : ℤ)) ω = v} := by
  let f (j : Fin n) : ℤ := s + (j.val : ℤ)
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    have he : s + (i.val : ℤ) = s + (j.val : ℤ) := h
    omega
  have hi := hind.precomp (g := f) hf
  rw [qubitConstantBasisEvent_eq_iInter]
  exact hi.meas_iInter (fun j => ⟨{v}, measurableSet_singleton v, rfl⟩)

variable [IsProbabilityMeasure μ] {p : ℝ}
variable (hp : ∀ t, μ {ω | b t ω = true} = ENNReal.ofReal p)

include hb hp in
private theorem measure_qubit_basis_false (hp₀ : 0 ≤ p) (t : ℤ) :
    μ {ω | b t ω = false} = ENNReal.ofReal (1 - p) := by
  have ht : MeasurableSet {ω | b t ω = true} :=
    (measurableSet_singleton true).preimage (hb t)
  have he : {ω | b t ω = false} = {ω | b t ω = true}ᶜ := by
    ext ω
    cases h : b t ω <;> simp [h]
  rw [he, prob_compl_eq_one_sub ht, hp t, ENNReal.ofReal_sub 1 hp₀,
    ENNReal.ofReal_one]

include hb hp in
/-- The probability of survival through a nonempty window is the sum of
the probabilities of the two constant words. -/
theorem measure_qubitNoBasisSwitchEvent_iid (hind : iIndepFun b μ)
    (hp₀ : 0 ≤ p) (s : ℤ) {n : ℕ} (hn : 0 < n) :
    μ (qubitNoBasisSwitchEvent b s n) =
      (ENNReal.ofReal p) ^ n + (ENNReal.ofReal (1 - p)) ^ n := by
  have hd : Disjoint (qubitConstantBasisEvent b s n true)
      (qubitConstantBasisEvent b s n false) := by
    refine Set.disjoint_left.2 (fun ω ht hf => ?_)
    have h : true = false := (ht ⟨0, hn⟩).symm.trans (hf ⟨0, hn⟩)
    cases h
  rw [qubitNoBasisSwitchEvent,
    measure_union hd (measurableSet_qubitConstantBasisEvent hb s n false),
    measure_qubitConstantBasisEvent hind, measure_qubitConstantBasisEvent hind]
  simp only [hp, measure_qubit_basis_false hb hp hp₀, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

include hb hp in
/-- The exact tail for not yet being the maximally mixed replacement. -/
theorem measure_qubitBasisDephasing_not_replacement_iid (hind : iIndepFun b μ)
    (hp₀ : 0 ≤ p) (s : ℤ) {n : ℕ} (hn : 0 < n) :
    μ {ω | channelTimeWindow (fun t => qubitBasisDephasing (b t ω)) s n ≠
      tracePrepareMap (α := Fin 2) maximallyMixedOn} =
      (ENNReal.ofReal p) ^ n + (ENNReal.ofReal (1 - p)) ^ n := by
  have he : {ω | channelTimeWindow (fun t => qubitBasisDephasing (b t ω)) s n ≠
      tracePrepareMap (α := Fin 2) maximallyMixedOn} = qubitNoBasisSwitchEvent b s n :=
    Set.ext (qubitBasisDephasing_not_replacement_iff_mem_no_switch b s n)
  rw [he, measure_qubitNoBasisSwitchEvent_iid hb hp hind hp₀ s hn]

include hb hp in
/-- The exact mean trace-memory coefficient equals the survival
probability, written in real arithmetic. -/
theorem integral_traceMemoryCoefficient_qubitBasisDephasing_iid (hind : iIndepFun b μ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (s : ℤ) {n : ℕ} (hn : 0 < n) :
    (∫ ω, traceMemoryCoefficient
      (channelTimeWindow (fun t => qubitBasisDephasing (b t ω)) s n) ∂μ) =
      p ^ n + (1 - p) ^ n := by
  simp_rw [traceMemoryCoefficient_qubitBasisDephasing_eq_indicator]
  change (∫ ω, (qubitNoBasisSwitchEvent b s n).indicator (1 : Ω → ℝ) ω ∂μ) = _
  rw [integral_indicator_one (measurableSet_qubitNoBasisSwitchEvent hb s n), measureReal_def,
    measure_qubitNoBasisSwitchEvent_iid hb hp hind hp₀ s hn,
    ← ENNReal.ofReal_pow hp₀, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp₁),
    ← ENNReal.ofReal_add (pow_nonneg hp₀ _) (pow_nonneg (sub_nonneg.mpr hp₁) _),
    ENNReal.toReal_ofReal (add_nonneg (pow_nonneg hp₀ _) (pow_nonneg (sub_nonneg.mpr hp₁) _))]

include hb hp in
/-- If both bases have positive probability, then almost surely all
sufficiently long prefixes starting at the specified time are exactly
the maximally mixed replacement map. -/
theorem ae_eventually_qubitBasisDephasing_eq_replacement_iid (hind : iIndepFun b μ)
    (hp₀ : 0 < p) (hp₁ : p < 1) (s : ℤ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      channelTimeWindow (fun t => qubitBasisDephasing (b t ω)) s n =
        tracePrepareMap (α := Fin 2) maximallyMixedOn := by
  let E (n : ℕ) := qubitNoBasisSwitchEvent b s (n + 1)
  have hsum : (∑' n, μ (E n)) < ∞ := by
    have he (n : ℕ) : μ (E n) =
        (ENNReal.ofReal p) ^ (n + 1) + (ENNReal.ofReal (1 - p)) ^ (n + 1) :=
      measure_qubitNoBasisSwitchEvent_iid hb hp hind hp₀.le s (Nat.succ_pos n)
    simp_rw [he]
    rw [tsum_add]
    refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
    · refine (tsum_le_tsum (fun n => ?_)).trans_lt
        (tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr hp₁))
      exact pow_le_pow_right_of_le_one' (ENNReal.ofReal_lt_one.mpr hp₁).le (Nat.le_succ n)
    · have hq : ENNReal.ofReal (1 - p) < 1 := ENNReal.ofReal_lt_one.mpr (by linarith)
      refine (tsum_le_tsum (fun n => ?_)).trans_lt (tsum_geometric_lt_top.mpr hq)
      exact pow_le_pow_right_of_le_one' hq.le (Nat.le_succ n)
  refine (ae_eventually_notMem hsum.ne).mono ?_
  intro ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩
  have hnone : ω ∉ qubitNoBasisSwitchEvent b s n := by
    simpa [E, Nat.sub_add_cancel (show 1 ≤ n by omega)] using hN (n - 1) (by omega)
  by_contra hne
  exact hnone ((qubitBasisDephasing_not_replacement_iff_mem_no_switch b s n ω).1 hne)

include hb hp in
/-- A single full-measure set gives eventual exact replacement for
every integer starting time. The length threshold may depend on the
sample and the starting time. -/
theorem ae_forall_start_eventually_qubitBasisDephasing_eq_replacement_iid
    (hind : iIndepFun b μ) (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∀ᵐ ω ∂μ, ∀ s : ℤ, ∀ᶠ n in atTop,
      channelTimeWindow (fun t => qubitBasisDephasing (b t ω)) s n =
        tracePrepareMap (α := Fin 2) maximallyMixedOn := by
  exact ae_all_iff.2 (fun s =>
    ae_eventually_qubitBasisDephasing_eq_replacement_iid hb hp hind hp₀ hp₁ s)

end Probability

end Matrix
