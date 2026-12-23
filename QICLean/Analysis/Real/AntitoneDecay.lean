/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Rational-threshold decay criteria for antitone sequences

A nonnegative nonincreasing real sequence converges to zero if and only if
it eventually drops below every positive rational threshold. Because the
positive rationals are countable, this criterion lifts pointwise to an
almost-everywhere characterization and reduces almost-sure decay equivalence
on a finite measure space to equality of finite-index sublevel measures.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

/-- A nonnegative nonincreasing sequence converges to zero if and only if
it drops below every positive rational at some index. -/
theorem tendsto_zero_iff_hits_positive_rational {u : ℕ → ℝ}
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

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Pointwise nonnegative nonincreasing measurable families converge to zero
almost everywhere if and only if, for each positive rational threshold, they
almost surely drop below that threshold at some index. -/
theorem ae_tendsto_zero_iff_ae_hits_positive_rational {f : ℕ → Ω → ℝ}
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

/-- On a finite measure space, two measurable pointwise-nonincreasing families
with identical finite-index sublevel measures drop below a given threshold
almost surely if and only if the other does. -/
theorem ae_exists_lt_iff_of_sublevel_measure_eq [IsFiniteMeasure μ]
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

end MeasureTheory
