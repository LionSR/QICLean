/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.QubitLikelihood
import QICLean.Analysis.Real.OverlapExpansion
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Channel.Distance.Fidelity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Sharpness of log-width estimates

Faithful binary diagonal states are sufficient for every power. At
power one half a single pair saturates both the Chernoff and the
fidelity estimates. All statements include zero radius.
-/

@[expose] public section

open Set
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

/-- For commuting states the affinity equals the root fidelity,
including on the boundary of the state space. -/
theorem rootFidelity_eq_petzOverlap_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (h : Commute ρ σ) :
    rootFidelity ρ σ = petzOverlap (1 / 2) ρ σ := by
  have hc : Commute (CFC.sqrt ρ) (CFC.sqrt σ) :=
    (h.symm.cfcₙ_nnreal NNReal.sqrt).symm.cfcₙ_nnreal NNReal.sqrt
  have hpos := hc.mul_nonneg (CFC.sqrt_nonneg ρ) (CFC.sqrt_nonneg σ)
  rw [rootFidelity_eq_traceNorm, traceNorm_eq_re_trace_of_posSemidef
    (nonneg_iff_posSemidef.mp hpos), CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow,
    petzOverlap, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

variable {s r b : ℝ} (hr : 0 ≤ r)
local notation "Qubit" => Matrix (Fin 2) (Fin 2) ℂ

include hr

/-- **Sharpness for each order.** The same commuting qubits achieve the
minimum log-Euclidean and Petz overlaps. -/
theorem exists_minimal_overlap (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ ρ σ : Qubit, ρ.PosDef ∧ ρ.trace = 1 ∧ σ.PosDef ∧ σ.trace = 1 ∧ Commute ρ σ ∧
      ‖CFC.log ρ - CFC.log σ - Real.overlapCenter s r • (1 : Qubit)‖ ≤ r ∧
      logEuclideanOverlap s ρ σ = Real.exp (-Real.overlapExponent s r) ∧
      petzOverlap s ρ σ = Real.exp (-Real.overlapExponent s r) := by
  obtain ⟨x, y, h⟩ := BinaryLogPair.exists_optimal hs hr
  have hx := binaryState_posDef h.left
  have hy := binaryState_posDef h.right
  have hh := h.norm_sub_log_le hr
  have hp := h.petzOverlap_eq hr hs
  rw [sub_self, Real.overlapMix, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one,
    add_sub_cancel] at hp
  have he : petzOverlap s (binaryState x) (binaryState y) =
      Real.exp (-Real.overlapExponent s r) := by
    rw [Real.exp_neg]
    exact eq_inv_of_mul_eq_one_right hp
  refine ⟨_, _, hx, trace_binaryState _, hy, trace_binaryState _, commute_diagonal _ _,
    hh, ?_, he⟩
  exact le_antisymm ((logEuclideanOverlap_le_petzOverlap hx hy s).trans_eq he)
    (exp_neg_overlapExponent_le_logEuclideanOverlap hx (trace_binaryState _) hy
      (trace_binaryState _) hh hs)

/-- Optimal universal lower bound in the log-likelihood radius. -/
theorem petzOverlap_logWidth_lower_iff (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) (c : ℝ),
      ρ.PosDef → ρ.trace = 1 → σ.PosDef → σ.trace = 1 →
      ‖CFC.log ρ - CFC.log σ - c • (1 : Matrix n n ℂ)‖ ≤ r →
      b ≤ petzOverlap s ρ σ) ↔ b ≤ Real.exp (-Real.overlapExponent s r) := by
  constructor
  · intro h
    obtain ⟨ρ, σ, hρ, ht, hσ, hu, _, hw, _, he⟩ := exists_minimal_overlap hr hs
    exact (h _ ρ σ _ hρ ht hσ hu hw).trans_eq he
  intro h n _ _ ρ σ c hρ ht hσ hu hw
  exact h.trans (exp_neg_overlapExponent_le_petzOverlap hρ ht hσ hu hw hs)

/-- One commuting pair with centered log likelihood is extremal
for both distinguishability measures. -/
theorem exists_minimal_chernoff_fidelity :
    ∃ ρ σ : Qubit, ρ.PosDef ∧ ρ.trace = 1 ∧ σ.PosDef ∧ σ.trace = 1 ∧ Commute ρ σ ∧
      ‖CFC.log ρ - CFC.log σ‖ ≤ r ∧
      chernoffOverlapInf ρ σ = (Real.cosh (r / 2))⁻¹ ∧
      rootFidelity ρ σ = (Real.cosh (r / 2))⁻¹ := by
  have hs : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨ρ, σ, hρ, ht, hσ, hu, hc, hw, _, he⟩ := exists_minimal_overlap hr hs
  have hl := inv_cosh_le_chernoffOverlapInf hρ ht hσ hu hw
  rw [Real.overlapExponent_half hr, Real.exp_neg, Real.exp_log (Real.cosh_pos _)] at he
  rw [Real.overlapCenter, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    sub_self, zero_smul, sub_zero] at hw
  exact ⟨ρ, σ, hρ, ht, hσ, hu, hc, hw,
    ((chernoffOverlapInf_le_petzOverlap ρ σ hs).trans_eq he).antisymm hl,
    (rootFidelity_eq_petzOverlap_of_commute hc).trans he⟩

/-- Exact dimension-independent Chernoff overlap floor. -/
theorem chernoffOverlapInf_logWidth_lower_iff :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) (c : ℝ),
      ρ.PosDef → ρ.trace = 1 → σ.PosDef → σ.trace = 1 →
      ‖CFC.log ρ - CFC.log σ - c • (1 : Matrix n n ℂ)‖ ≤ r →
      b ≤ chernoffOverlapInf ρ σ) ↔ b ≤ (Real.cosh (r / 2))⁻¹ := by
  constructor
  · intro h
    obtain ⟨ρ, σ, hρ, ht, hσ, hu, _, hw, he, _⟩ := exists_minimal_chernoff_fidelity hr
    exact (h _ ρ σ 0 hρ ht hσ hu (by simpa using hw)).trans_eq he
  intro h n _ _ ρ σ c hρ ht hσ hu hw
  exact h.trans (inv_cosh_le_chernoffOverlapInf hρ ht hσ hu hw)

/-- Exact dimension-independent root fidelity floor. -/
theorem rootFidelity_logWidth_lower_iff :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) (c : ℝ),
      ρ.PosDef → ρ.trace = 1 → σ.PosDef → σ.trace = 1 →
      ‖CFC.log ρ - CFC.log σ - c • (1 : Matrix n n ℂ)‖ ≤ r →
      b ≤ rootFidelity ρ σ) ↔ b ≤ (Real.cosh (r / 2))⁻¹ := by
  constructor
  · intro h
    obtain ⟨ρ, σ, hρ, ht, hσ, hu, _, hw, _, he⟩ := exists_minimal_chernoff_fidelity hr
    exact (h _ ρ σ 0 hρ ht hσ hu (by simpa using hw)).trans_eq he
  intro h n _ _ ρ σ c hρ ht hσ hu hw
  exact h.trans (inv_cosh_le_rootFidelity hρ ht hσ hu hw)

end Matrix
