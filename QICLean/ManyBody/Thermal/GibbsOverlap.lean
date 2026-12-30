/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.ProductOverlap
public import QICLean.ManyBody.Entropy.GibbsMarkov.Defs
import QICLean.ManyBody.Entropy.GibbsMarkov.ComplexPower
import QICLean.Analysis.Real.OverlapExpansion
import Mathlib.Tactic.Module

/-!
# Discrimination and product stability for Gibbs states

The two partition functions only translate the log-likelihood
interval. The computable radius uses the difference of dimensionless
Hamiltonians modulo scalar addition. All systems can be different.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.GlobalMarkov

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every faithful state is a thermal state of its negative logarithm. -/
theorem gibbsState_log {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (ht : ρ.trace = 1) :
    gibbsState (-1) (CFC.log ρ) = ρ := by
  simp only [gibbsState, neg_neg, one_smul, CFC.exp_log _ hρ.isStrictlyPositive, ht,
    Complex.one_re, inv_one]

section Pair

variable [Nonempty n] {H K : Matrix n n ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (β γ : ℝ) {r s c : ℝ}
local notation "Mat" => Matrix n n ℂ

include hH hK

/-- **Exact reduction to log width.** The two partition functions
disappear from the criterion for a radius bound. -/
theorem logLikelihoodBound_gibbsState_iff :
    LogLikelihoodBound (gibbsState β H) (gibbsState γ K) r ↔
      ∃ c : ℝ, ‖γ • K - β • H - c • (1 : Mat)‖ ≤ r := by
  let a := Real.log (exp (-β • H)).trace.re
  let b := Real.log (exp (-γ • K)).trace.re
  have he : CFC.log (gibbsState β H) - CFC.log (gibbsState γ K) =
      γ • K - β • H + (b - a) • (1 : Mat) := by
    rw [cfc_log_gibbsState β hH, cfc_log_gibbsState γ hK]
    simp only [← Complex.ofReal_neg, Complex.coe_smul]
    unfold a b
    module
  constructor
  · intro h
    obtain ⟨d, hd⟩ := h.radius
    rw [he, add_sub_assoc, ← sub_smul, ← neg_sub d, neg_smul, ← sub_eq_add_neg] at hd
    exact ⟨_, hd⟩
  rintro ⟨d, hd⟩
  refine ⟨gibbsState_posDef β hH, gibbsState_trace β hH,
    gibbsState_posDef γ hK, gibbsState_trace γ hK, d + (b - a), ?_⟩
  rw [he, add_smul, add_sub_add_right_eq_sub]
  exact hd

variable (hr : ‖γ • K - β • H - c • (1 : Matrix n n ℂ)‖ ≤ r)
include hr

/-- Lower bound on the overlap of two possibly noncommuting thermal states. -/
theorem gibbsState_petzOverlap (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-Real.overlapExponent s r) ≤
      petzOverlap s (gibbsState β H) (gibbsState γ K) := by
  have h := (logLikelihoodBound_gibbsState_iff hH hK β γ).mpr ⟨_, hr⟩
  obtain ⟨_, hc⟩ := h.radius
  exact exp_neg_overlapExponent_le_petzOverlap h.left h.trace_left h.right h.trace_right hc hs

/-- Lower bound on thermal root fidelity, valid at signed temperatures. -/
theorem gibbsState_rootFidelity :
    (Real.cosh (r / 2))⁻¹ ≤ rootFidelity (gibbsState β H) (gibbsState γ K) := by
  refine le_trans ?_ (petzOverlap_half_le_rootFidelity _ _)
  have h := gibbsState_petzOverlap hH hK β γ hr (s := 1 / 2) ⟨by norm_num, by norm_num⟩
  rwa [Real.overlapExponent_half ((norm_nonneg _).trans hr),
    Real.exp_neg, Real.exp_log (Real.cosh_pos _)] at h

/-- Chernoff information interpolates between quadratic and linear growth. -/
theorem gibbsState_chernoff_information :
    -Real.log (chernoffOverlapInf (gibbsState β H) (gibbsState γ K)) ≤
      Real.log (Real.cosh (r / 2)) := by
  have h := (logLikelihoodBound_gibbsState_iff hH hK β γ).mpr ⟨_, hr⟩
  obtain ⟨_, hc⟩ := h.radius
  exact neg_log_chernoffOverlapInf_le_log_cosh h.left h.trace_left h.right h.trace_right hc

end Pair

section Product

variable {N : ℕ} {I : Fin N → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Nonempty (I i)] {H K : (i : Fin N) → Matrix (I i) (I i) ℂ}
  (hH : ∀ i, (H i).IsHermitian) (hK : ∀ i, (K i).IsHermitian)
  (β γ : Fin N → ℝ) {c r : Fin N → ℝ}
  (hr : ∀ i, ‖γ i • K i - β i • H i - c i • (1 : Matrix (I i) (I i) ℂ)‖ ≤ r i)

include hH hK hr

/-- **Euclidean accumulation of thermal errors.** In particular equal
local perturbations cost at most the square root of the copy count. -/
theorem traceNorm_gibbsState_prod_le :
    traceNorm (piKronecker (fun i ↦ gibbsState (β i) (H i)) -
      piKronecker (fun i ↦ gibbsState (γ i) (K i))) ≤ √(∑ i, r i ^ 2) :=
  LogLikelihoodBound.traceNorm_prod fun i ↦
    (logLikelihoodBound_gibbsState_iff (hH i) (hK i) _ _).mpr ⟨_, hr i⟩

/-- Discriminating two preparations has a finite-size error floor. -/
theorem le_optimalHypothesisTestError_gibbsState_prod {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (1 - √(1 - 4 * p * (1 - p) *
      Real.exp (-(∑ i, Real.log (Real.cosh (r i / 2)))) ^ 2)) / 2 ≤
        optimalHypothesisTestError p (piKronecker (fun i ↦ gibbsState (β i) (H i)))
          (piKronecker (fun i ↦ gibbsState (γ i) (K i))) :=
  LogLikelihoodBound.le_optimalHypothesisTestError_prod (fun i ↦
    (logLikelihoodBound_gibbsState_iff (hH i) (hK i) _ _).mpr ⟨_, hr i⟩) hp

end Product

end ManyBody.GlobalMarkov
