/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.PetzLogWidth
public import QICLean.Channel.Positive.FidelityTesting
public import QICLean.Analysis.TraceNorm.TraceDistance
import QICLean.Analysis.Real.OverlapExpansion
import QICLean.Algebra.Kronecker.KroneckerFactorPositivity
import QICLean.Analysis.FunctionalCalculus.FiniteKroneckerPowers
import QICLean.Channel.Distance.Fidelity

/-!
# Independent perturbations add in squared radius

The exact order-dependent costs and the log cosh costs add. In
particular trace distance scales at most as the Euclidean norm
of the perturbation radii, even with distinct underlying systems,
prior probabilities and temperatures.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

/-- Two faithful states with the spectrum of their log difference
contained in some interval of radius `r`. -/
structure LogLikelihoodBound {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (r : ℝ) : Prop where
  left : ρ.PosDef
  trace_left : ρ.trace = 1
  right : σ.PosDef
  trace_right : σ.trace = 1
  radius : ∃ c : ℝ, ‖CFC.log ρ - CFC.log σ - c • (1 : Matrix n n ℂ)‖ ≤ r

/-- The radius bound forces nonnegativity. -/
theorem LogLikelihoodBound.nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} {r : ℝ} (h : LogLikelihoodBound ρ σ r) : 0 ≤ r := by
  obtain ⟨_, h⟩ := h.radius
  exact (norm_nonneg _).trans h

variable {N : ℕ} {I : Fin N → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {ρ σ : (i : Fin N) → Matrix (I i) (I i) ℂ} {r : Fin N → ℝ} {s p : ℝ}

/-- Root fidelity multiplies for any number of independent state pairs. -/
theorem rootFidelity_piKronecker
    (hρ : ∀ i, (ρ i).PosSemidef) (hσ : ∀ i, (σ i).PosSemidef) :
    rootFidelity (piKronecker ρ) (piKronecker σ) = ∏ i, rootFidelity (ρ i) (σ i) := by
  simp only [rootFidelity_eq_traceNorm, CFC.sqrt_eq_rpow, rpow_piKronecker _ hρ,
    rpow_piKronecker _ hσ, piKronecker_mul, traceNorm_piKronecker]

namespace LogLikelihoodBound

variable (h : ∀ i, LogLikelihoodBound (ρ i) (σ i) (r i))
include h

/-- **Product overlap bound.** The order is the same in all factors. -/
theorem petzOverlap_prod (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-(∑ i, Real.overlapExponent s (r i))) ≤
      petzOverlap s (piKronecker ρ) (piKronecker σ) := by
  rw [petzOverlap_piKronecker ρ σ (fun i ↦ (h i).left.posSemidef)
    (fun i ↦ (h i).right.posSemidef), ← sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ ?_
  obtain ⟨_, hr⟩ := (h i).radius
  exact exp_neg_overlapExponent_le_petzOverlap (h i).left (h i).trace_left (h i).right
    (h i).trace_right hr hs

/-- The Chernoff cost of independent hypotheses is at most the sum
of the sharp individual costs. -/
theorem chernoffOverlapInf_prod :
    Real.exp (-(∑ i, Real.log (Real.cosh (r i / 2)))) ≤
      chernoffOverlapInf (piKronecker ρ) (piKronecker σ) := by
  refine le_csInf ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact (Real.exp_le_exp.mpr (neg_le_neg (sum_le_sum fun i _ ↦
    Real.overlapExponent_le_log_cosh hs (h i).nonneg))).trans (petzOverlap_prod h hs)

/-- The root fidelity lower bound uses the same sum. -/
theorem rootFidelity_prod :
    Real.exp (-(∑ i, Real.log (Real.cosh (r i / 2)))) ≤
      rootFidelity (piKronecker ρ) (piKronecker σ) :=
  (chernoffOverlapInf_prod h).trans
    ((chernoffOverlapInf_le_petzOverlap _ _ ⟨by norm_num, by norm_num⟩).trans
      (petzOverlap_half_le_rootFidelity _ _))

/-- **Dimension-free product stability** with the exact hyperbolic
factor and saturation at trace distance one. -/
theorem traceDistance_prod :
    traceDistance (piKronecker ρ) (piKronecker σ) ≤
      √(1 - Real.exp (-(∑ i, Real.log (Real.cosh (r i / 2)))) ^ 2) := by
  have h₁ := traceDistance_le_sqrt_one_sub_rootFidelity_sq
    (PosSemidef.piKronecker fun i ↦ (h i).left.posSemidef)
    (PosSemidef.piKronecker fun i ↦ (h i).right.posSemidef)
    (by simp [trace_piKronecker, fun i ↦ (h i).trace_left])
    (by simp [trace_piKronecker, fun i ↦ (h i).trace_right])
  exact h₁.trans (Real.sqrt_le_sqrt (sub_le_sub_left
    (pow_le_pow_left₀ (Real.exp_pos _).le (rootFidelity_prod h) 2) _))

/-- **Root-sum-of-squares stability** on arbitrary finite products.
The bound is in full trace norm. -/
theorem traceNorm_prod :
    traceNorm (piKronecker ρ - piKronecker σ) ≤ √(∑ i, r i ^ 2) := by
  let T := ∑ i, Real.log (Real.cosh (r i / 2))
  have hu : 8 * T ≤ ∑ i, r i ^ 2 := by
    unfold T
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have hi := Real.overlapExponent_le_sq (s := 1 / 2) ⟨by norm_num, by norm_num⟩ (h i).nonneg
    rw [Real.overlapExponent_half (h i).nonneg] at hi
    linarith only [hi]
  have hl : 1 - Real.exp (-T) ^ 2 ≤ (∑ i, r i ^ 2) / 4 := by
    rw [sq, ← Real.exp_add]
    linarith only [Real.add_one_le_exp (-T + -T), hu]
  have hd := (traceDistance_prod h).trans (Real.sqrt_le_sqrt hl)
  have h4 : √(4 : ℝ) = 2 := (Real.sqrt_eq_iff_mul_self_eq_of_pos two_pos).mpr (by norm_num)
  rw [traceDistance, Real.sqrt_div (by positivity), h4] at hd
  exact (div_le_div_iff_of_pos_right two_pos).mp hd

/-- **Finite-sample lower bound for any prior.** The hypotheses can
differ in every factor and need not have a common eigenbasis. -/
theorem le_optimalHypothesisTestError_prod (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (1 - √(1 - 4 * p * (1 - p) *
      Real.exp (-(∑ i, Real.log (Real.cosh (r i / 2)))) ^ 2)) / 2 ≤
        optimalHypothesisTestError p (piKronecker ρ) (piKronecker σ) :=
  le_optimalHypothesisTestError_of_le_rootFidelity
    (PosSemidef.piKronecker fun i ↦ (h i).left.posSemidef)
    (PosSemidef.piKronecker fun i ↦ (h i).right.posSemidef)
    (by simp [trace_piKronecker, fun i ↦ (h i).trace_left])
    (by simp [trace_piKronecker, fun i ↦ (h i).trace_right]) hp
    (Real.exp_pos _).le (rootFidelity_prod h)

end LogLikelihoodBound

end Matrix
