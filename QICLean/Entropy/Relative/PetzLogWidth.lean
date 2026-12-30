/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.LogOverlap
public import QICLean.Channel.Positive.QuantumChernoffConverse
public import QICLean.Analysis.TraceInequality.RootFidelity
import QICLean.Analysis.Real.OverlapExpansion
import QICLean.Analysis.FunctionalCalculus.MatrixPowers
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt

/-!
# Petz overlap and the width of a log likelihood

For two faithful states only the spectral width of `log ρ - log σ`
is needed. The power dependence is retained through the endpoint
orders. The uniform estimate bounds the Chernoff information and
the root fidelity. No commutation assumption is made.
-/

@[expose] public section

open NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ} {s r c : ℝ}
local notation "Mat" => Matrix n n ℂ

/-- The log-Euclidean overlap is used here only on faithful states. -/
noncomputable def logEuclideanOverlap (s : ℝ) (ρ σ : Mat) :=
  (exp (s • CFC.log ρ + (1 - s) • CFC.log σ)).trace.re

/-- The order-one-half Petz overlap lower bounds the root fidelity. -/
theorem petzOverlap_half_le_rootFidelity (ρ σ : Mat) :
    petzOverlap (1 / 2) ρ σ ≤ rootFidelity ρ σ := by
  refine ((Complex.re_le_norm _).trans (le_of_eq ?_)).trans
    (norm_trace_sqrt_mul_sqrt_le_rootFidelity ρ σ)
  rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

/-- **Golden–Thompson for overlaps.** -/
theorem logEuclideanOverlap_le_petzOverlap (hρ : ρ.PosDef) (hσ : σ.PosDef) (s : ℝ) :
    logEuclideanOverlap s ρ σ ≤ petzOverlap s ρ σ := by
  have he {M : Mat} (h : M.PosDef) (q : ℝ) : exp (q • CFC.log M) = M ^ q := by
    rw [← h.cfc_log_rpow, CFC.exp_log _ (h.rpow q).isStrictlyPositive]
  have h := ((IsSelfAdjoint.log (a := ρ)).isHermitian.smul (IsSelfAdjoint.all s)).goldenThompson
    ((IsSelfAdjoint.log (a := σ)).isHermitian.smul (IsSelfAdjoint.all (1 - s)))
  rwa [he hρ, he hσ] at h

variable (hρ : ρ.PosDef) (ht : ρ.trace = 1) (hσ : σ.PosDef) (hu : σ.trace = 1)
    (hw : ‖CFC.log ρ - CFC.log σ - c • (1 : Matrix n n ℂ)‖ ≤ r)

include hρ ht hσ hu hw

/-- Bound retaining the position of the log-likelihood interval.
The extra factor is one precisely at the optimal center for interior powers. -/
theorem overlapMix_le_logEuclideanOverlap (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Real.overlapMix s (Real.overlapCenter s r - c) ≤
      Real.exp (Real.overlapExponent s r) * logEuclideanOverlap s ρ σ := by
  have h := trace_exp_interpolate_lower (IsSelfAdjoint.log (a := ρ)).isHermitian
    (IsSelfAdjoint.log (a := σ)).isHermitian hs hw
  simpa only [CFC.exp_log _ hρ.isStrictlyPositive, CFC.exp_log _ hσ.isStrictlyPositive,
    ht, hu, Complex.one_re, mul_one, Real.overlapMix, logEuclideanOverlap] using h

/-- **Order-dependent sharp lower bound** on the log-Euclidean overlap. -/
theorem exp_neg_overlapExponent_le_logEuclideanOverlap (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-Real.overlapExponent s r) ≤ logEuclideanOverlap s ρ σ := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), mul_comm]
  exact (Real.one_le_overlapMix hs _).trans (overlapMix_le_logEuclideanOverlap hρ ht hσ hu hw hs)

/-- **Order-dependent sharp lower bound** on the ordinary Petz overlap. -/
theorem exp_neg_overlapExponent_le_petzOverlap (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-Real.overlapExponent s r) ≤ petzOverlap s ρ σ :=
  (exp_neg_overlapExponent_le_logEuclideanOverlap hρ ht hσ hu hw hs).trans
    (logEuclideanOverlap_le_petzOverlap hρ hσ s)

/-- Subgaussian form with the correct vanishing at both endpoints. -/
theorem exp_neg_sq_le_petzOverlap (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-(s * (1 - s) * r ^ 2 / 2)) ≤ petzOverlap s ρ σ :=
  (Real.exp_le_exp.mpr (neg_le_neg (Real.overlapExponent_le_sq hs
    ((norm_nonneg _).trans hw)))).trans
    (exp_neg_overlapExponent_le_petzOverlap hρ ht hσ hu hw hs)

/-- A uniform lower bound in terms of the radius of the logarithm difference. -/
theorem inv_cosh_le_petzOverlap (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (Real.cosh (r / 2))⁻¹ ≤ petzOverlap s ρ σ := by
  refine le_trans ?_ (exp_neg_overlapExponent_le_petzOverlap hρ ht hσ hu hw hs)
  have h := Real.exp_le_exp.mpr (neg_le_neg (Real.overlapExponent_le_log_cosh hs
    ((norm_nonneg _).trans hw)))
  rwa [Real.exp_neg (Real.log _), Real.exp_log (Real.cosh_pos _)] at h

/-- **Sharp Chernoff overlap bound** from the width of the difference of logarithms. -/
theorem inv_cosh_le_chernoffOverlapInf :
    (Real.cosh (r / 2))⁻¹ ≤ chernoffOverlapInf ρ σ := by
  exact le_csInf ((Set.nonempty_Icc.mpr zero_le_one).image _)
    fun _ ⟨_, hs, he⟩ ↦ he ▸ inv_cosh_le_petzOverlap hρ ht hσ hu hw hs

/-- Chernoff information grows quadratically for small perturbations. -/
theorem neg_log_chernoffOverlapInf_le_log_cosh :
    -Real.log (chernoffOverlapInf ρ σ) ≤ Real.log (Real.cosh (r / 2)) := by
  have h := Real.log_le_log (inv_pos.mpr (Real.cosh_pos _))
    (inv_cosh_le_chernoffOverlapInf hρ ht hσ hu hw)
  rw [Real.log_inv] at h
  exact neg_le.mp h

/-- **Sharp lower bound** on root fidelity. -/
theorem inv_cosh_le_rootFidelity :
    (Real.cosh (r / 2))⁻¹ ≤ rootFidelity ρ σ :=
  (inv_cosh_le_petzOverlap hρ ht hσ hu hw ⟨by norm_num, by norm_num⟩).trans
    (petzOverlap_half_le_rootFidelity ρ σ)

end Matrix
