/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.ProductOverlap
import QICLean.Entropy.Relative.SharpPetz

/-!
# Equality in the product overlap bounds

Heterogeneous radii require only one qubit per factor. The
Chernoff minimum occurs at the same power in all factors of the
symmetric example, even for different radii.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

variable {N : ℕ} {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
local notation "Qubit" => Matrix (Fin 2) (Fin 2) ℂ

include hr

/-- The additive exponent is optimal for every fixed power. -/
theorem exists_minimal_overlap_prod {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ρ σ : Fin N → Qubit,
      (∀ i, LogLikelihoodBound (ρ i) (σ i) (r i)) ∧ (∀ i, Commute (ρ i) (σ i)) ∧
      petzOverlap s (piKronecker ρ) (piKronecker σ) =
        Real.exp (-(∑ i, Real.overlapExponent s (r i))) := by
  choose ρ σ ha hb hc hd he hf _ hp using fun i ↦ exists_minimal_overlap (hr i) hs
  refine ⟨ρ, σ, fun i ↦ ⟨ha i, hb i, hc i, hd i, _, hf i⟩, he, ?_⟩
  rw [petzOverlap_piKronecker ρ σ (fun i ↦ (ha i).posSemidef)
    (fun i ↦ (hc i).posSemidef), ← sum_neg_distrib, Real.exp_sum]
  exact prod_congr rfl fun i _ ↦ hp i

/-- **Joint equality** for the sharp Chernoff and root-fidelity
product bounds, including the empty product. -/
theorem exists_minimal_chernoff_fidelity_prod :
    ∃ ρ σ : Fin N → Qubit,
      (∀ i, LogLikelihoodBound (ρ i) (σ i) (r i)) ∧ (∀ i, Commute (ρ i) (σ i)) ∧
      chernoffOverlapInf (piKronecker ρ) (piKronecker σ) =
        Real.exp (-(∑ i, Real.log (Real.cosh (r i / 2)))) ∧
      rootFidelity (piKronecker ρ) (piKronecker σ) =
        Real.exp (-(∑ i, Real.log (Real.cosh (r i / 2)))) := by
  choose ρ σ ha hb hc hd he hf _ hp using fun i ↦ exists_minimal_chernoff_fidelity (hr i)
  have h (i : Fin N) : LogLikelihoodBound (ρ i) (σ i) (r i) :=
    ⟨ha i, hb i, hc i, hd i, 0, by simpa using hf i⟩
  have heq : rootFidelity (piKronecker ρ) (piKronecker σ) =
      Real.exp (-(∑ i, Real.log (Real.cosh (r i / 2)))) := by
    rw [rootFidelity_piKronecker (fun i ↦ (ha i).posSemidef)
      (fun i ↦ (hc i).posSemidef), ← sum_neg_distrib, Real.exp_sum]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [hp, Real.exp_neg, Real.exp_log (Real.cosh_pos _)]
  refine ⟨ρ, σ, h, he, le_antisymm ?_ (LogLikelihoodBound.chernoffOverlapInf_prod h), heq⟩
  exact (chernoffOverlapInf_le_petzOverlap _ _ ⟨by norm_num, by norm_num⟩).trans
    ((petzOverlap_half_le_rootFidelity _ _).trans_eq heq)

end Matrix
