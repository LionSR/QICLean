/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.CompactSimplexAffineSaddle
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Minimax for compact families of trace testers

For a compact convex feasible set of matrix families `W`, minimizing the
worst trace pairing of the shifted observables `H i - p i • 1` over
probability weights `p` has an attained certificate. The dual maximizes the
unshifted trace payoff minus the largest real trace of a tester component.
This is the affine simplex game applied to the linear image given by the
component traces and the unshifted trace payoff.

Positivity may be imposed through the feasible set, but the result does not
assume it. No operational identification with a channel norm is used.
-/

@[expose] public section

open scoped Matrix BigOperators

noncomputable section

namespace Matrix

variable {ι n : Type*} [Fintype ι] [Fintype n]

/-- Collect the real traces and the total real trace pairing against the
given observables. -/
def traceTesterScores (H : ι → Matrix n n ℂ) :
    (ι → Matrix n n ℂ) →ₗ[ℝ] (ι → ℝ) × ℝ where
  toFun W := (fun i ↦ (W i).trace.re, ∑ i, (H i * W i).trace.re)
  map_add' W V := by
    ext i
    · simp [trace_add, Complex.add_re]
    · simp [Matrix.mul_add, trace_add, Complex.add_re, Finset.sum_add_distrib]
  map_smul' c W := by
    ext i
    · simp [trace_smul, smul_eq_mul]
    · simp [Matrix.mul_smul, trace_smul, smul_eq_mul, Finset.mul_sum]

/-- The trace mixer is continuous in the coordinate topology. -/
theorem continuous_traceTesterScores (H : ι → Matrix n n ℂ) :
    Continuous (traceTesterScores H) := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun i ↦ Complex.continuous_re.comp
      ((continuous_id.matrix_trace).comp (continuous_apply i))
  · exact continuous_finsetSum _ fun i _ ↦ Complex.continuous_re.comp
      (continuous_const.matrix_mul (continuous_apply i)).matrix_trace

variable [DecidableEq n]

/-- The payoff after subtracting the outcome's probability times the identity
from each observable. -/
def traceTesterPayoff (H : ι → Matrix n n ℂ) (p : ι → ℝ)
    (W : ι → Matrix n n ℂ) : ℝ :=
  ∑ i, ((H i - (p i : ℂ) • 1) * W i).trace.re

/-- Subtracting scalar identities creates exactly the probability-weighted
penalty on the component traces. -/
theorem traceTesterPayoff_eq_simplexAffinePayoff (H : ι → Matrix n n ℂ)
    (p : ι → ℝ) (W : ι → Matrix n n ℂ) :
    traceTesterPayoff H p W = SimplexAffineGame.payoff p (traceTesterScores H W) := by
  simp only [traceTesterPayoff, SimplexAffineGame.payoff, traceTesterScores, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub,
    trace_smul, Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Finset.sum_sub_distrib]

variable [Nonempty ι]

omit [DecidableEq n] in
/-- The dual trace payoff penalizes the largest real mass of a component,
rather than its average under a chosen center. -/
def traceTesterDualPayoff (H W : ι → Matrix n n ℂ) : ℝ :=
  (∑ i, (H i * W i).trace.re) -
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (W i).trace.re)

/-- An optimal feasible tester and a probability vector realize the same
primal and dual values. The test set can impose common domination, trace
constraints or any other compact convex restrictions provided by the caller. -/
theorem exists_attained_traceTester_minimax (H : ι → Matrix n n ℂ)
    {K : Set (ι → Matrix n n ℂ)} (hK : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty) :
    ∃ p ∈ SimplexAffineGame.probabilitySimplex ι, ∃ W ∈ K,
      IsGreatest ((traceTesterPayoff H p) '' K) (traceTesterDualPayoff H W) ∧
      IsGreatest ((traceTesterDualPayoff H) '' K) (traceTesterDualPayoff H W) ∧
      ∀ q ∈ SimplexAffineGame.probabilitySimplex ι,
        traceTesterDualPayoff H W ≤ traceTesterPayoff H q W := by
  let L := traceTesterScores H
  have hL : Continuous L.toAffineMap := continuous_traceTesterScores H
  have hA (W) : L.toAffineMap W = traceTesterScores H W := rfl
  simpa only [hA, ← traceTesterPayoff_eq_simplexAffinePayoff,
    show ∀ W, SimplexAffineGame.dualPayoff (traceTesterScores H W) =
      traceTesterDualPayoff H W from fun _ ↦ rfl] using
    SimplexAffineGame.exists_attained_simplex_minimax_of_affine hK hc hn L.toAffineMap hL

/-- The primal minimax value over the probability simplex equals the dual supremum
over the compact convex tester set. -/
theorem sInf_sSup_traceTesterPayoff_eq_sSup_traceTesterDualPayoff (H : ι → Matrix n n ℂ)
    {K : Set (ι → Matrix n n ℂ)} (hK : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty) :
    sInf ((fun p ↦ sSup ((traceTesterPayoff H p) '' K)) ''
        SimplexAffineGame.probabilitySimplex ι) =
      sSup ((traceTesterDualPayoff H) '' K) := by
  let L := traceTesterScores H
  have hL : Continuous L.toAffineMap := continuous_traceTesterScores H
  have hprim (p : ι → ℝ) :
      (traceTesterPayoff H p) '' K = (SimplexAffineGame.payoff p) '' (L.toAffineMap '' K) := by
    rw [Set.image_image]
    exact Set.image_congr fun W _ ↦ traceTesterPayoff_eq_simplexAffinePayoff H p W
  have hdual :
      (traceTesterDualPayoff H) '' K =
        SimplexAffineGame.dualPayoff '' (L.toAffineMap '' K) := by
    rw [Set.image_image]
    rfl
  simpa only [hprim, hdual] using
    SimplexAffineGame.sInf_sSup_payoff_eq_sSup_dualPayoff
      (hK.image hL) (hc.affine_image L.toAffineMap) (hn.image L.toAffineMap)

end Matrix
