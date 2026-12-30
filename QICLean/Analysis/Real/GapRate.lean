/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.StripTangent
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimizing the spatial weight for finite-range clustering

In units of the interaction range, let `s` be the spatial exponent and `x` the
separation divided by the growth coefficient before weighting. The strip argument
gives `s x / √(x² + exp(2s))`. The unique optimum has `s = 1 + t` with
`t exp(2+2t) = x²`. A supporting line proves optimality without differentiation.
-/

@[expose] public section

open Real Set

namespace SineStrip

variable {x s t η b : ℝ}

/-- The inverse correlation length in units of the interaction range. -/
noncomputable def spatialRate (x s : ℝ) : ℝ := s * stripPower x (exp s)

theorem stripPower_scale (hb : 0 < b) (η s : ℝ) :
    stripPower η (b * exp s) = stripPower (η / b) (exp s) := by
  have he : η ^ 2 + (b * exp s) ^ 2 = b ^ 2 * ((η / b) ^ 2 + exp s ^ 2) := by
    field_simp
  rw [stripPower, stripPower, he, sqrt_mul (sq_nonneg _), sqrt_sq hb.le, div_div]

theorem exists_parameter (x : ℝ) : ∃ t : ℝ, 0 ≤ t ∧ t * exp (1 + t) ^ 2 = x ^ 2 := by
  let f (t : ℝ) := t * exp (1 + t) ^ 2
  have hc : Continuous f := by unfold f; fun_prop
  have hl : f 0 ≤ x ^ 2 := by simp [f, sq_nonneg]
  have hu : x ^ 2 ≤ f (x ^ 2) :=
    le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (one_le_exp (by positivity)))
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (sq_nonneg x) hc.continuousOn ⟨hl, hu⟩
  exact ⟨t, ht.1, he⟩

/-- The offset of the maximizing exponent above one. -/
noncomputable def gapParameter (x : ℝ) : ℝ := (exists_parameter x).choose

theorem gapParameter_nonneg (x : ℝ) : 0 ≤ gapParameter x := (exists_parameter x).choose_spec.1

theorem gapParameter_eq (x : ℝ) :
    gapParameter x * exp (1 + gapParameter x) ^ 2 = x ^ 2 :=
  (exists_parameter x).choose_spec.2

theorem gapParameter_pos (hx : 0 < x) : 0 < gapParameter x := by
  have he := gapParameter_eq x
  exact pos_of_mul_pos_left (he.symm ▸ sq_pos_of_pos hx) (sq_nonneg _)

/-- Maximum exponential rate over all nonnegative choices of `s`. -/
noncomputable def optimalRate (x : ℝ) : ℝ := √(gapParameter x * (1 + gapParameter x))

theorem optimalRate_pos (hx : 0 < x) : 0 < optimalRate x := by
  have := gapParameter_pos hx
  unfold optimalRate
  positivity

theorem spatialRate_max (hx : 0 < x) :
    spatialRate x (1 + gapParameter x) = optimalRate x := by
  have ht := gapParameter_pos hx
  have hp : 0 ≤ spatialRate x (1 + gapParameter x) :=
    mul_nonneg (by positivity) (stripPower_pos hx _).le
  rw [← sq_eq_sq₀ hp (optimalRate_pos hx).le, optimalRate, sq_sqrt (by positivity),
    spatialRate, stripPower, mul_pow, div_pow, sq_sqrt (by positivity), ← gapParameter_eq x]
  rw [← mul_div_assoc, div_eq_iff (by positivity)]
  ring

/-- **Exact variational principle**, including the unique maximizing exponent. -/
theorem spatialRate_optimal (hx : 0 < x) (hs : 0 ≤ s) :
    spatialRate x s ≤ optimalRate x ∧
      (spatialRate x s = optimalRate x ↔ s = 1 + gapParameter x) := by
  let u := 1 + gapParameter x
  have hu : 0 ≤ u := add_nonneg zero_le_one (gapParameter_nonneg _)
  rw [← spatialRate_max hx]
  refine stripPower_optimal_of_tangent hx hs hu (exp_pos u) (exp_pos u) ?_ ?_
    (fun h ↦ congrArg exp h)
  · rw [← gapParameter_eq x]
    unfold u
    ring
  simpa only [one_mul] using exp_tangent 1 s u

end SineStrip
