/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.AnalyticClustering
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimizing the spatial weight for finite-range clustering

In units of the interaction range, let `s` be the spatial exponent and `x` the
separation divided by the growth coefficient before weighting. The strip argument
gives `s x / √(x² + exp(2s))`. The unique optimum has `s = 1 + t` with
`t exp(2+2t) = x²`. A quadratic comparison proves optimality without differentiation.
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

private theorem parabola (ht : 0 < t) (hs : 0 ≤ s) :
    s ^ 2 ≤ t * (1 + t) + (1 + t) * exp (s - (1 + t)) ^ 2 ∧
      (s ^ 2 = t * (1 + t) + (1 + t) * exp (s - (1 + t)) ^ 2 → s = 1 + t) := by
  rcases le_total s t with h | h
  · have hlt : s ^ 2 < t * (1 + t) + (1 + t) * exp (s - (1 + t)) ^ 2 :=
      lt_of_lt_of_le (by nlinarith [pow_le_pow_left₀ hs h 2] : s ^ 2 < t * (1 + t))
        (le_add_of_nonneg_right (by positivity))
    exact ⟨hlt.le, fun he ↦ (hlt.ne he).elim⟩
  have he : s - t ≤ exp (s - (1 + t)) := by linarith [add_one_le_exp (s - (1 + t))]
  have hb : s ^ 2 + t * (s - (1 + t)) ^ 2 ≤
      t * (1 + t) + (1 + t) * exp (s - (1 + t)) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr h) he 2)
      (show 0 ≤ 1 + t by positivity)]
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans hb, fun heq ↦ ?_⟩
  by_contra hn
  linarith [mul_pos ht (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]

private theorem rate_sq (hx : 0 < x) (s : ℝ) :
    spatialRate x s ^ 2 = s ^ 2 * gapParameter x /
      (gapParameter x + exp (s - (1 + gapParameter x)) ^ 2) := by
  unfold spatialRate stripPower
  rw [mul_pow, div_pow, sq_sqrt (by positivity), ← gapParameter_eq x, exp_sub, div_pow]
  have := gapParameter_pos hx
  field_simp

/-- **Exact variational principle**, including the unique maximizing exponent. -/
theorem spatialRate_optimal (hx : 0 < x) (hs : 0 ≤ s) :
    spatialRate x s ≤ optimalRate x ∧
      (spatialRate x s = optimalRate x ↔ s = 1 + gapParameter x) := by
  let t := gapParameter x
  have ht : 0 < t := gapParameter_pos hx
  have h₀ : 0 ≤ spatialRate x s := mul_nonneg hs (stripPower_pos hx _).le
  have h₁ := (optimalRate_pos hx).le
  rw [← sq_le_sq₀ h₀ h₁, ← sq_eq_sq₀ h₀ h₁, rate_sq hx]
  have ho : optimalRate x ^ 2 = t * (1 + t) := sq_sqrt (by positivity : 0 ≤ t * (1 + t))
  rw [ho, div_le_iff₀ (by positivity : 0 < t + exp (s - (1 + t)) ^ 2),
    div_eq_iff (by positivity : t + exp (s - (1 + t)) ^ 2 ≠ 0)]
  have he : t * (1 + t) * (t + exp (s - (1 + t)) ^ 2) =
      (t * (1 + t) + (1 + t) * exp (s - (1 + t)) ^ 2) * t := by ring
  change s ^ 2 * t ≤ t * (1 + t) * (t + exp (s - (1 + t)) ^ 2) ∧
    (s ^ 2 * t = t * (1 + t) * (t + exp (s - (1 + t)) ^ 2) ↔ s = 1 + t)
  rw [he, mul_le_mul_iff_left₀ ht, mul_left_inj' ht.ne']
  obtain ⟨hb, hu⟩ := parabola ht hs
  exact ⟨hb, hu, fun h ↦ by rw [h, sub_self, exp_zero]; ring⟩

theorem spatialRate_max (hx : 0 < x) :
    spatialRate x (1 + gapParameter x) = optimalRate x :=
  ((spatialRate_optimal hx (add_nonneg zero_le_one (gapParameter_nonneg _))).2).mpr rfl

end SineStrip
