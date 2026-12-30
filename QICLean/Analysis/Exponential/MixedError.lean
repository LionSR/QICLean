/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.MixedEndpoint
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-!
# Size dependence of the mixed twist bound

In the simplified estimate the charge variance and all three
operator errors have absolute coefficients. Only approximate
invariance and clustering involve boundary norms.
-/

@[expose] public section

namespace Matrix

variable {M σ δ ν κ ζ εT εU εc : ℝ}

/-- The finite error of the mixed twist. Here `δ` and `σ`
bound the norm and standard deviation of `T₁ + K₁ - K₁'`. -/
noncomputable def mixedTransportError (M δ σ εT εc εU ν κ ζ : ℝ) : ℝ :=
  let s := 2 * Real.pi
  let p := εT + 2 * εU + (ν * σ + δ * ζ)
  let H := ((√(ν ^ 2 + 2 * p * s) + 2 * κ * s) ^ 2 - ν ^ 2) / 2
  let τ := εc + s * (εT + εU)
  min (1 / 2) (εU + 2 * M * ν +
    (H + (τ + ν ^ 2 + 3 * ((s * κ) ^ 2 + 2 * ζ)) + 2 * ν ^ 2) / 4)

private theorem mixed_phase_cost {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) :
    ((√(ν ^ 2 + 2 * p * s) + 2 * κ * s) ^ 2 - ν ^ 2) / 2 ≤
      ν ^ 2 / 4 + 1.5 * p * s + 6 * (κ * s) ^ 2 := by
  linarith [Real.sq_sqrt (by positivity : 0 ≤ ν ^ 2 + 2 * p * s),
    sq_nonneg (√(ν ^ 2 + 2 * p * s) - 4 * κ * s)]

/-- Only the invariance error and clustering pay for the size of
the boundary observables. The variance of the corrected charge
has an absolute coefficient. -/
theorem mixedTransportError_le (hM : 0 ≤ M) (hT : 0 ≤ εT) (hc : 0 ≤ εc)
    (hU : 0 ≤ εU) (hν : 0 ≤ ν) (hζ : 0 ≤ ζ)
    (hσ₀ : 0 ≤ σ) (hσ : σ ≤ δ) (hδ : δ ≤ 3 * M + εU) :
    mixedTransportError M δ σ εT εc εU ν κ ζ ≤
      4 * εT + εc / 4 + 9 * εU + ν ^ 2 + 90 * κ ^ 2 +
        10 * M * ν + (2 + 8 * M) * ζ := by
  let s := 2 * Real.pi
  let p := εT + 2 * εU + (ν * σ + δ * ζ)
  have hs : 0 ≤ s := by unfold s; positivity
  have hs' : s ≤ 6.3 := by unfold s; linarith [Real.pi_lt_d2]
  have hδ₀ := hσ₀.trans hσ
  have hp : 0 ≤ p := by unfold p; positivity
  have hm := mul_nonneg hM hν
  have hz := mul_nonneg hM hζ
  unfold mixedTransportError
  dsimp only
  rcases le_total (ν + ζ) (5 / 7) with h | h
  · refine (min_le_right _ _).trans ?_
    have h₁ := mixed_phase_cost (ν := ν) (κ := κ) hs hp
    have h₂ : (κ * s) ^ 2 ≤ 40 * κ ^ 2 := by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : s ^ 2 ≤ 40) (sq_nonneg κ)]
    have h₃ : p ≤ εT + 2 * εU + 3 * M * (ν + ζ) + εU * (5 / 7) := by
      unfold p
      linarith [mul_le_mul_of_nonneg_left (hσ.trans hδ) hν,
        mul_le_mul_of_nonneg_right hδ hζ, mul_le_mul_of_nonneg_left h hU]
    have h₄ := mul_le_mul_of_nonneg_left hs' hp
    have h₅ := mul_le_mul_of_nonneg_right hs' (add_nonneg hT hU)
    unfold p at *
    unfold s at *
    linarith [sq_nonneg ν, sq_nonneg κ]
  refine (min_le_left _ _).trans ?_
  linarith [sq_nonneg (ν - 5 / 7), sq_nonneg κ]

end Matrix
