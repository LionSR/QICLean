/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.TransportErrors
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A first-order bound independent of the size of the charge

Use separate estimates for the linear and quadratic terms.
The transport and localization errors have no volume factor,
even when the bound on the correction grows with the volume.
-/

public section

namespace Matrix

variable {M σ δ ν κ ζ εT εU εc : ℝ}
variable {s R : ℝ}

private theorem quadratic_twist (hs : 0 ≤ s) (hs' : s ≤ 6.3)
    (hT : 0 ≤ εT) (hU : 0 ≤ εU) (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ)
    (hδ : 0 ≤ δ) (hR : εT + εU + ν + κ ≤ R)
    (h1 : δ * ζ ≤ 3 * R ^ 2) (h2 : δ * κ ≤ 3 * R) (h3 : σ ≤ 6 * R) :
    twistError s δ σ (εT + 2 * εU) ν κ ζ ≤ 1270 * R ^ 2 := by
  have hR₀ : 0 ≤ R := (by positivity : 0 ≤ εT + εU + ν + κ).trans hR
  have hs₂ : s ^ 2 ≤ 40 := by nlinarith
  have hs₃ : s ^ 3 ≤ 252 := by rw [pow_succ]; nlinarith
  have hI : 2 * ν * s + (2 * κ + (εT + 2 * εU)) * s ^ 2 / 2 ≤ 40 * R := by
    linarith [mul_le_mul_of_nonneg_left hs' hν, mul_le_mul_of_nonneg_left hs₂
      (by positivity : 0 ≤ 2 * κ + (εT + 2 * εU))]
  have hJ : κ * ν * s ^ 2 + κ * (κ + (εT + 2 * εU)) * s ^ 3 / 3 ≤ 168 * κ * R := by
    linarith [mul_le_mul_of_nonneg_left hs₂ (mul_nonneg hκ hν),
      mul_le_mul_of_nonneg_left hs₃ (by positivity : 0 ≤ κ * (κ + (εT + 2 * εU))),
      mul_le_mul_of_nonneg_left hR hκ, mul_nonneg hκ hν, mul_nonneg hκ hT, sq_nonneg κ]
  unfold twistError
  dsimp only
  refine (add_le_add le_rfl (min_le_right _ _)).trans ?_
  have h4 : s * δ * ζ ≤ 7 * (3 * R ^ 2) := by
    rw [mul_assoc]
    exact mul_le_mul (by linarith) h1 (by positivity) (by norm_num)
  have h5 := mul_le_mul h3 hI (by positivity) (by positivity)
  have h6 := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 2 * δ)
  linarith [mul_le_mul_of_nonneg_right h2 hR₀, sq_nonneg R]

/-- In this estimate the two operator errors are unweighted to
first order. Only the state errors pay for the size of the
observables. Compare with `transportError_le_quadratic` when
charge fluctuations or correlations are dominant. -/
theorem transportError_le_volume (hM : 0 ≤ M) (hT : 0 ≤ εT) (hc : 0 ≤ εc)
    (hU : 0 ≤ εU) (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ)
    (hσ : σ ≤ 2 * (κ + εT + εU) + 6 * M * ν + (3 * M + εU) * √ζ) :
    transportError M σ εT εc εU ν κ ζ ≤
      4 * (εT + εc + εU) + 2 * M * ν +
        360 * (εT + εU + (1 + M) * (ν + κ + √ζ)) ^ 2 := by
  let R := εT + εU + (1 + M) * (ν + κ + √ζ)
  have hr := Real.sqrt_nonneg ζ
  have hm := mul_nonneg hM hκ
  have hn := mul_nonneg hM hν
  have hw := mul_nonneg hM hr
  have hR : εT + εU + ν + κ ≤ R := by unfold R; linarith
  have hR₀ : 0 ≤ R := by unfold R; positivity
  rcases le_total εU 1 with h | h
  · let s := 2 * Real.pi
    have hs : 0 ≤ s := by unfold s; positivity
    have hs' : s ≤ 6.3 := by unfold s; linarith [Real.pi_lt_d2]
    have h1 : (3 * M + εU) * ζ ≤ 3 * R ^ 2 := by
      have h2 : (3 * M + εU) * √ζ ≤ 3 * R := by
        unfold R
        linarith [mul_le_mul_of_nonneg_right h hr]
      have h3 : √ζ ≤ R := by unfold R; linarith
      have h4 := mul_le_mul h2 h3 hr (by positivity)
      rw [mul_assoc _ (√ζ), Real.mul_self_sqrt hζ] at h4
      linarith
    have h2 : (3 * M + εU) * κ ≤ 3 * R := by
      unfold R
      linarith [mul_le_mul_of_nonneg_right h hκ]
    have h3 : σ ≤ 6 * R := by
      unfold R
      linarith [mul_le_mul_of_nonneg_right h hr]
    have h4 := quadratic_twist hs hs' hT hU hν hκ hζ (by positivity) hR h1 h2 h3
    have h5 : min 2 (4 * (ν ^ 2 + (s * κ) ^ 2 + 2 * ζ)) ≤ 160 * R ^ 2 := by
      have h6 : (s * κ) ^ 2 ≤ 40 * κ ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have h7 : ν + κ + √ζ ≤ R := by unfold R; linarith
      have h8 := pow_le_pow_left₀ (by positivity) h7 2
      refine (min_le_right _ _).trans ?_
      nlinarith [mul_nonneg hν hκ, mul_nonneg hν hr, mul_nonneg hκ hr, Real.sq_sqrt hζ]
    unfold transportError
    dsimp only
    refine (min_le_right _ _).trans ?_
    change _ ≤ 4 * (εT + εc + εU) + 2 * M * ν + 360 * R ^ 2
    unfold s at *
    linarith [mul_le_mul_of_nonneg_right hs' hT, mul_le_mul_of_nonneg_right hs' hU, sq_nonneg R]
  · refine transportError_le_half.trans ?_
    change _ ≤ 4 * (εT + εc + εU) + 2 * M * ν + 360 * R ^ 2
    linarith [sq_nonneg R]

end Matrix
