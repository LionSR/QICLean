/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.BoundaryTwist
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit finite errors for the charge index

Keep apart the change of the state, the phase equation and the
closing of the phase. The linear bound uses only one side, with
no square root loss on clustering. The fluctuation bound uses
the variance of the corrected boundary transport.
-/

@[expose] public section

namespace Matrix

variable {M σ δ ν κ ζ εT εU εc : ℝ}

/-- Distance to the integers. `M` bounds the two near-side norms,
`σ` bounds the standard deviation of the corrected transport.
The clustering parameter `ζ` is a covariance bound. -/
noncomputable def transportError (M σ εT εc εU ν κ ζ : ℝ) : ℝ :=
  let s := 2 * Real.pi
  min (1 / 2) (εU + 2 * M * ν +
    (twistError s (3 * M + εU) σ (εT + 2 * εU) ν κ ζ +
      ((s * εT + εc) + s * (εT + εU) + min 2 (4 * (ν ^ 2 + (s * κ) ^ 2 + 2 * ζ)))) / 4)

theorem transportError_le_half :
    transportError M σ εT εc εU ν κ ζ ≤ 1 / 2 := min_le_left _ _

private theorem phase_close_le {s : ℝ} (hs : 0 ≤ s) (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ) :
    min 2 (4 * (ν ^ 2 + (s * κ) ^ 2 + 2 * ζ)) ≤ 3 * (ν + s * κ) + 8 * ζ := by
  rcases le_total (ν + s * κ) (2 / 3) with h | h
  · refine (min_le_right _ _).trans ?_
    have h1 : 0 ≤ ν + s * κ := by positivity
    nlinarith [mul_nonneg hν (mul_nonneg hs hκ)]
  exact (min_le_left _ _).trans (by linarith)

private theorem twist_le_linear {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 6.3)
    (hδ : 0 ≤ δ) (hT : 0 ≤ εT) (hU : 0 ≤ εU) (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ) :
    twistError s δ σ (εT + 2 * εU) ν κ ζ ≤
      δ * (6.3 * ζ + 25.2 * ν + 40 * (2 * κ + εT + 2 * εU)) := by
  unfold twistError
  dsimp only
  refine (add_le_add le_rfl (min_le_left _ _)).trans ?_
  have h1 : s ^ 2 ≤ 40 := by nlinarith
  calc _ = δ * (s * ζ + 4 * s * ν + s ^ 2 * (2 * κ + εT + 2 * εU)) := by ring
    _ ≤ _ := by gcongr; linarith

/-- A one-sided estimate linear in every input error, including
the correlation bound. This bound is independent of `σ`. -/
theorem transportError_le_linear (hM : 0 ≤ M) (hT : 0 ≤ εT) (hc : 0 ≤ εc)
    (hU : 0 ≤ εU) (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ) :
    transportError M σ εT εc εU ν κ ζ ≤
      (5 + 60 * M) * (εT + εc + εU + ν + κ + ζ) := by
  let E := εT + εc + εU + ν + κ + ζ
  have hE : 0 ≤ E := by unfold E; positivity
  rcases le_total E (1 / 10) with h | h
  · let s := 2 * Real.pi
    have hs : 0 ≤ s := by unfold s; positivity
    have hs' : s ≤ 6.3 := by unfold s; linarith [Real.pi_lt_d2]
    have h1 := twist_le_linear (σ := σ) hs hs' (by positivity : 0 ≤ 3 * M + εU)
      hT hU hν hκ hζ
    have h2 := phase_close_le hs hν hκ hζ
    have h3 : 6.3 * ζ + 25.2 * ν + 40 * (2 * κ + εT + 2 * εU) ≤ 80 * E := by
      unfold E
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hU
    have h5 := mul_le_mul_of_nonneg_left h hU
    have h6 : 3 * M * (6.3 * ζ + 25.2 * ν + 40 * (2 * κ + εT + 2 * εU)) + 8 * M * ν ≤
        240 * M * E := by
      have h7 : 3 * (6.3 * ζ + 25.2 * ν + 40 * (2 * κ + εT + 2 * εU)) + 8 * ν ≤
          240 * E := by unfold E; linarith
      linarith [mul_le_mul_of_nonneg_left h7 hM]
    unfold transportError
    dsimp only
    refine (min_le_right _ _).trans ?_
    unfold E at h4 h5 h6
    unfold s at *
    linarith [mul_le_mul_of_nonneg_right hs' hT, mul_le_mul_of_nonneg_right hs' hU,
      mul_le_mul_of_nonneg_right hs' hκ]
  · refine transportError_le_half.trans ?_
    change (1 : ℝ) / 2 ≤ (5 + 60 * M) * E
    linarith [mul_nonneg hM hE]

private theorem twist_le_quadratic {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 6.3)
    (hδ : 0 ≤ δ) (hT : 0 ≤ εT) (hU : 0 ≤ εU) (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ)
    (hσ : 0 ≤ σ) :
    let R := κ + εT + εU
    twistError s δ σ (εT + 2 * εU) ν κ ζ ≤
      7 * δ * ζ + (σ * (13 * ν + 40 * R) + 2 * δ * (40 * (R * ν) + 84 * R ^ 2)) := by
  intro R
  have h2 : s ^ 2 ≤ 40 := by nlinarith
  have h3 : s ^ 3 ≤ 252 := by rw [pow_succ]; nlinarith
  have hk : κ ≤ R := by unfold R; linarith
  have hR := hκ.trans hk
  have h1 : 2 * ν * s + (2 * κ + (εT + 2 * εU)) * s ^ 2 / 2 ≤ 13 * ν + 40 * R := by
    rw [mul_right_comm 2, mul_comm 40]
    refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) hν) ?_
    have h4 : 2 * κ + (εT + 2 * εU) ≤ 2 * R := by unfold R; linarith
    linarith [mul_le_mul h4 h2 (sq_nonneg s) (by positivity)]
  have h4 : κ * (κ + (εT + 2 * εU)) ≤ R ^ 2 := by unfold R; nlinarith
  have h5 : κ * ν * s ^ 2 + κ * (κ + (εT + 2 * εU)) * s ^ 3 / 3 ≤
      40 * (R * ν) + 84 * R ^ 2 := by
    rw [mul_comm 40]
    refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hk hν) h2
      (sq_nonneg s) (by positivity)) ?_
    linarith [mul_le_mul h4 h3 (by positivity) (sq_nonneg R)]
  unfold twistError
  dsimp only
  refine (add_le_add le_rfl (min_le_right _ _)).trans ?_
  gcongr
  linarith

/-- Variance scaling of the charge fluctuation and linear scaling
of clustering. The displayed sufficient condition on `σ` follows
from norm bounds `M` on the two sides and on the total charge. -/
theorem transportError_le_quadratic (hM : 0 ≤ M) (hT : 0 ≤ εT) (hc : 0 ≤ εc)
    (hU : 0 ≤ εU) (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ)
    (hσ₀ : 0 ≤ σ)
    (hσ : σ ≤ 2 * (κ + εT + εU) + 6 * M * ν + (3 * M + εU) * √ζ) :
    transportError M σ εT εc εU ν κ ζ ≤
      4 * (εT + εc + εU) + 2 * M * ν +
        (100 + 240 * M) * (ν ^ 2 + (κ + εT + εU) ^ 2 + ζ) := by
  let R := κ + εT + εU
  have hR : 0 ≤ R := by unfold R; positivity
  let D := 3 * M + εU
  have hD : 0 ≤ D := by unfold D; positivity
  let E := ν ^ 2 + R ^ 2 + ζ
  have hE : 0 ≤ E := by unfold E; positivity
  rcases le_total εU (1 / 2) with h | h
  · let s := 2 * Real.pi
    have hs : 0 ≤ s := by unfold s; positivity
    have hs' : s ≤ 6.3 := by unfold s; linarith [Real.pi_lt_d2]
    have h1 := twist_le_quadratic hs hs' hD hT hU hν hκ hζ hσ₀
    have h2 : σ * (13 * ν + 40 * R) ≤ (93 + 198 * M + 27 * D) * E := by
      have h3 : 2 * R * (13 * ν + 40 * R) ≤ 93 * E := by
        unfold E
        nlinarith [sq_nonneg (R - ν)]
      have h4 : 6 * ν * (13 * ν + 40 * R) ≤ 198 * E := by
        unfold E
        nlinarith [sq_nonneg (R - ν)]
      have h5 : √ζ * (13 * ν + 40 * R) ≤ 27 * E := by
        unfold E
        nlinarith [sq_nonneg (√ζ - ν), sq_nonneg (√ζ - R), Real.sq_sqrt hζ]
      refine (mul_le_mul_of_nonneg_right hσ (by positivity : 0 ≤ 13 * ν + 40 * R)).trans ?_
      change (2 * R + 6 * M * ν + D * √ζ) * _ ≤ _
      linarith [mul_le_mul_of_nonneg_left h4 hM, mul_le_mul_of_nonneg_left h5 hD]
    have h3 : 7 * ζ + 2 * (40 * (R * ν) + 84 * R ^ 2) ≤ 208 * E := by
      unfold E
      nlinarith [sq_nonneg (R - ν)]
    have h4 : twistError s D σ (εT + 2 * εU) ν κ ζ ≤ (211 + 904 * M) * E := by
      have h5 := mul_le_mul_of_nonneg_right h hE
      have h6 := mul_le_mul_of_nonneg_left h3 hD
      change twistError s D σ _ ν κ ζ ≤ 7 * D * ζ +
        (σ * (13 * ν + 40 * R) + 2 * D * (40 * (R * ν) + 84 * R ^ 2)) at h1
      have h7 : D * E ≤ 3 * M * E + 1 / 2 * E := by unfold D; linarith
      linarith [mul_nonneg hM hE]
    have h5 : min 2 (4 * (ν ^ 2 + (s * κ) ^ 2 + 2 * ζ)) ≤ 160 * E := by
      have hk : κ ≤ R := by unfold R; linarith
      have h6 : (s * κ) ^ 2 ≤ (6.3 * R) ^ 2 := by gcongr
      refine (min_le_right _ _).trans ?_
      unfold E
      nlinarith
    unfold transportError
    dsimp only
    refine (min_le_right _ _).trans ?_
    change εU + 2 * M * ν + (twistError s D σ (εT + 2 * εU) ν κ ζ +
      ((s * εT + εc) + s * (εT + εU) + min 2 (4 * (ν ^ 2 + (s * κ) ^ 2 + 2 * ζ)))) / 4 ≤
      4 * (εT + εc + εU) + 2 * M * ν + (100 + 240 * M) * E
    linarith [mul_le_mul_of_nonneg_right hs' hT, mul_le_mul_of_nonneg_right hs' hU,
      mul_nonneg hM hE]
  · refine transportError_le_half.trans ?_
    change _ ≤ 4 * (εT + εc + εU) + 2 * M * ν + (100 + 240 * M) * E
    linarith [mul_nonneg hM hν, mul_nonneg hM hE]

end Matrix
