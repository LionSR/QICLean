/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.TransportFluctuations
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fluctuations of corrected transport

The operator on one boundary has a controlled standard deviation
when each boundary is bounded and the two corrected transports
are weakly correlated. No clustering outside this pair is used.
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
  {Ω : EuclideanSpace ℂ n} {U W A B : Matrix n n ℂ} {ν η : ℝ}

local notation "T" => toEuclideanCLM (n := n) (𝕜 := ℂ)

variable {Q T₁ T₂ K₁ K₂ R₁ R₂ : Matrix n n ℂ} {εT εU M ζ κ : ℝ}

theorem norm_correctedTransport_le
    (hU : U ∈ unitaryGroup n ℂ) (hT : ‖T₁‖ ≤ M) (hK : ‖K₁‖ ≤ M)
    (hR : ‖Uᴴ * K₁ * U - R₁‖ ≤ εU) :
    ‖T₁ + K₁ - R₁‖ ≤ 3 * M + εU := by
  have h1 : ‖Uᴴ * K₁ * U‖ ≤ M :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (CStarRing.norm_le_one_of_mem_unitary hU)).trans ((norm_mul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _)
          (CStarRing.norm_le_one_of_mem_unitary (Unitary.star_mem hU))).trans hK)))
  rw [show T₁ + K₁ - R₁ = T₁ + K₁ - Uᴴ * K₁ * U + (Uᴴ * K₁ * U - R₁) by abel]
  linarith [norm_add_le (T₁ + K₁ - Uᴴ * K₁ * U) (Uᴴ * K₁ * U - R₁),
    norm_sub_le (T₁ + K₁) (Uᴴ * K₁ * U), norm_add_le T₁ K₁]

theorem norm_correctedTransport_sum_sub_le
    (hT : ‖Uᴴ * Q * U - Q - T₁ - T₂‖ ≤ εT)
    (hR₁ : ‖Uᴴ * K₁ * U - R₁‖ ≤ εU) (hR₂ : ‖Uᴴ * K₂ * U - R₂‖ ≤ εU) :
    ‖(T₁ + K₁ - R₁) + (T₂ + K₂ - R₂) -
      (Uᴴ * (Q - K₁ - K₂) * U - (Q - K₁ - K₂))‖ ≤ εT + 2 * εU := by
  have h1 : (T₁ + K₁ - R₁) + (T₂ + K₂ - R₂) -
      (Uᴴ * (Q - K₁ - K₂) * U - (Q - K₁ - K₂)) =
      -(Uᴴ * Q * U - Q - T₁ - T₂) + (Uᴴ * K₁ * U - R₁) + (Uᴴ * K₂ * U - R₂) := by
    noncomm_ring
  rw [h1]
  refine norm_add₃_le.trans ?_
  rw [norm_neg, two_mul, ← add_assoc]
  exact add_le_add (add_le_add hT hR₁) hR₂

/-- Bound the fluctuation by using the sum together with a
single covariance between the two corrected transports. -/
theorem sqrt_vectorVariance_correctedTransport_le (hΩ : ‖Ω‖ = 1)
    (hU : U ∈ unitaryGroup n ℂ) (hν : 0 ≤ ν) (hinv : vectorVariance Ω U ≤ ν ^ 2)
    (hκ : 0 ≤ κ) (hK : vectorVariance Ω (Q - K₁ - K₂) ≤ κ ^ 2)
    (hMQ : ‖Q‖ ≤ M) (hMT : ‖T₁‖ ≤ M) (hMT' : ‖T₂‖ ≤ M) (hMK : ‖K₁‖ ≤ M) (hMK' : ‖K₂‖ ≤ M)
    (hT : ‖Uᴴ * Q * U - Q - T₁ - T₂‖ ≤ εT)
    (hR₁ : ‖Uᴴ * K₁ * U - R₁‖ ≤ εU) (hR₂ : ‖Uᴴ * K₂ * U - R₂‖ ≤ εU)
    (hD : (T₁ + K₁ - R₁).IsHermitian) (hζ : 0 ≤ ζ)
    (hc : ‖⟪Ω, T ((T₁ + K₁ - R₁) * (T₂ + K₂ - R₂)) Ω⟫_ℂ -
      ⟪Ω, T (T₁ + K₁ - R₁) Ω⟫_ℂ * ⟪Ω, T (T₂ + K₂ - R₂) Ω⟫_ℂ‖ ≤
      ζ * (‖T₁ + K₁ - R₁‖ * ‖T₂ + K₂ - R₂‖)) :
    √(vectorVariance Ω (T₁ + K₁ - R₁)) ≤
      2 * (κ + εT + εU) + 6 * M * ν + (3 * M + εU) * √ζ := by
  have hm := (norm_nonneg _).trans hMQ
  have he := (norm_nonneg _).trans hR₁
  have ht := (norm_nonneg _).trans hT
  have h1 := sqrt_vectorVariance_le_of_conj_sub hΩ hU hν hinv hκ hK
    (norm_correctedTransport_sum_sub_le hT hR₁ hR₂)
  have h2 := sqrt_vectorVariance_le_of_add hΩ hD h1 hc
  have h3 : ‖Q - K₁ - K₂‖ ≤ 3 * M := by
    linarith [norm_sub_le Q K₁, norm_sub_le (Q - K₁) K₂]
  refine h2.trans (add_le_add ?_ ?_)
  · have h4 := mul_le_mul_of_nonneg_right h3 hν
    linarith
  · rw [mul_comm _ (√ζ), ← Real.sqrt_sq (show 0 ≤ 3 * M + εU by positivity),
      ← Real.sqrt_mul hζ, sq]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mul_le_mul
      (norm_correctedTransport_le hU hMT hMK hR₁) (norm_correctedTransport_le hU hMT' hMK' hR₂)
      (norm_nonneg _) (by positivity)) hζ)

end Matrix
