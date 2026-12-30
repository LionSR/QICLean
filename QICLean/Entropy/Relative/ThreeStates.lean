/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.Pinsker
public import QICLean.Analysis.Real.TiltPenalty

/-!
# Three states tested with one effect

Compare the direct cost `D(ρ‖σ)` with `D(ρ‖τ)+D(τ‖σ)` minus a linear
charge for the distance from `ρ` to `τ`. The positive-part test for
that distance gives all three binary comparisons simultaneously.
The reference probability may lie on either side of the thermal tilt.
-/

@[expose] public section

open Real Set
open scoped Matrix ComplexOrder MatrixOrder

private theorem partition_mono {x y w : ℝ} (hxy : x ≤ y) (hw : 0 ≤ w) :
    binaryPartition x w ≤ binaryPartition y w := by
  unfold binaryPartition
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (one_le_exp_iff.mpr hw))]

private theorem partition_anti {x y w : ℝ} (hxy : x ≤ y) (hw : 0 ≤ w) :
    binaryPartition y (-w) ≤ binaryPartition x (-w) := by
  unfold binaryPartition
  linarith only [mul_nonneg (sub_nonneg.mpr hxy)
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hw)))]

/-- **Three binary probabilities.** The same affine lower bound holds
for the larger of the direct and discounted two-step costs, including
probabilities zero or one with finite divergence. -/
theorem tiltPenalty_binary_lower {p q z t a : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (hpq₀ : q = 0 → p = 0) (hpq₁ : q = 1 → p = 1)
    (hqz₀ : z = 0 → q = 0) (hqz₁ : z = 1 → q = 1)
    (ht : 0 ≤ t) (ha : 0 ≤ a) :
    2 * (p - q) * a - tiltPenalty q t a ≤
      max (binaryRelativeEntropy p z)
        (binaryRelativeEntropy p q + binaryRelativeEntropy q z - 2 * (p - q) * t) := by
  unfold tiltPenalty
  rcases le_total z (binaryTilt q (2 * t)) with h | h
  · refine le_max_of_le_left ?_
    have hk := binaryRelativeEntropy_lower hp hz (hpq₀ ∘ hqz₀) (hpq₁ ∘ hqz₁) (2 * a)
    have hu := log_le_log (binaryPartition_pos hz (2 * a)) (partition_mono h (by positivity))
    rw [binaryPartition_tilt hq, log_div (binaryPartition_pos hq _).ne'
      (binaryPartition_pos hq _).ne', ← mul_add] at hu
    linarith only [hk, hu]
  refine le_max_of_le_right ?_
  have hk := binaryRelativeEntropy_lower hp hq hpq₀ hpq₁ (2 * (t + a))
  have hj := binaryRelativeEntropy_lower hq hz hqz₀ hqz₁ (-(2 * t))
  have hu := log_le_log (binaryPartition_pos hz (-(2 * t))) (partition_anti h (by positivity))
  rw [binaryPartition_binaryTilt hq, log_inv] at hu
  linarith only [hk, hj, hu]

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ τ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hρ₁ : ρ.trace = 1) (hτ : τ.PosSemidef) (hτ₁ : τ.trace = 1)
    (hσ : σ.PosSemidef) (hσ₁ : σ.trace = 1)
    (hk : ∀ v : n → ℂ, τ *ᵥ v = 0 → ρ *ᵥ v = 0)
    (hl : ∀ v : n → ℂ, σ *ᵥ v = 0 → τ *ᵥ v = 0)
    {t E : ℝ} (ht : 0 ≤ t) (he : quantumRelativeEntropy ρ σ ≤ E)
    (hb : quantumRelativeEntropy ρ τ + quantumRelativeEntropy τ σ ≤ E + t * traceNorm (ρ - τ))

include hρ hρ₁ hτ hτ₁ hσ hσ₁ hk hl ht he hb

/-- **Affine three-state bounds.** One probability works at all slopes.
No pair needs to be faithful provided the supports are nested. -/
theorem exists_tiltPenalty_traceNorm :
    ∃ q ∈ Icc (0 : ℝ) 1, ∀ a : ℝ, 0 ≤ a →
      traceNorm (ρ - τ) * a - tiltPenalty q t a ≤ E := by
  obtain ⟨P, hP, hP₁, hd⟩ := exists_traceNorm_effect hρ hρ₁ hτ hτ₁
  obtain ⟨hpq₀, hpq₁, hpq⟩ := effect_relativeEntropy hP hP₁ hρ hρ₁ hτ hτ₁ hk
  obtain ⟨hqz₀, hqz₁, hqz⟩ := effect_relativeEntropy hP hP₁ hτ hτ₁ hσ hσ₁ hl
  have hpz := binaryRelativeEntropy_le_quantumRelativeEntropy hP hP₁ hρ hρ₁ hσ hσ₁
    fun v hv ↦ hk _ (hl v hv)
  have hq := effect_probability_mem hP hP₁ hτ hτ₁
  refine ⟨_, hq, fun a ha ↦ ?_⟩
  have h := tiltPenalty_binary_lower (effect_probability_mem hP hP₁ hρ hρ₁) hq
    (effect_probability_mem hP hP₁ hσ hσ₁) hpq₀ hpq₁ hqz₀ hqz₁ ht ha
  rw [hd, mul_div_cancel₀ _ two_ne_zero] at h
  exact h.trans (max_le (hpz.trans he) (by linarith only [hpq, hqz, hb]))

end Matrix
