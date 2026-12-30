/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.ThreeStates
public import QICLean.Entropy.Relative.PinskerCurve
public import QICLean.Analysis.Real.TiltStability
import QICLean.Analysis.Real.PolarizationBounds

/-!
# Stability from a discounted entropy triangle

Control of the direct and discounted two-step entropies bounds the
distance across the first step. The first estimate has the optimal
square-root coefficient at zero error. The second retains the
nonlinear Vajda curve when the field is small.
-/

@[expose] public section

open Real Set
open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ τ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hρ₁ : ρ.trace = 1) (hτ : τ.PosSemidef) (hτ₁ : τ.trace = 1)
    (hσ : σ.PosSemidef) (hσ₁ : σ.trace = 1)
    (hk : ∀ v : n → ℂ, τ *ᵥ v = 0 → ρ *ᵥ v = 0)
    (hl : ∀ v : n → ℂ, σ *ᵥ v = 0 → τ *ᵥ v = 0)
    {t E : ℝ} (ht : 0 ≤ t) (he : quantumRelativeEntropy ρ σ ≤ E)
    (hb : quantumRelativeEntropy ρ τ + quantumRelativeEntropy τ σ ≤ E + t * traceNorm (ρ - τ))

include hρ hρ₁ hτ hτ₁ hσ hσ₁ hk hl ht he hb

/-- **Stability of a tilted state in trace norm.** The sensitivity
to a direct entropy error decays exponentially in the field. -/
theorem traceNorm_sub_le_tanh_add_sqrt :
    traceNorm (ρ - τ) ≤ 2 * tanh (t / 2) + √(2 * E) / cosh (t / 2) := by
  obtain ⟨q, hq, h⟩ := exists_tiltPenalty_traceNorm hρ hρ₁ hτ hτ₁ hσ hσ₁ hk hl ht he hb
  exact le_tanh_add_sqrt_of_tiltPenalty hq ht h

/-- **Nonlinear bound.** The excess distance costs at least its
Vajda divergence. This recovers the entire sharp curve at zero field. -/
theorem vajda_sub_tanh_le :
    vajda (max 0 (traceNorm (ρ - τ) - 2 * tanh (t / 2))) ≤ E := by
  obtain ⟨q, hq, h⟩ := exists_tiltPenalty_traceNorm hρ hρ₁ hτ hτ₁ hσ hσ₁ hk hl ht he hb
  simp only [max_def]
  split
  · have hd := traceNorm_sub_lt_two_of_support hρ hρ₁ hτ hτ₁ hk
    obtain ⟨a, ha, heq⟩ := exists_spechtResponse
      (d := traceNorm (ρ - τ) - 2 * tanh (t / 2))
      ⟨by assumption, by linarith only [hd, tanh_nonneg (show 0 ≤ t / 2 by positivity)]⟩
    rw [vajda_eq ha heq]
    linarith only [h a ha, tiltPenalty_le_logSpecht hq ht ha]
  · simpa using h 0 le_rfl

end Matrix
