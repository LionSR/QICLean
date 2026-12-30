/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.EntropyTriangle
public import QICLean.Analysis.Real.TiltMaximum

/-!
# Exact affine bound for an entropy triangle

The maximum over the one binary test has a closed expression.
The case of a vanishing field gives the quantum Specht lower bound.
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

/-- The larger of the two entropy costs supports this entire family
of affine lower bounds, with no optimization left in the formula. -/
theorem traceNorm_sub_mul_le_tiltCost {a : ℝ} (ha : 0 ≤ a) :
    traceNorm (ρ - τ) * a - E ≤ tiltCost t a := by
  obtain ⟨q, hq, h⟩ := exists_tiltPenalty_traceNorm hρ hρ₁ hτ hτ₁ hσ hσ₁ hk hl ht he hb
  exact le_trans (by linarith only [h a ha]) (tiltPenalty_le_tiltCost hq ht ha)

end Matrix
