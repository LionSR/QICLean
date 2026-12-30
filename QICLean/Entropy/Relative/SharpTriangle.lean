/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.TiltBound
public import QICLean.Entropy.Relative.TiltedLikelihood

/-!
# Optimal three-state relative entropy inequality

Exactly one qubit suffices to attain the minimum of the larger
of the direct and discounted two-step relative entropies. The
three states are faithful and simultaneously diagonal.
-/

@[expose] public section

open Real Set
open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

section Lower

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ τ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hρ₁ : ρ.trace = 1) (hτ : τ.PosSemidef) (hτ₁ : τ.trace = 1)
    (hσ : σ.PosSemidef) (hσ₁ : σ.trace = 1)
    (hk : ∀ v : n → ℂ, τ *ᵥ v = 0 → ρ *ᵥ v = 0)
    (hl : ∀ v : n → ℂ, σ *ᵥ v = 0 → τ *ᵥ v = 0)
    {t E : ℝ} (ht : 0 ≤ t) (he : quantumRelativeEntropy ρ σ ≤ E)
    (hb : quantumRelativeEntropy ρ τ + quantumRelativeEntropy τ σ ≤ E + t * traceNorm (ρ - τ))

include hρ hρ₁ hτ hτ₁ hσ hσ₁ hk hl ht he hb

/-- **Three-state Vajda inequality** with a linear distance credit
on one leg and the usual finite-entropy support conditions. -/
theorem tiltDivergence_le_of_balance :
    tiltDivergence t (traceNorm (ρ - τ)) ≤ E := by
  obtain ⟨a, ha, heq⟩ := exists_tiltDivergence_slope ht
    (traceNorm_sub_lt_two_of_support hρ hρ₁ hτ hτ₁ hk)
  rw [heq]
  linarith only [traceNorm_sub_mul_le_tiltCost hρ hρ₁ hτ hτ₁ hσ hσ₁ hk hl ht he hb ha]

end Lower

private theorem binary_commute (p q : ℝ) : Commute (binaryState p) (binaryState q) := by
  rw [Commute, SemiconjBy, binaryState, binaryState, diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

variable {t d c : ℝ}

/-- Attainment by positive definite diagonal states of a single qubit.
The direct cost always attains the optimal value. -/
theorem exists_qubit_tiltDivergence (ht : 0 ≤ t) (hd : d ∈ Ico (0 : ℝ) 2) :
    ∃ ρ τ σ : Matrix (Fin 2) (Fin 2) ℂ, ρ.PosDef ∧ ρ.trace = 1 ∧ τ.PosDef ∧ τ.trace = 1 ∧
      σ.PosDef ∧ σ.trace = 1 ∧ Commute ρ τ ∧ Commute ρ σ ∧ Commute τ σ ∧
      traceNorm (ρ - τ) = d ∧ quantumRelativeEntropy ρ σ = tiltDivergence t d ∧
      quantumRelativeEntropy ρ τ + quantumRelativeEntropy τ σ ≤ tiltDivergence t d + t * d := by
  obtain ⟨q, hq, s, hs, w, he, hi⟩ := exists_tiltDivergence_model ht hd
  have hp := binaryTilt_mem_Ioo hq w
  have hz := binaryTilt_mem_Ioo hq (2 * s)
  have hq' : binaryRelativeEntropy q q = 0 := by
    rw [binaryRelativeEntropy, div_self hq.1.ne', div_self (sub_pos.mpr hq.2).ne']
    simp
  have hv : binaryRelativeEntropy (binaryTilt q w) q =
      w * binaryTilt q w - log (binaryPartition q w) := by
    rw [binaryRelativeEntropy_of_binaryTilt hq, binaryTiltInformation, mul_div_assoc, ← binaryTilt]
  refine ⟨_, _, _, binaryState_posDef hp, trace_binaryState _, binaryState_posDef hq,
    trace_binaryState _, binaryState_posDef hz, trace_binaryState _, binary_commute _ _,
    binary_commute _ _, binary_commute _ _, ?_, ?_, ?_⟩
  · rw [traceNorm_binaryState_sub, abs_of_nonneg (by linarith only [he, hd.1])]
    exact he
  · rw [quantumRelativeEntropy_binaryState hp hz, binaryRelativeEntropy_binaryTilt hp hq, hv]
    linarith only [hi]
  rw [quantumRelativeEntropy_binaryState hp hq, quantumRelativeEntropy_binaryState hq hz,
    binaryRelativeEntropy_binaryTilt hq hq, hq', hv]
  linarith only [hi, congrArg (s * ·) he, mul_le_mul_of_nonneg_right hs.2 hd.1]

/-- **Exact universal lower bound.** The two-step entropy receives
a credit of `t` per unit trace norm of the first displacement. -/
theorem entropy_triangle_lower_bound_iff (ht : 0 ≤ t) (hd : d ∈ Ico (0 : ℝ) 2) :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (ρ τ σ : Matrix n n ℂ),
      ρ.PosSemidef → ρ.trace = 1 → τ.PosSemidef → τ.trace = 1 → σ.PosSemidef → σ.trace = 1 →
      (∀ v : n → ℂ, τ *ᵥ v = 0 → ρ *ᵥ v = 0) →
      (∀ v : n → ℂ, σ *ᵥ v = 0 → τ *ᵥ v = 0) → traceNorm (ρ - τ) = d →
      c ≤ max (quantumRelativeEntropy ρ σ)
        (quantumRelativeEntropy ρ τ + quantumRelativeEntropy τ σ - t * d)) ↔
      c ≤ tiltDivergence t d := by
  constructor
  · intro h
    obtain ⟨ρ, τ, σ, hρ, hρ₁, hτ, hτ₁, hσ, hσ₁, _, _, _, he, hu, hb⟩ :=
      exists_qubit_tiltDivergence ht hd
    exact (h _ ρ τ σ hρ.posSemidef hρ₁ hτ.posSemidef hτ₁ hσ.posSemidef hσ₁
      (hτ.ker_le_any _) (hσ.ker_le_any _) he).trans (max_le hu.le (sub_le_iff_le_add.mpr hb))
  intro h n _ _ ρ τ σ hρ hρ₁ hτ hτ₁ hσ hσ₁ hk hl he
  subst d
  exact h.trans (tiltDivergence_le_of_balance hρ hρ₁ hτ hτ₁ hσ hσ₁ hk hl ht
    (le_max_left _ _) (sub_le_iff_le_add.mp (le_max_right _ _)))

end Matrix
