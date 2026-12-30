/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.CorrelationStability
public import QICLean.Entropy.Relative.EntropyTriangle
import QICLean.Analysis.TraceNorm.TraceNormAbs
import QICLean.Entropy.Relative.OptimalPinsker

/-!
# Decoupling with a free-energy error

An arbitrary state is tested against its own product marginals
and a thermal state. No lower bound on the eigenvalues of the input
is needed. Only the coupling across the cut enters the field budget.
-/

@[expose] public section

open Matrix Finset ManyBody.GlobalMarkov Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {A : Finset V}
    {L R H K ρ : Matrix (Config X) (Config X) ℂ} (hL : L ∈ supportedOperators X A)
    (hR : R ∈ supportedOperators X Aᶜ) (hH : H.IsHermitian)
    (he : H = L + K + R) (β : ℝ)
local notation "Op" => Matrix (Config X) (Config X) ℂ

variable (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) {c t : ℝ}
    (hK : |β| * ‖K - c • (1 : Matrix (Config X) (Config X) ℂ)‖ ≤ t)

include hL hR hH he hρ ht hK

/-- All slopes are certified by one binary test across the cut. -/
theorem exists_tiltPenalty_productOfMarginals :
    ∃ q ∈ Set.Icc (0 : ℝ) 1, ∀ a : ℝ, 0 ≤ a →
      traceNorm (productOfMarginals ρ A Aᶜ - ρ) * a - tiltPenalty q t a ≤
        quantumRelativeEntropy ρ (gibbsState β H) := by
  simp only [traceNorm_sub_comm (productOfMarginals ρ A Aᶜ) ρ]
  exact exists_tiltPenalty_traceNorm hρ ht
    (productOfMarginals_posSemidef disjoint_compl_right (union_compl A) hρ)
    (trace_productOfMarginals disjoint_compl_right (union_compl A) ht)
    (gibbsState_posSemidef β hH) (gibbsState_trace β hH) (productOfMarginals_kernel_le hρ A)
    ((gibbsState_posDef β hH).ker_le_any _) (le_trans (by positivity) hK) le_rfl
    (quantumRelativeEntropy_productOfMarginals_balance hL hR hH he β hρ ht hK)

/-- **Robust thermal decoupling.** The response to an entropy error
is suppressed by the reciprocal half-field cosh. The field may be
any upper bound on the centered coupling. -/
theorem traceNorm_productOfMarginals_sub_le_tanh_add_sqrt :
    traceNorm (productOfMarginals ρ A Aᶜ - ρ) ≤
      2 * tanh (t / 2) + √(2 * quantumRelativeEntropy ρ (gibbsState β H)) / cosh (t / 2) := by
  obtain ⟨q, hq, hb⟩ := exists_tiltPenalty_productOfMarginals hL hR hH he β hρ ht hK
  exact le_tanh_add_sqrt_of_tiltPenalty hq (le_trans (by positivity) hK) hb

/-- Nonlinear excess above the equilibrium displacement. -/
theorem vajda_productOfMarginals_sub_tanh_le :
    vajda (max 0 (traceNorm (productOfMarginals ρ A Aᶜ - ρ) - 2 * tanh (t / 2))) ≤
      quantumRelativeEntropy ρ (gibbsState β H) := by
  rw [traceNorm_sub_comm]
  exact vajda_sub_tanh_le hρ ht
    (productOfMarginals_posSemidef disjoint_compl_right (union_compl A) hρ)
    (trace_productOfMarginals disjoint_compl_right (union_compl A) ht)
    (gibbsState_posSemidef β hH) (gibbsState_trace β hH) (productOfMarginals_kernel_le hρ A)
    ((gibbsState_posDef β hH).ker_le_any _) (le_trans (by positivity) hK) le_rfl
    (quantumRelativeEntropy_productOfMarginals_balance hL hR hH he β hρ ht hK)

end ManyBody
