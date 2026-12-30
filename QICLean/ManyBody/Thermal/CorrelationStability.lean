/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.MarginalInformation
public import QICLean.Entropy.Relative.EntropyResponse
import QICLean.Analysis.Real.BinaryTilt
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs
import QICLean.Entropy.Relative.OptimalPinsker

/-!
# Uniform correlation stability at a cut

For a Gibbs state the sum of the two relative entropies to and from
the product of its marginals is a crossing-energy difference. Therefore
the nonlinear perturbation modulus applies directly, independently of
the internal energies on either side.
-/

@[expose] public section

open Matrix Finset ManyBody.GlobalMarkov
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {A : Finset V}
    {L R H K ρ : Matrix (Config X) (Config X) ℂ} (hL : L ∈ supportedOperators X A)
    (hR : R ∈ supportedOperators X Aᶜ) (hH : H.IsHermitian)
    (he : H = L + K + R) (β : ℝ)
local notation "Op" => Matrix (Config X) (Config X) ℂ

include hL hR hH he

/-- The symmetric entropy balance in configuration coordinates. -/
theorem quantumRelativeEntropy_sum_productOfMarginals :
    let σ := gibbsState β H
    let τ := productOfMarginals σ A Aᶜ
    quantumRelativeEntropy τ σ + quantumRelativeEntropy σ τ =
      ((β • K) * (τ - σ)).trace.re := by
  have h := stateMutualInformation_gibbsState_add_relativeEntropy
    disjoint_compl_right (union_compl A) hL hR hH he β
  rw [stateMutualInformation_eq_quantumRelativeEntropy (gibbsState_posSemidef β hH) A] at h
  dsimp only
  rw [Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul, add_comm]
  exact h

/-- **Nonlinear thermal distance to independence.** The bound is uniform
in the dimensions, temperature sign, and the Hamiltonians within each side. -/
theorem traceNorm_productOfMarginals_sub_gibbsState_le_tanh_center (c : ℝ) :
    traceNorm (productOfMarginals (gibbsState β H) A Aᶜ - gibbsState β H) ≤
      2 * Real.tanh (|β| * ‖K - c • (1 : Op)‖ / 2) := by
  have h := traceNorm_sub_le_tanh_of_balance
    (productOfMarginals_posDef (gibbsState_posDef β hH) A)
    (trace_productOfMarginals disjoint_compl_right (union_compl A) (gibbsState_trace β hH))
    (gibbsState_posDef β hH) (gibbsState_trace β hH)
    (quantumRelativeEntropy_sum_productOfMarginals hL hR hH he β).le (β * c)
  rwa [mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs] at h

/-- Basic form for a bound on the norm of the crossing part. -/
theorem traceNorm_productOfMarginals_sub_gibbsState_le_tanh {J : ℝ} (hJ : ‖K‖ ≤ J) :
    traceNorm (productOfMarginals (gibbsState β H) A Aᶜ - gibbsState β H) ≤
      2 * Real.tanh (|β| * J / 2) := by
  have h := traceNorm_productOfMarginals_sub_gibbsState_le_tanh_center hL hR hH he β 0
  rw [zero_smul, sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.strictMono_tanh.monotone ?_) (by norm_num))
  gcongr

/-- The reverse relative entropy, usually thrown away in the area law,
satisfies the very same spectral upper bound. -/
theorem quantumRelativeEntropy_productOfMarginals_le_logSpecht
    (hK : K.IsHermitian) (c : ℝ) :
    quantumRelativeEntropy (productOfMarginals (gibbsState β H) A Aᶜ) (gibbsState β H) ≤
      Real.logSpecht (2 * (|β| * ‖K - c • (1 : Op)‖)) := by
  have h := quantumRelativeEntropy_le_logSpecht_of_balance
    (productOfMarginals_posDef (gibbsState_posDef β hH) A)
    (trace_productOfMarginals disjoint_compl_right (union_compl A) (gibbsState_trace β hH))
    (gibbsState_posDef β hH) (gibbsState_trace β hH)
    (quantumRelativeEntropy_sum_productOfMarginals hL hR hH he β).le
    (hK.smul (IsSelfAdjoint.all β)) (β * c)
  rwa [mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs] at h

/-- **Discounted entropy triangle across a cut.** The excess over
the direct relative entropy is paid for only by the centered coupling. -/
theorem quantumRelativeEntropy_productOfMarginals_balance
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) {c t : ℝ} (hK : |β| * ‖K - c • (1 : Op)‖ ≤ t) :
    let σ := gibbsState β H
    let τ := productOfMarginals ρ A Aᶜ
    quantumRelativeEntropy ρ τ + quantumRelativeEntropy τ σ ≤
      quantumRelativeEntropy ρ σ + t * traceNorm (ρ - τ) := by
  have ht' := trace_productOfMarginals disjoint_compl_right (union_compl A) ht
  have hi := stateMutualInformation_add_relativeEntropy_eq disjoint_compl_right
    (union_compl A) hL hR hH he β hρ ht
  rw [stateMutualInformation_eq_quantumRelativeEntropy hρ A] at hi
  dsimp only
  rw [traceNorm_sub_comm]
  refine hi.trans_le (add_le_add le_rfl ((le_abs_self _).trans ?_))
  rw [abs_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hK (traceNorm_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_re_trace_mul_sub_le (ht'.trans ht.symm) K c)
    (abs_nonneg _)

/-- A joint nonlinear constraint off equilibrium. The two distances
measure the error of replacing the state by its product marginals
and the error of replacing that product by thermal equilibrium. -/
theorem vajda_productOfMarginals_add_le (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (c : ℝ) :
    let σ := gibbsState β H
    let τ := productOfMarginals ρ A Aᶜ
    Real.vajda (traceNorm (τ - ρ)) + Real.vajda (traceNorm (τ - σ)) ≤
      quantumRelativeEntropy ρ σ + |β| * ‖K - c • (1 : Op)‖ * traceNorm (τ - ρ) := by
  have hs := gibbsState_posDef β hH
  have ht' := trace_productOfMarginals disjoint_compl_right (union_compl A) ht
  have h₂ := vajda_le_quantumRelativeEntropy
    (productOfMarginals_posSemidef disjoint_compl_right (union_compl A) hρ)
    ht' hs.posSemidef (gibbsState_trace β hH) (hs.ker_le_any _)
  have hb := add_le_add (vajda_le_stateMutualInformation hρ ht A) h₂
  rw [stateMutualInformation_eq_quantumRelativeEntropy hρ A] at hb
  have hi := quantumRelativeEntropy_productOfMarginals_balance hL hR hH he β hρ ht
    (c := c) le_rfl
  dsimp only at hi
  rw [traceNorm_sub_comm] at hi
  exact hb.trans hi

end ManyBody
