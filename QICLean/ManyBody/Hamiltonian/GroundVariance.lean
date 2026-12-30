/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundFluctuation
public import QICLean.Analysis.Exponential.VectorVariance
import QICLean.Analysis.Exponential.AlmostInvariantProjection
import QICLean.ManyBody.Hamiltonian.GroundPatch
import QICLean.Spectral.Projection.KernelProjection
import QICLean.Analysis.Order.DensityMatrix

/-!
# Ground-state variance from the excitation sum rule

In rank one the whole variance comes from the excited block. Its cost can
be measured in the ground vector itself, before any operator-norm bound.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder

namespace ManyBody.IsGapped

variable {n : Type*} [Fintype n] [DecidableEq n] {H A : Matrix n n ℂ} {E δ : ℝ}
  {Ω : EuclideanSpace ℂ n}
local notation "P" => kernelProjection (H - (E : ℂ) • 1)

/-- A unique ground vector has variance bounded by the mean double
commutator divided by twice the gap. -/
theorem variance_le_mean_doubleCommutator (h : IsGapped H E δ)
    (hH : H.IsHermitian) (hδ : 0 ≤ δ) (hA : A.IsHermitian)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace H E = Submodule.span ℂ {Ω}) :
    2 * δ * vectorVariance Ω A ≤
      (⟪Ω, toEuclideanCLM (𝕜 := ℂ) (doubleCommutator H A) Ω⟫_ℂ).re := by
  have he := kernelProjection_eq_vecMulVec_of_groundSpace_eq_span hH hΩ hline
  rw [vectorVariance_eq_norm_block hΩ, ← trace_vecMulVec_star_mul, ← he]
  refine (h.two_mul_norm_ground_transition_sq_le hH hδ hA).trans ?_
  have hp : (P * doubleCommutator H A * P).PosSemidef := by
    rw [ground_doubleCommutator hH E]
    exact ((h.posSemidef_sub_ground hH hδ).conjTranspose_mul_mul_same _).add
      ((h.posSemidef_sub_ground hH hδ).conjTranspose_mul_mul_same _)
  refine hp.l2_opNorm_le_trace_re.trans_eq ?_
  rw [trace_mul_comm, ← mul_assoc, (isStarProjection_kernelProjection _).isIdempotentElem.eq]

/-- Operator-norm version for local estimates. -/
theorem variance_le_doubleCommutator (h : IsGapped H E δ)
    (hH : H.IsHermitian) (hδ : 0 ≤ δ) (hA : A.IsHermitian)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace H E = Submodule.span ℂ {Ω}) :
    2 * δ * vectorVariance Ω A ≤ ‖doubleCommutator H A‖ := by
  rw [vectorVariance_eq_norm_block hΩ,
    ← kernelProjection_eq_vecMulVec_of_groundSpace_eq_span hH hΩ hline]
  exact h.norm_ground_transition_sq_le_doubleCommutator hH hδ hA

end ManyBody.IsGapped
