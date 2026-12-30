/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundPatch
public import QICLean.Analysis.Exponential.VectorVariance
import QICLean.Analysis.Exponential.AlmostInvariantProjection
import QICLean.Analysis.Projection.MatrixStarProjection
import QICLean.Analysis.Projection.ProjectionAngle
import QICLean.Spectral.Projection.ProjectionBounds

/-!
# Consequences of matching a prescribed sector action

A single residual with the original compression as target controls
both the change of the compression and escape from the sector. For
a Hermitian observable it controls the commutator with the projection
with constant one. For a line its square controls the variance.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {P A Q : Matrix n n ℂ}
  {Ω : EuclideanSpace ℂ n} {e : ℝ}
local notation "M" => Matrix n n ℂ

theorem norm_block_le_sectorResidual (hP : IsStarProjection P) (A Q : M) :
    ‖(1 - P) * A * P‖ ≤ ‖A * P - P * Q * P‖ := by
  refine le_trans ?_ (norm_projection_mul_le _ hP.one_sub)
  rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, hP.one_sub_mul_self, zero_mul,
    zero_mul, sub_zero]

theorem norm_compression_sub_le_sectorResidual (hP : IsStarProjection P) (A Q : M) :
    ‖P * A * P - P * Q * P‖ ≤ ‖A * P - P * Q * P‖ := by
  refine le_trans ?_ (norm_projection_mul_le _ hP)
  rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, hP.isIdempotentElem.eq]

theorem norm_commutator_le_sectorResidual (hP : IsStarProjection P)
    (hA : A.IsHermitian) (Q : M) : ‖A * P - P * A‖ ≤ ‖A * P - P * Q * P‖ := by
  rw [norm_commutator_projection_eq_of_isHermitian hP hA]
  exact norm_block_le_sectorResidual hP A Q

/-- The comparison observable may act arbitrarily off the selected line. -/
theorem vectorVariance_le_of_sectorResidual (hΩ : ‖Ω‖ = 1)
    (h : let R := vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))
         ‖A * R - R * Q * R‖ ≤ e) :
    vectorVariance Ω A ≤ e ^ 2 := by
  rw [vectorVariance_eq_norm_block hΩ]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_block_le_sectorResidual
    (isStarProjection_vecMulVec_of_norm_eq_one hΩ) A Q).trans h) 2

end Matrix

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {H A Q : Matrix n n ℂ}
  {Ω : EuclideanSpace ℂ n} {e E : ℝ}

/-- A residual estimate for the spectral projection specializes to a
variance estimate when the eigenspace is one dimensional. -/
theorem vectorVariance_le_of_ground_residual (hH : H.IsHermitian)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace H E = Submodule.span ℂ {Ω})
    (h : let P := kernelProjection (H - (E : ℂ) • 1)
         ‖A * P - P * Q * P‖ ≤ e) :
    vectorVariance Ω A ≤ e ^ 2 := by
  rw [kernelProjection_eq_vecMulVec_of_groundSpace_eq_span hH hΩ hline] at h
  exact vectorVariance_le_of_sectorResidual hΩ h

end ManyBody
