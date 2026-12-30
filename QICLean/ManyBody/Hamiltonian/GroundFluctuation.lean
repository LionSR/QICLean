/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.ExcitationGap
public import QICLean.Analysis.TraceInequality.FalkBruch
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Spectral.Projection.ProjectionBounds
import QICLean.Spectral.Projection.KernelProjection
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Excitation sum rules in operator norm

The ground compression of the double commutator is the sum of the two
excitation energies. Its norm controls the squared size of the transition
block, even at arbitrary ground rank. A conserved charge in a subregion
therefore need only pay for the terms crossing its boundary.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {H A : Matrix n n ℂ} {E δ : ℝ}
local notation "M" => Matrix n n ℂ
local notation "P" => kernelProjection (H - (E : ℂ) • 1)

/-- The first moment of the positive and negative excitation spectra.
The identity does not require the reference energy to minimize `H`. -/
theorem ground_doubleCommutator (hH : H.IsHermitian) (E : ℝ) (A : M) :
    let R := H - (E : ℂ) • 1
    let G := kernelProjection R
    G * doubleCommutator H A * G =
      (A * G)ᴴ * R * (A * G) + (Aᴴ * G)ᴴ * R * (Aᴴ * G) := by
  intro R G
  have hR := hH.sub_smul_one (Complex.conj_ofReal E)
  have hG : Gᴴ = G := (isStarProjection_kernelProjection R).isSelfAdjoint
  have hL : G * R = 0 := kernelProjection_mul_self hR
  have hK : R * G = 0 := mul_kernelProjection_self hR
  have hc : H * A - A * H = R * A - A * R := by
    unfold R
    rw [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul,
      sub_sub_sub_cancel_right]
  simp only [doubleCommutator, hc, conjTranspose_mul, hG, conjTranspose_conjTranspose,
    mul_sub, sub_mul, ← Matrix.mul_assoc, hL, zero_mul]
  rw [mul_assoc _ R G, hK, mul_zero, sub_zero, zero_sub, sub_neg_eq_add]

/-- Operator form of the excitation estimate. In a degenerate ground space
the subtracted second moment is that of the **compressed** observable. -/
theorem IsGapped.ground_fluctuation_le (h : IsGapped H E δ)
    (hH : H.IsHermitian) (hA : A.IsHermitian) :
    (2 * δ) • (P * (A * A - A * P * A) * P) ≤ P * doubleCommutator H A * P := by
  rw [ground_doubleCommutator hH E, hA.eq, ← two_smul ℝ, mul_smul]
  refine smul_le_smul_of_nonneg_left ?_ zero_le_two
  have he : P * (A * A - A * P * A) * P = (A * P)ᴴ * (1 - P) * (A * P) := by
    have hp : (P)ᴴ = P := (isStarProjection_kernelProjection _).isSelfAdjoint
    simp only [conjTranspose_mul, hp, hA.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  rw [he, ← Matrix.smul_mul, ← Matrix.mul_smul]
  exact star_left_conjugate_le_conjugate (h.smul_one_sub_kernel_le hH) _

/-- Sum rule for any positive mixture on the ground space, without a
normalization condition. The left hand side measures the part of the
variance coming from transitions out of this space. -/
theorem IsGapped.trace_ground_fluctuation_le (h : IsGapped H E δ)
    (hH : H.IsHermitian) (hA : A.IsHermitian) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hs : ρ * P = ρ) :
    2 * δ * ((ρ * (A * A)).trace.re - (ρ * (A * P * A)).trace.re) ≤
      (ρ * doubleCommutator H A).trace.re := by
  have hp : P * ρ = ρ := by
    have hh := congrArg Matrix.conjTranspose hs
    rwa [conjTranspose_mul, show (P)ᴴ = P from
      (isStarProjection_kernelProjection _).isSelfAdjoint, hρ.isHermitian.eq] at hh
  have tr (B : M) : (ρ * (P * B * P)).trace = (ρ * B).trace := by
    rw [← mul_assoc, ← mul_assoc, hs, trace_mul_comm, ← mul_assoc, hp]
  have ht := (Complex.nonneg_iff.mp (hρ.trace_mul_nonneg
    (Matrix.le_iff.mp (h.ground_fluctuation_le hH hA)))).1
  rw [mul_sub, Matrix.mul_smul, trace_sub, tr, trace_smul, tr, mul_sub, trace_sub,
    Complex.sub_re, Complex.smul_re, Complex.sub_re, smul_eq_mul, sub_nonneg] at ht
  exact ht

/-- Energy-weighted fluctuations bound the norm of an arbitrary transition
out of the ground space. -/
theorem IsGapped.norm_ground_transition_sq_le (h : IsGapped H E δ)
    (hH : H.IsHermitian) (hδ : 0 ≤ δ) (A : M) :
    δ * ‖(1 - P) * A * P‖ ^ 2 ≤ ‖P * doubleCommutator H A * P‖ := by
  rw [ground_doubleCommutator hH E, Matrix.mul_assoc (1 - P)]
  refine (h.norm_excitation_sq_le hH hδ _).trans ?_
  have hp := h.posSemidef_sub_ground hH hδ
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (le_add_of_nonneg_right (hp.conjTranspose_mul_mul_same _).nonneg)
    (hp.conjTranspose_mul_mul_same _).nonneg

/-- **The ground-state sum rule for a Hermitian observable.** Both
orientations contribute the same energy and give the factor two. -/
theorem IsGapped.two_mul_norm_ground_transition_sq_le (h : IsGapped H E δ)
    (hH : H.IsHermitian) (hδ : 0 ≤ δ) (hA : A.IsHermitian) :
    2 * δ * ‖(1 - P) * A * P‖ ^ 2 ≤ ‖P * doubleCommutator H A * P‖ := by
  rw [ground_doubleCommutator hH E, hA.eq, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg
    zero_le_two, mul_assoc, Matrix.mul_assoc (1 - P)]
  exact mul_le_mul_of_nonneg_left (h.norm_excitation_sq_le hH hδ _) zero_le_two

/-- Uniform fluctuation bound with no prefactor from the ground dimension. -/
theorem IsGapped.norm_ground_transition_sq_le_doubleCommutator (h : IsGapped H E δ)
    (hH : H.IsHermitian) (hδ : 0 ≤ δ) (hA : A.IsHermitian) :
    2 * δ * ‖(1 - P) * A * P‖ ^ 2 ≤ ‖doubleCommutator H A‖ := by
  have hp := isStarProjection_kernelProjection (H - (E : ℂ) • (1 : M))
  exact (h.two_mul_norm_ground_transition_sq_le hH hδ hA).trans
    ((norm_mul_projection_le _ hp).trans (norm_projection_mul_le _ hp))

/-- First-order alternative in terms of the norm of the current. -/
theorem IsGapped.norm_ground_transition_le_commutator (h : IsGapped H E δ)
    (hH : H.IsHermitian) (A : M) :
    δ * ‖(1 - P) * A * P‖ ≤ ‖H * A - A * H‖ := by
  have hb := h.norm_excitation_le_residual hH E (A * P)
  have hp := mul_kernelProjection_self (hH.sub_smul_one (Complex.conj_ofReal E))
  rw [sub_mul, Matrix.smul_mul, one_mul, sub_eq_zero] at hp
  rw [sub_self, add_zero, sub_mul H, Matrix.smul_mul, one_mul, ← Matrix.mul_assoc H A] at hb
  rw [Matrix.mul_assoc (1 - P)]
  refine hb.trans ?_
  refine le_trans ?_ (norm_mul_projection_le (H * A - A * H)
    (isStarProjection_kernelProjection (H - (E : ℂ) • 1)))
  rw [sub_mul, Matrix.mul_assoc A H, hp, Matrix.mul_smul]

end ManyBody
