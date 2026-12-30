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
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Analysis.Exponential.TransportFluctuations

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

/-- A normal matrix and its adjoint have the same fluctuations in any
unit vector. In particular this applies to complex Fourier modes. -/
theorem _root_.Matrix.vectorVariance_conjTranspose_of_normal (hΩ : ‖Ω‖ = 1)
    (hA : Commute A Aᴴ) : vectorVariance Ω Aᴴ = vectorVariance Ω A := by
  have he : ‖toEuclideanCLM (𝕜 := ℂ) Aᴴ Ω‖ = ‖toEuclideanCLM (𝕜 := ℂ) A Ω‖ :=
    norm_toEuclideanLin_apply_eq_of_conjTranspose_mul_eq (A := Aᴴ) (B := A)
      (by rw [conjTranspose_conjTranspose, hA.eq]) Ω
  have ha := norm_apply_sub_smul_sq hΩ A 0
  have hb := norm_apply_sub_smul_sq hΩ Aᴴ 0
  rw [zero_smul, sub_zero, sub_zero] at ha hb
  rw [he, ← inner_toEuclideanCLM_left, norm_inner_symm] at hb
  linarith

/-- The two spectral weights are controlled jointly even if the observable
is not normal. -/
theorem variance_add_adjoint_le_mean (h : IsGapped H E δ)
    (hH : H.IsHermitian) (hδ : 0 ≤ δ) (A : Matrix n n ℂ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace H E = Submodule.span ℂ {Ω}) :
    δ * (vectorVariance Ω A + vectorVariance Ω Aᴴ) ≤
      (⟪Ω, toEuclideanCLM (𝕜 := ℂ) (doubleCommutator H A) Ω⟫_ℂ).re := by
  have he := kernelProjection_eq_vecMulVec_of_groundSpace_eq_span hH hΩ hline
  have hf (B : Matrix n n ℂ) : δ * vectorVariance Ω B ≤
      ((B * P)ᴴ * (H - (E : ℂ) • 1) * (B * P)).trace.re := by
    rw [vectorVariance_eq_norm_block hΩ, ← he, Matrix.mul_assoc (1 - P)]
    exact (h.norm_excitation_sq_le hH hδ _).trans
      ((h.posSemidef_sub_ground hH hδ).conjTranspose_mul_mul_same _).l2_opNorm_le_trace_re
  have ht (B : Matrix n n ℂ) : (P * B * P).trace = (P * B).trace := by
    rw [trace_mul_comm, ← mul_assoc, (isStarProjection_kernelProjection _).isIdempotentElem.eq]
  rw [← trace_vecMulVec_star_mul, ← he, ← ht, ground_doubleCommutator hH E,
    trace_add, Complex.add_re, mul_add]
  exact add_le_add (hf _) (hf _)

/-- The full factor two persists for any normal mode. -/
theorem variance_le_mean_of_normal (h : IsGapped H E δ)
    (hH : H.IsHermitian) (hδ : 0 ≤ δ) (hA : Commute A Aᴴ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace H E = Submodule.span ℂ {Ω}) :
    2 * δ * vectorVariance Ω A ≤
      (⟪Ω, toEuclideanCLM (𝕜 := ℂ) (doubleCommutator H A) Ω⟫_ℂ).re := by
  have he := h.variance_add_adjoint_le_mean hH hδ A hΩ hline
  rw [vectorVariance_conjTranspose_of_normal hΩ hA, ← two_mul, mul_left_comm] at he
  rwa [mul_assoc]

/-- Norm bound for a normal mode. -/
theorem variance_le_of_normal (h : IsGapped H E δ)
    (hH : H.IsHermitian) (hδ : 0 ≤ δ) (hA : Commute A Aᴴ)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace H E = Submodule.span ℂ {Ω}) :
    2 * δ * vectorVariance Ω A ≤ ‖doubleCommutator H A‖ :=
  (h.variance_le_mean_of_normal hH hδ hA hΩ hline).trans
    ((Complex.re_le_norm _).trans (norm_inner_le_of_unit hΩ _))

/-- A unique ground vector has variance bounded by the mean double
commutator divided by twice the gap. -/
theorem variance_le_mean_doubleCommutator (h : IsGapped H E δ)
    (hH : H.IsHermitian) (hδ : 0 ≤ δ) (hA : A.IsHermitian)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace H E = Submodule.span ℂ {Ω}) :
    2 * δ * vectorVariance Ω A ≤
      (⟪Ω, toEuclideanCLM (𝕜 := ℂ) (doubleCommutator H A) Ω⟫_ℂ).re := by
  exact h.variance_le_mean_of_normal hH hδ (by rw [hA.eq]) hΩ hline

/-- Operator-norm version for local estimates. -/
theorem variance_le_doubleCommutator (h : IsGapped H E δ)
    (hH : H.IsHermitian) (hδ : 0 ≤ δ) (hA : A.IsHermitian)
    (hΩ : ‖Ω‖ = 1) (hline : groundSpace H E = Submodule.span ℂ {Ω}) :
    2 * δ * vectorVariance Ω A ≤ ‖doubleCommutator H A‖ := by
  rw [vectorVariance_eq_norm_block hΩ,
    ← kernelProjection_eq_vecMulVec_of_groundSpace_eq_span hH hΩ hline]
  exact h.norm_ground_transition_sq_le_doubleCommutator hH hδ hA

end ManyBody.IsGapped
