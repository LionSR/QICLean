/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.FixedPoint.DirectSum.DirectSumBlockRetraction
public import QICLean.Analysis.Order.SchwarzIsomorphism
public import QICLean.Channel.Schwarz.TwoPositive
public import QICLean.Channel.Schwarz.AbstractMultiplicativeDomain
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt

/-!
# Density-weighted block matrices

Wolf's Theorem 6.14 describes the fixed points of a positive trace-preserving map as the matrices
`W (⨁ₖ σₖ ⊗ Xₖ) W†`, for an isometry `W` and density matrices `σₖ`. This file studies this
expression as a linear function of the family `X = (Xₖ)`: its products, its trace, and its trace
adjoint, which recovers `X` from the matrix.

## Main definitions and results

* `Matrix.densityBlockMap`: the map `X ↦ W (⨁ₖ σₖ ⊗ Xₖ) W†`.
* `Matrix.densityBlockAdjoint`: its trace adjoint.
* `Matrix.densityBlockMap_mul`, `Matrix.densityBlockAdjoint_densityBlockMap`.
* `Matrix.densityBlockAdjoint_schwarz`: a Schwarz map read in block coordinates.

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Theorem 6.14 and Equation (6.63), local
  source `Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1469--1494.
-/

@[expose] public section

open Matrix
open scoped Matrix Kronecker ComplexOrder MatrixOrder

noncomputable section

namespace Matrix

variable {n κ : Type*} [Fintype κ] [DecidableEq κ] {μ δ : κ → Type*}
  [∀ k, Fintype (μ k)] [∀ k, Fintype (δ k)]

/-- The matrix `W (⨁ₖ σₖ ⊗ Xₖ) W†` with density blocks `σₖ ⊗ Xₖ` in the coordinates given by
`W`, as a linear function of the family `X`. -/
def densityBlockMap (W : Matrix n ((k : κ) × (μ k × δ k)) ℂ) (σ : ∀ k, Matrix (μ k) (μ k) ℂ) :
    (∀ k, Matrix (δ k) (δ k) ℂ) →ₗ[ℂ] Matrix n n ℂ where
  toFun X := W * blockDiagonal' (fun k ↦ σ k ⊗ₖ X k) * Wᴴ
  map_add' X Y := by
    simp only [Pi.add_apply, kronecker_add]
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← blockDiagonal'_add]
    rfl
  map_smul' c X := by
    simp only [Pi.smul_apply, kronecker_smul, RingHom.id_apply]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← blockDiagonal'_smul]
    rfl

variable {W : Matrix n ((k : κ) × (μ k × δ k)) ℂ} {σ τ : ∀ k, Matrix (μ k) (μ k) ℂ}

theorem densityBlockMap_apply (X : ∀ k, Matrix (δ k) (δ k) ℂ) :
    densityBlockMap W σ X = W * blockDiagonal' (fun k ↦ σ k ⊗ₖ X k) * Wᴴ :=
  rfl

theorem densityBlockMap_conjTranspose (X : ∀ k, Matrix (δ k) (δ k) ℂ) :
    (densityBlockMap W σ X)ᴴ = densityBlockMap W (star σ) (star X) := by
  simp only [densityBlockMap_apply, conjTranspose_mul, conjTranspose_conjTranspose,
    blockDiagonal'_conjTranspose, conjTranspose_kronecker, Matrix.mul_assoc]
  rfl

theorem densityBlockMap_posSemidef [Finite n] (hσ : ∀ k, (σ k).PosSemidef)
    {X : ∀ k, Matrix (δ k) (δ k) ℂ} (hX : ∀ k, (X k).PosSemidef) :
    (densityBlockMap W σ X).PosSemidef := by
  classical
  exact (PosSemidef.blockDiagonal' _ fun k ↦ (hσ k).kronecker (hX k)).mul_mul_conjTranspose_same W

variable [Fintype n]

/-- The trace adjoint of `densityBlockMap W σ`: in the block coordinates it sends `B` to the partial
traces `tr₁ ((σₖ ⊗ 1) Bₖₖ)`. -/
def densityBlockAdjoint (W : Matrix n ((k : κ) × (μ k × δ k)) ℂ)
    (σ : ∀ k, Matrix (μ k) (μ k) ℂ) : Matrix n n ℂ →ₗ[ℂ] ∀ k, Matrix (δ k) (δ k) ℂ :=
  LinearMap.pi fun k ↦ traceAdjointMap
    (densityBlockMap W σ ∘ₗ LinearMap.single ℂ (fun k ↦ Matrix (δ k) (δ k) ℂ) k)

theorem sum_trace_densityBlockAdjoint_mul (B : Matrix n n ℂ) (X : ∀ k, Matrix (δ k) (δ k) ℂ) :
    ∑ k, (densityBlockAdjoint W σ B k * X k).trace = (B * densityBlockMap W σ X).trace := by
  simp only [densityBlockAdjoint, LinearMap.pi_apply, trace_traceAdjointMap_mul,
    LinearMap.comp_apply, LinearMap.coe_single]
  rw [← trace_sum, ← Finset.mul_sum, ← map_sum, Finset.univ_sum_single]

theorem densityBlockAdjoint_monotone (hσ : ∀ k, (σ k).PosSemidef) :
    Monotone (densityBlockAdjoint W σ) := by
  intro A B hAB k
  rw [Matrix.le_iff, ← Pi.sub_apply, ← map_sub]
  have hpos : IsPositiveMap
      (densityBlockMap W σ ∘ₗ LinearMap.single ℂ (fun k ↦ Matrix (δ k) (δ k) ℂ) k) := by
    intro X hX
    refine densityBlockMap_posSemidef hσ fun j ↦ ?_
    obtain rfl | hj := eq_or_ne j k
    · simpa using hX
    · simpa [Pi.single_eq_of_ne hj] using PosSemidef.zero
  exact hpos.traceAdjointMap _ (Matrix.le_iff.1 hAB)

variable [∀ k, DecidableEq (μ k)] [∀ k, DecidableEq (δ k)]

theorem densityBlockMap_mul (hW : Wᴴ * W = 1) (X Y : ∀ k, Matrix (δ k) (δ k) ℂ) :
    densityBlockMap W σ X * densityBlockMap W τ Y = densityBlockMap W (σ * τ) (X * Y) := by
  simp only [densityBlockMap_apply, Pi.mul_apply, mul_kronecker_mul]
  rw [blockDiagonal'_mul, Matrix.mul_assoc _ Wᴴ, ← Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc Wᴴ, hW,
    Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem trace_densityBlockMap (hW : Wᴴ * W = 1) (X : ∀ k, Matrix (δ k) (δ k) ℂ) :
    (densityBlockMap W σ X).trace = ∑ k, (σ k).trace * (X k).trace := by
  rw [densityBlockMap_apply, trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul,
    trace_blockDiagonal']
  simp only [trace_kronecker]

theorem densityBlockAdjoint_densityBlockMap (hW : Wᴴ * W = 1)
    (hστ : ∀ k, (τ k * σ k).trace = 1) (X : ∀ k, Matrix (δ k) (δ k) ℂ) :
    densityBlockAdjoint W σ (densityBlockMap W τ X) = X :=
  eq_of_sum_trace_mul_eq fun Y ↦ by
    simp only [sum_trace_densityBlockAdjoint_mul, densityBlockMap_mul hW, trace_densityBlockMap hW,
      Pi.mul_apply, hστ, one_mul]

theorem densityBlockAdjoint_mul_densityBlockMap (hW : Wᴴ * W = 1) (B : Matrix n n ℂ)
    (Y : ∀ k, Matrix (δ k) (δ k) ℂ) :
    densityBlockAdjoint W σ (B * densityBlockMap W 1 Y) = densityBlockAdjoint W σ B * Y :=
  eq_of_sum_trace_mul_eq fun X ↦ by
    simp only [Pi.mul_apply, Matrix.mul_assoc]
    rw [sum_trace_densityBlockAdjoint_mul, Matrix.mul_assoc, densityBlockMap_mul hW, one_mul]
    exact (sum_trace_densityBlockAdjoint_mul B (Y * X)).symm

/-- A positive Schwarz map `Θ`, read in block coordinates, satisfies the Schwarz inequality. -/
theorem densityBlockAdjoint_schwarz (hW : Wᴴ * W = 1) (hσ : ∀ k, (σ k).PosSemidef)
    (hσ₁ : ∀ k, (σ k).trace = 1) {Θ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hΘ : IsPositiveMap Θ)
    (hS : IsSchwarzMap Θ) (Y : ∀ k, Matrix (δ k) (δ k) ℂ) :
    star (densityBlockAdjoint W σ (Θ (densityBlockMap W 1 Y))) *
        densityBlockAdjoint W σ (Θ (densityBlockMap W 1 Y)) ≤
      densityBlockAdjoint W σ (Θ (densityBlockMap W 1 (star Y * Y))) := by
  classical
  have hmono := densityBlockAdjoint_monotone (W := W) hσ
  have hstar (B : Matrix n n ℂ) : densityBlockAdjoint W σ (star B) = _ :=
    LinearMap.map_star_of_monotone hmono B
  set Φ := densityBlockAdjoint W σ
  set A := Θ (densityBlockMap W 1 Y)
  have h₁ : Aᴴ * A ≤ Θ (densityBlockMap W 1 (star Y * Y)) := by
    have h := hS (densityBlockMap W 1 Y)
    rw [IsPositiveMap.map_conjTranspose hΘ, densityBlockMap_conjTranspose, densityBlockMap_mul hW,
      star_one, one_mul] at h
    exact Matrix.le_iff.2 h
  refine le_trans ?_ (hmono h₁)
  -- `0 ≤ Φ (C† C)` for `C = A - Φ(A)` embedded as `1 ⊗ Φ(A)`.
  have h₂ := hmono (star_mul_self_nonneg (A - densityBlockMap W 1 (Φ A)))
  have hΦ (Z) : Φ (densityBlockMap W 1 Z) = Z :=
    densityBlockAdjoint_densityBlockMap hW (fun k ↦ by simpa using hσ₁ k) Z
  have hr (B Z) : Φ (B * densityBlockMap W 1 Z) = Φ B * Z :=
    densityBlockAdjoint_mul_densityBlockMap hW B Z
  have hl : Φ (star (densityBlockMap W 1 (Φ A)) * A) = star (Φ A) * Φ A := by
    rw [← star_star A, ← star_mul, hstar, star_star, hr, hstar, star_mul, star_star]
  rw [map_zero, star_sub, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, hr, hr, hl, hstar,
    hstar, hΦ, sub_self, sub_zero, sub_nonneg] at h₂
  exact h₂

end Matrix
