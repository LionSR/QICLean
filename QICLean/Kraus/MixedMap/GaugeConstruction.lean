/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Order.ComplexPhasePositivity
public import QICLean.Algebra.Matrix.MatrixKernelRigidity
public import QICLean.Channel.Schwarz.Basic
public import QICLean.Kraus.Injectivity
public import QICLean.Kraus.MixedMap.Gap
public import QICLean.Kraus.MixedMap.GaugeRigidity
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Gauge construction for transfer-operator gap rigidity

For tensors $A$ and $B$, a mixed-transfer eigenvector with $|\lambda|=1$
can be transported through left-canonical gauges.  After embedding the
transported matrix into a block Kraus map, equality in the weighted
Kadison--Schwarz inequality gives intertwining relations between the
gauged Kraus operators.  This is the common argument in Wolf Theorem 6.6
(peripheral spectrum of irreducible Schwarz maps) and PerezGarcia2007
Lemma 5 (strict mixed-transfer-operator gap for distinct MPS blocks).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Operator MatrixOrder ComplexOrder BigOperators

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace

namespace Kraus

variable {ι : Type*} [Fintype ι] {D D₁ D₂ : ℕ}

omit [Fintype ι] in
/-- If `ker X` is invariant under all generators `(B k)ᴴ` and `B` is injective, then `ker X`
is invariant under every matrix of the source dimension. -/
theorem ker_all_of_inj {D₁ D₂ : ℕ}
    (B : ι → Matrix (Fin D₂) (Fin D₂) ℂ) (hB : IsInjective B)
    (X : Matrix (Fin D₁) (Fin D₂) ℂ)
    (h : ∀ k : ι, ∀ v, X *ᵥ v = 0 → X *ᵥ ((B k)ᴴ *ᵥ v) = 0) :
    ∀ (M : Matrix (Fin D₂) (Fin D₂) ℂ) (v : Fin D₂ → ℂ),
      X *ᵥ v = 0 → X *ᵥ (M *ᵥ v) = 0 :=
  Matrix.ker_all_of_span_eq_top B hB.span_eq_top X h

omit [Fintype ι] in
/-- Conjugation by an invertible matrix preserves injectivity (spanning). -/
theorem isInjective_conjugate {D : ℕ}
    (T : ι → Matrix (Fin D) (Fin D) ℂ) (hT : IsInjective T)
    (S : Matrix (Fin D) (Fin D) ℂ) (hS : S.det ≠ 0) :
    IsInjective (gaugeFamily S T) :=
  Matrix.span_range_gauge_eq_top T hT.span_eq_top S hS

omit [Fintype ι] in
/-- If a nonzero matrix `X` satisfies `X * (B k)ᴴ = μ • ((A k)ᴴ * X)` for an injective family `B`,
then `X` has trivial kernel, so the source dimension is at most the target dimension. -/
theorem dim_le_of_gauged_intertwining [NeZero D₂]
    (A : ι → Matrix (Fin D₁) (Fin D₁) ℂ)
    (B : ι → Matrix (Fin D₂) (Fin D₂) ℂ)
    (X : Matrix (Fin D₁) (Fin D₂) ℂ) (μ : ℂ)
    (hB : IsInjective B) (hX : X ≠ 0)
    (hInter : ∀ k : ι, X * (B k)ᴴ = μ • ((A k)ᴴ * X)) :
    D₂ ≤ D₁ := by
  have hker (k : ι) (v : Fin D₂ → ℂ) (hv : X *ᵥ v = 0) : X *ᵥ ((B k)ᴴ *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, hInter k, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      hv, Matrix.mulVec_zero, smul_zero]
  have hinj : Function.Injective X.mulVecLin :=
    (injective_iff_map_eq_zero _).2 (Matrix.injective_of_ker_all X hX (ker_all_of_inj B hB X hker))
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

omit [Fintype ι] in
/-- Generic rectangular dimension comparison: the two intertwining relations force equality of
dimensions once both gauged tensor families are injective. -/
theorem dim_eq_of_gauged_intertwining [NeZero D₁] [NeZero D₂]
    (A : ι → Matrix (Fin D₁) (Fin D₁) ℂ)
    (B : ι → Matrix (Fin D₂) (Fin D₂) ℂ)
    (X : Matrix (Fin D₁) (Fin D₂) ℂ) (μ : ℂ)
    (hA : IsInjective A) (hB : IsInjective B)
    (hX : X ≠ 0)
    (hInter1 : ∀ k : ι, X * (B k)ᴴ = μ • ((A k)ᴴ * X))
    (hInter2 : ∀ k : ι, A k * X = μ • X * B k) :
    D₁ = D₂ := by
  refine le_antisymm (dim_le_of_gauged_intertwining B A Xᴴ (star μ) hA
    (Matrix.conjTranspose_eq_zero.not.2 hX) fun k ↦ ?_)
      (dim_le_of_gauged_intertwining A B X μ hB hX hInter1)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul] using congrArg Matrix.conjTranspose (hInter2 k)

end Kraus
