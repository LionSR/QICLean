/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.TensorMap
public import QICLean.Algebra.Hermitian.HermitianDilation
public import QICLean.Analysis.Norm.SchattenNorm
import QICLean.Algebra.Matrix.MatrixReindex
import QICLean.Analysis.TraceNorm.OffDiagonalHermitianDouble
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# Density tests for amplified adjoint-preserving maps

To test a bound on an arbitrary amplified input, put that input and its
adjoint into two off-diagonal flag blocks, doubling the reference dimension.
The Hermitian double intertwines with amplification for adjoint-preserving
maps, and the same factor of two appears in the input and output trace norms.
Normalizing the positive and negative spectral parts then reduces the bound
to density tests on the doubled reference.

This is the off-diagonal argument of Watrous, *The Theory of Quantum
Information*, Lemma 3.50 and Theorem 3.51. We prove equivalence of uniform
bounds over all finite reference dimensions. Stabilization at the input
dimension is a separate step.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

noncomputable section

namespace Matrix

variable {a b r s : Type*}

/-- Reindex the Hermitian double so its two flag blocks double the reference
rather than the physical system. -/
def referenceHermitianDouble (X : Matrix (a × r) (a × r) ℂ) :
    Matrix (a × (r ⊕ r)) (a × (r ⊕ r)) ℂ :=
  reindex (Equiv.prodSumDistrib a r r).symm (Equiv.prodSumDistrib a r r).symm
    X.hermitianDilation

/-- Doubling only the reference preserves Hermiticity of the off-diagonal construction. -/
theorem isHermitian_referenceHermitianDouble (X : Matrix (a × r) (a × r) ℂ) :
    X.referenceHermitianDouble.IsHermitian :=
  (isHermitian_hermitianDilation X).reindex (Equiv.prodSumDistrib a r r).symm

/-- The factor-of-two identity persists in system-reference coordinates. -/
theorem traceNorm_referenceHermitianDouble
    [Fintype a] [Fintype r] [DecidableEq a] [DecidableEq r]
    (X : Matrix (a × r) (a × r) ℂ) :
    traceNorm X.referenceHermitianDouble = 2 * traceNorm X := by
  rw [referenceHermitianDouble, traceNorm_reindex, traceNorm_hermitianDilation]

/-- Changing only the reference labels commutes with the amplified linear map. -/
theorem tensorMapId_reference_reindex
    (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (e : r ≃ s)
    (X : Matrix (a × r) (a × r) ℂ) :
    tensorMapId T (reindex ((Equiv.refl a).prodCongr e) ((Equiv.refl a).prodCongr e) X) =
      reindex ((Equiv.refl b).prodCongr e) ((Equiv.refl b).prodCongr e) (tensorMapId T X) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  rfl

/-- Amplifying an adjoint-preserving map preserves adjoints. -/
theorem tensorMapId_conjTranspose_of_preserves_adjoint
    (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hT : ∀ A, T Aᴴ = (T A)ᴴ) (X : Matrix (a × r) (a × r) ℂ) :
    tensorMapId T Xᴴ = (tensorMapId T X)ᴴ := by
  ext ⟨i, u⟩ ⟨j, v⟩
  rw [tensorMapId_apply, bipartiteSlice_conjTranspose, hT]
  rfl

/-- Amplifying an adjoint-preserving map commutes with off-diagonal
Hermitization on a doubled reference. -/
theorem tensorMapId_referenceHermitianDouble
    (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hT : ∀ A, T Aᴴ = (T A)ᴴ) (X : Matrix (a × r) (a × r) ℂ) :
    tensorMapId T X.referenceHermitianDouble = (tensorMapId T X).referenceHermitianDouble := by
  have hd₁ (u v : r) :
      bipartiteSlice X.referenceHermitianDouble (Sum.inl u) (Sum.inl v) = 0 := rfl
  have hd₂ (u v : r) :
      bipartiteSlice X.referenceHermitianDouble (Sum.inr u) (Sum.inr v) = 0 := rfl
  have ho₁ (u v : r) :
      bipartiteSlice X.referenceHermitianDouble (Sum.inl u) (Sum.inr v) =
        bipartiteSlice X u v := rfl
  have ho₂ (u v : r) :
      bipartiteSlice X.referenceHermitianDouble (Sum.inr u) (Sum.inl v) =
        (bipartiteSlice X v u)ᴴ := rfl
  ext ⟨i, u⟩ ⟨j, v⟩
  cases u <;> cases v
  · rw [tensorMapId_apply, hd₁, map_zero]
    rfl
  · rw [tensorMapId_apply, ho₁]
    rfl
  · rw [tensorMapId_apply, ho₂, hT]
    rfl
  · rw [tensorMapId_apply, hd₂, map_zero]
    rfl

variable [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- The bound on density inputs with a doubled reference controls arbitrary
inputs on the original reference, after scaling by the input trace norm. -/
theorem tensorMapId_bound_of_doubleReference_density_bound [Fintype r] [DecidableEq r]
    (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (hT : ∀ A, T Aᴴ = (T A)ᴴ) {c : ℝ}
    (h : ∀ Y : Matrix (a × (r ⊕ r)) (a × (r ⊕ r)) ℂ, Y.PosSemidef → Y.trace = 1 →
      traceNorm (tensorMapId T Y) ≤ c)
    (X : Matrix (a × r) (a × r) ℂ) :
    traceNorm (tensorMapId T X) ≤ c * traceNorm X := by
  have hk := traceNorm_map_le_mul_of_density_bound_isHermitian (tensorMapIdLM T)
    h (isHermitian_referenceHermitianDouble X)
  rw [tensorMapIdLM_apply, tensorMapId_referenceHermitianDouble T hT,
    traceNorm_referenceHermitianDouble, traceNorm_referenceHermitianDouble]
    at hk
  linarith

/-- Over all finite reference dimensions, testing density inputs gives the
same bound as testing every input matrix with trace-norm scaling. The
doubled reference used in the proof is reindexed as a finite ordinal. -/
theorem tensorMapId_bound_iff_allReference_density
    (T : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (hT : ∀ A, T Aᴴ = (T A)ᴴ) (c : ℝ) :
    (∀ (d : ℕ) (X : Matrix (a × Fin d) (a × Fin d) ℂ),
      traceNorm (tensorMapId T X) ≤ c * traceNorm X) ↔
    (∀ (d : ℕ) (Y : Matrix (a × Fin d) (a × Fin d) ℂ), Y.PosSemidef → Y.trace = 1 →
      traceNorm (tensorMapId T Y) ≤ c) := by
  constructor
  · intro h d Y hY ht
    simpa only [traceNorm_eq_re_trace_of_posSemidef hY, ht, Complex.one_re, mul_one]
      using h d Y
  · intro h d X
    apply tensorMapId_bound_of_doubleReference_density_bound T hT _ X
    intro Y hY ht
    let e : Fin d ⊕ Fin d ≃ Fin (d + d) := finSumFinEquiv
    let ea := (Equiv.refl a).prodCongr e
    let eb := (Equiv.refl b).prodCongr e
    have hY' : (reindex ea ea Y).PosSemidef := hY.submatrix ea.symm
    have ht' : (reindex ea ea Y).trace = 1 := by rwa [trace_reindex]
    have hb := h (d + d) (reindex ea ea Y) hY' ht'
    rw [tensorMapId_reference_reindex, traceNorm_reindex] at hb
    exact hb

end Matrix
