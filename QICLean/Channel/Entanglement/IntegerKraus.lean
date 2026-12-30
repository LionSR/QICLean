/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.WeightedKraus
public import QICLean.Channel.KrausMap.ParallelMaps

/-!
# Calculating rectangular Kraus products over the integers

Cast once, after taking tensor products, adjoints and local filters.
This lets a kernel check use only the original integer entries.
-/

@[expose] public section

open Matrix
open scoped Matrix Kronecker

namespace Kraus

variable {α β γ δ ι κ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [Fintype ι] [Fintype κ]

omit [Fintype β] [Fintype δ] in
/-- Both transpose symmetries are preserved by parallel composition. -/
theorem _root_.Matrix.IsIPTMap.tensorMapBothLM [Finite β]
    {S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} {T : Matrix γ γ ℂ →ₗ[ℂ] Matrix δ δ ℂ}
    (hs : IsIPTMap S) (ht : IsIPTMap T) : IsIPTMap (Matrix.tensorMapBothLM S T) := by
  refine ⟨hs.cp.tensorMapBothLM ht.cp, ?_, ?_⟩
  · have h : (Matrix.tensorMapBothLM S T).comp (transposeLinearMapComplex (α × γ)) =
        Matrix.tensorMapBothLM S T := by
      rw [tensorMapBothLM_comp_transpose,
        show S.comp (transposeLinearMapComplex α) = S from LinearMap.ext hs.input,
        show T.comp (transposeLinearMapComplex γ) = T from LinearMap.ext ht.input]
    exact LinearMap.congr_fun h
  · have h : (transposeLinearMapComplex (β × δ)).comp (Matrix.tensorMapBothLM S T) =
        Matrix.tensorMapBothLM S T := by
      apply eq_of_eq_on_kronecker
      intro A B
      rw [LinearMap.comp_apply, tensorMapBothLM_kronecker]
      change (S A)ᵀ ⊗ₖ (T B)ᵀ = _
      rw [hs.output, ht.output]
    exact LinearMap.congr_fun h

omit [Fintype α] [Fintype β] in
theorem _root_.Matrix.complexOfInt_transpose (A : Matrix β α ℤ) :
    complexOfInt Aᵀ = (complexOfInt A)ᴴ := by
  ext i j
  simp [complexOfInt]

omit [Fintype β] [Fintype γ] in
theorem _root_.Matrix.complexOfInt_mul (A : Matrix β α ℤ) (B : Matrix α γ ℤ) :
    complexOfInt (A * B) = complexOfInt A * complexOfInt B := Matrix.map_mul

omit [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] in
theorem _root_.Matrix.complexOfInt_kronecker (A : Matrix β α ℤ) (B : Matrix δ γ ℤ) :
    complexOfInt (A ⊗ₖ B) = complexOfInt A ⊗ₖ complexOfInt B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [complexOfInt]

/-- Applying integer filters multiplies every Kraus matrix on the corresponding sides. -/
theorem intMap_filter (K : ι → Matrix β α ℤ) (A : Matrix γ β ℤ) (B : Matrix α δ ℤ) :
    intMap (fun i => A * K i * B) = (singleKrausMap (complexOfInt A)).comp
      ((intMap K).comp (singleKrausMap (complexOfInt B))) := by
  apply LinearMap.ext
  intro X
  simp only [intMap, mapLM_apply, map_apply, LinearMap.comp_apply, Function.comp_apply,
    singleKrausMap_apply, complexOfInt_mul, conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_assoc]

/-- Postcomposing by a single filter preserves the Kraus indexing. -/
theorem intMap_left (K : ι → Matrix β α ℤ) (A : Matrix γ β ℤ) :
    intMap (fun i => A * K i) = (singleKrausMap (complexOfInt A)).comp (intMap K) := by
  apply LinearMap.ext
  intro X
  simp only [intMap, mapLM_apply, map_apply, LinearMap.comp_apply, Function.comp_apply,
    singleKrausMap_apply, complexOfInt_mul, conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_assoc]

/-- The trace adjoint takes the transpose of each integer Kraus operator. -/
theorem traceAdjointMap_intMap (K : ι → Matrix β α ℤ) :
    traceAdjointMap (intMap K) = intMap (fun i => (K i)ᵀ) := by
  apply LinearMap.ext
  intro X
  refine Matrix.ext_iff_trace_mul_right.mpr fun Y => ?_
  rw [trace_traceAdjointMap_mul, intMap, mapLM_apply, trace_mul_map_eq_trace_adjointMap_mul]
  simp only [adjointMap_apply, intMap, mapLM_apply, map_apply, Function.comp_apply,
    complexOfInt_transpose, conjTranspose_conjTranspose]

omit [Fintype β] [Fintype δ] in
/-- Independent applications have a Kraus family indexed by pairs. -/
theorem intMap_kronecker (K : ι → Matrix β α ℤ) (L : κ → Matrix δ γ ℤ) :
    intMap (fun p : ι × κ => K p.1 ⊗ₖ L p.2) = tensorMapBothLM (intMap K) (intMap L) := by
  apply eq_of_eq_on_kronecker
  intro X Y
  rw [tensorMapBothLM_kronecker]
  simp only [intMap, mapLM_apply, map_apply, Function.comp_apply, complexOfInt_kronecker,
    conjTranspose_kronecker, ← mul_kronecker_mul, Fintype.sum_prod_type]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
  simp only [Finset.mul_sum]

omit [Fintype β] in
/-- Output transpose symmetry descends to the integer Gram matrix. -/
theorem outputSymmetric_intChoi
    {K : ι → Matrix β α ℤ} (h : IsIPTMap (intMap K)) :
    ChoiRectangular.OutputSymmetric (intChoi K) := by
  classical
  intro a b i j
  have he := congrFun (congrFun (h.output (Matrix.single i j 1)) b) a
  apply Int.cast_injective (α := ℂ)
  simpa [intMap, mapLM_apply, Kraus.map_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.single_apply, ite_and, complexOfInt, intChoi] using he

end Kraus
