/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.KrausMap.ParallelMaps
public import QICLean.Channel.Entanglement.CopositiveClosure
import QICLean.Channel.Entanglement.DecomposableWitness

/-!
# Transpose, adjoint and tensor rules for completely copositive maps

Both transpose conventions are equivalent. In particular complete
copositivity is invariant under taking the trace adjoint.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {α β γ δ : Type*}
  {S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
  {T : Matrix γ γ ℂ →ₗ[ℂ] Matrix δ δ ℂ}

/-- Transposing the tensor input amounts to transposing both local inputs. -/
theorem tensorMapBothLM_comp_transpose (S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (T : Matrix γ γ ℂ →ₗ[ℂ] Matrix δ δ ℂ) :
    (tensorMapBothLM S T).comp (transposeLinearMapComplex (α × γ)) =
      tensorMapBothLM (S.comp (transposeLinearMapComplex α))
        (T.comp (transposeLinearMapComplex γ)) := by
  apply LinearMap.ext
  intro X
  rfl

variable [Fintype α]

/-- Input and output transpose conventions for complete copositivity agree. -/
theorem isCompletelyCopositiveMap_iff_transpose_comp :
    IsCompletelyCopositiveMap S ↔ IsCPMap ((transposeLinearMapComplex β).comp S) := by
  unfold IsCompletelyCopositiveMap
  constructor
  · intro h
    convert h.transpose_comp_transpose using 1
    rfl
  · intro h
    convert h.transpose_comp_transpose using 1
    rfl

/-- A CP map followed by transpose is completely copositive. -/
theorem _root_.IsCPMap.transpose_comp (h : IsCPMap S) :
    IsCompletelyCopositiveMap ((transposeLinearMapComplex β).comp S) :=
  h.transpose_comp_transpose

/-- A CP map preceded by transpose is completely copositive. -/
theorem _root_.IsCPMap.comp_transpose (h : IsCPMap S) :
    IsCompletelyCopositiveMap (S.comp (transposeLinearMapComplex α)) :=
  h

/-- Complete copositivity is invariant under the trace adjoint. -/
theorem _root_.IsCompletelyCopositiveMap.traceAdjointMap [Fintype β]
    (h : IsCompletelyCopositiveMap S) :
    IsCompletelyCopositiveMap (Matrix.traceAdjointMap S) := by
  have hc := (isCompletelyCopositiveMap_iff_transpose_comp.mp h).traceAdjointMap
  rw [traceAdjointMap_comp, traceAdjointMap_transposeLinearMapComplex] at hc
  exact hc

/-- The parallel product of two completely copositive maps is completely
copositive, in the same rectangular dimensions as for CP maps. -/
theorem _root_.IsCompletelyCopositiveMap.tensorMapBothLM [Finite β] [Fintype γ]
    (hS : IsCompletelyCopositiveMap S) (hT : IsCompletelyCopositiveMap T) :
    IsCompletelyCopositiveMap (Matrix.tensorMapBothLM S T) := by
  unfold IsCompletelyCopositiveMap at *
  rw [tensorMapBothLM_comp_transpose]
  exact hS.tensorMapBothLM hT

end Matrix
