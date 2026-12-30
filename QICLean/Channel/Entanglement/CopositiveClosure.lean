/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.EntanglementBreaking
public import QICLean.Channel.KrausMap.LocalizedKrausCPTP
public import QICLean.Channel.KrausMap.SupportCompletion
public import QICLean.Channel.KrausMap.SingleKrausPositivity

/-!
# Local filters preserve the PPT property

In the input-transpose convention one must conjugate the Kraus operators
of a preprocessor. No trace or invertibility assumption is needed.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

section

variable {α β γ : Type*} [Fintype α]
  {T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
  {S : Matrix β β ℂ →ₗ[ℂ] Matrix γ γ ℂ}

/-- Transposing both ends of a CP map conjugates each Kraus matrix. -/
theorem _root_.IsCPMap.transpose_comp_transpose (h : IsCPMap T) :
    IsCPMap ((transposeLinearMapComplex β).comp
      (T.comp (transposeLinearMapComplex α))) := by
  obtain ⟨r, K, hK⟩ := h
  refine ⟨r, fun i => ((K i)ᴴ)ᵀ, fun X => ?_⟩
  change (T Xᵀ)ᵀ = _
  rw [hK]
  have hconj (i : Fin r) : (((K i)ᴴ)ᵀ)ᴴ = (K i)ᵀ := by
    ext
    simp
  simp only [transpose_sum, transpose_mul, transpose_transpose, hconj, Matrix.mul_assoc]

variable [Fintype β]

/-- CP preprocessing preserves complete copositivity. -/
theorem _root_.IsCompletelyCopositiveMap.comp_isCPMap
    (hS : IsCompletelyCopositiveMap S) (hT : IsCPMap T) :
    IsCompletelyCopositiveMap (S.comp T) :=
  by
    unfold IsCompletelyCopositiveMap at *
    convert hS.comp hT.transpose_comp_transpose using 1
    rfl

/-- CP postprocessing preserves complete copositivity. -/
theorem _root_.IsCPMap.comp_isCompletelyCopositiveMap
    (hS : IsCPMap S) (hT : IsCompletelyCopositiveMap T) :
    IsCompletelyCopositiveMap (S.comp T) :=
  hS.comp hT

omit [Fintype β] in
/-- Complete copositivity is closed under sums. -/
theorem _root_.IsCompletelyCopositiveMap.add {R : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
    (hT : IsCompletelyCopositiveMap T) (hR : IsCompletelyCopositiveMap R) :
    IsCompletelyCopositiveMap (T + R) :=
  IsCPMap.add hT hR

variable [DecidableEq α] [DecidableEq β]

/-- Discarding the input and preparing a positive matrix is completely copositive. -/
theorem tracePrepareMap_isCompletelyCopositiveMap {ρ : Matrix β β ℂ} (hρ : ρ.PosSemidef) :
    IsCompletelyCopositiveMap (tracePrepareMap (α := α) ρ) := by
  unfold IsCompletelyCopositiveMap
  convert tracePrepareMap_isCPMap (α := α) ρ hρ using 1
  apply LinearMap.ext
  intro X
  change tracePrepareMap ρ Xᵀ = _
  rw [tracePrepareMap_apply, tracePrepareMap_apply, trace_transpose]

/-- Complementary trace preparation preserves complete copositivity. -/
theorem supportCompletion_isCompletelyCopositiveMap
    (hT : IsCompletelyCopositiveMap T) (P : Matrix α α ℂ)
    {ρ : Matrix β β ℂ} (hρ : ρ.PosSemidef) :
    IsCompletelyCopositiveMap (supportCompletion T P ρ) :=
  hT.add ((tracePrepareMap_isCompletelyCopositiveMap hρ).comp_isCPMap
    (singleKrausMap_isCPMap (1 - P)))

end

variable {a b c d : ℕ}
local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {E : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
  {F : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ}

/-- Entanglement breaking is stable under CP preprocessing. -/
theorem IsEntanglementBreaking.comp_isCPMap
    (hF : IsEntanglementBreaking F) (hE : IsCPMap E) :
    IsEntanglementBreaking (F.comp E) := by
  intro r X hX
  change IsSeparable (tensorMapIdLM (F.comp E) X)
  rw [tensorMapIdLM_comp]
  exact hF r _ (tensorMapId_posSemidef_of_isCPMap hE hX)

/-- Even positive postprocessing suffices after an entanglement-breaking map. -/
theorem _root_.IsPositiveMap.comp_isEntanglementBreaking
    (hF : IsPositiveMap F) (hE : IsEntanglementBreaking E) :
    IsEntanglementBreaking (F.comp E) := by
  intro r X hX
  change IsSeparable (tensorMapIdLM (F.comp E) X)
  rw [tensorMapIdLM_comp]
  exact (hE r X hX).tensorMapId_of_isPositiveMap hF

end Matrix
