/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.KrausMap.LocalizedKrausCPTP

/-!
# Parallel rectangular maps

The linear-map version of applying two local transformations. Complete
positivity and trace preservation pass to the parallel map without
changing the local dimensions.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Matrix

variable {α β γ δ : Type*}
  {S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
  {T : Matrix γ γ ℂ →ₗ[ℂ] Matrix δ δ ℂ}

/-- Independent transformations on two matrix factors. -/
noncomputable def tensorMapBothLM (S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (T : Matrix γ γ ℂ →ₗ[ℂ] Matrix δ δ ℂ) :
    Matrix (α × γ) (α × γ) ℂ →ₗ[ℂ] Matrix (β × δ) (β × δ) ℂ :=
  (idTensorMapLM T).comp (tensorMapIdLM S)

/-- The parallel map acts factorwise on every simple tensor. -/
theorem tensorMapBothLM_kronecker (S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (T : Matrix γ γ ℂ →ₗ[ℂ] Matrix δ δ ℂ) (A : Matrix α α ℂ) (B : Matrix γ γ ℂ) :
    tensorMapBothLM S T (A ⊗ₖ B) = S A ⊗ₖ T B := by
  rw [tensorMapBothLM, LinearMap.comp_apply, tensorMapIdLM_apply, tensorMapId_kronecker,
    idTensorMapLM_apply, idTensorMap_kronecker]

/-- A linear map on a bipartite matrix space is determined by its
values on product matrices. -/
theorem eq_of_eq_on_kronecker [Finite α] [Finite γ]
    {E F : Matrix (α × γ) (α × γ) ℂ →ₗ[ℂ] Matrix β β ℂ}
    (h : ∀ A B, E (A ⊗ₖ B) = F (A ⊗ₖ B)) : E = F := by
  classical
  apply LinearMap.ext
  intro X
  refine Matrix.induction_on' X (by simp) ?_ ?_
  · intro A B hA hB
    rw [map_add, map_add, hA, hB]
  · rintro ⟨i, k⟩ ⟨j, l⟩ c
    simpa only [single_kronecker_single, mul_one] using
      h (single i j c) (single k l 1)

/-- Interchange law for local and sequential composition. -/
theorem tensorMapBothLM_comp [Finite α] [Finite γ] {ε ζ : Type*}
    (S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (T : Matrix γ γ ℂ →ₗ[ℂ] Matrix δ δ ℂ)
    (E : Matrix β β ℂ →ₗ[ℂ] Matrix ε ε ℂ)
    (F : Matrix δ δ ℂ →ₗ[ℂ] Matrix ζ ζ ℂ) :
    tensorMapBothLM (E.comp S) (F.comp T) = (tensorMapBothLM E F).comp (tensorMapBothLM S T) := by
  apply eq_of_eq_on_kronecker
  intro A B
  simp only [LinearMap.comp_apply, tensorMapBothLM_kronecker]

variable [Fintype α] [Fintype γ]

/-- Kraus extension by an identity on the first factor. -/
theorem idTensorMapLM_isCPMap (hT : IsCPMap T) : IsCPMap (idTensorMapLM (δ := α) T) := by
  classical
  obtain ⟨r, A, he⟩ := hT
  exact ⟨r, fun i => 1 ⊗ₖ A i, idTensorMap_krausForm A he⟩

/-- Parallel composition preserves complete positivity. -/
theorem _root_.IsCPMap.tensorMapBothLM [Finite β] (hS : IsCPMap S) (hT : IsCPMap T) :
    IsCPMap (Matrix.tensorMapBothLM S T) := by
  let _ := Fintype.ofFinite β
  exact (idTensorMapLM_isCPMap (α := β) hT).comp (tensorMapIdLM_isCPMap hS)

/-- Parallel composition preserves the channel property. -/
theorem _root_.IsChannel.tensorMapBothLM [Fintype β] [Fintype δ]
    (hS : IsChannel S) (hT : IsChannel T) :
    IsChannel (Matrix.tensorMapBothLM S T) :=
  isChannel_comp (tensorMapIdLM_isChannel hS) (idTensorMapLM_isChannel hT)

end Matrix
