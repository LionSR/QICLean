/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import QICLean.Analysis.Projection.InjectiveRangeProjector
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Differentiable families of range projections

The orthogonal projection onto the range of an injective map `T` with finite-dimensional domain is
`T (T† T)⁻¹ T†`. If `T` depends on a real parameter `n` times continuously differentiably, then so
does the projection.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The composition of two differentiable families of complex-linear maps, along a real
parameter. -/
private theorem contDiffOn_comp_complex {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    {f : V → B →L[ℂ] C} {g : V → A →L[ℂ] B} {s : Set V} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s) :
    ContDiffOn ℝ n (fun x ↦ (f x).comp (g x)) s :=
  ((compL ℂ A B C).isBoundedBilinearMap.contDiff.restrict_scalars ℝ).comp_contDiffOn (hf.prodMk hg)

/-- The orthogonal projections onto the ranges of an `n` times continuously differentiable family
of injective maps with finite-dimensional domain are `n` times continuously differentiable. -/
theorem contDiffOn_range_starProjection_of_injective {T : V → E →L[ℂ] F} {s : Set V}
    {n : WithTop ℕ∞} (hT : ContDiffOn ℝ n T s) (hinj : ∀ x ∈ s, Function.Injective (T x)) :
    ContDiffOn ℝ n (fun x ↦ (T x).range.starProjection) s := by
  have hadj : ContDiffOn ℝ n (fun x ↦ (T x).adjoint) s := by
    let e : (E →L[ℂ] F) →L[ℝ] (F →L[ℂ] E) :=
      { toFun := fun S ↦ S.adjoint
        map_add' := fun _ _ ↦ map_add _ _ _
        map_smul' := fun r S ↦ by
          ext x
          refine ext_inner_right ℂ fun y ↦ ?_
          simp [adjoint_inner_left, inner_smul_left_eq_smul, inner_smul_right_eq_smul]
        cont := (adjoint (𝕜 := ℂ) (E := E) (F := F)).continuous }
    exact e.contDiff.comp_contDiffOn hT
  have hinv : ContDiffOn ℝ n (fun x ↦ Ring.inverse ((T x).adjoint.comp (T x))) s := by
    intro x hx
    let u : (E →L[ℂ] E)ˣ :=
      ⟨(T x).adjoint.comp (T x), inverseGram (T x) (hinj x hx),
        adjoint_comp_self_comp_inverseGram (T x) (hinj x hx),
        inverseGram_comp_adjoint_comp_self (T x) (hinj x hx)⟩
    exact ((contDiffAt_ringInverse ℂ u).restrict_scalars ℝ).comp_contDiffWithinAt x
      (contDiffOn_comp_complex hadj hT x hx)
  refine (contDiffOn_comp_complex hT (contDiffOn_comp_complex hinv hadj)).congr fun x hx ↦ ?_
  rw [← injectiveRangeProjector_eq_starProjection (T x) (hinj x hx)]
  simp only [injectiveRangeProjector, inverseGram_eq_ringInverse]

end ContinuousLinearMap
