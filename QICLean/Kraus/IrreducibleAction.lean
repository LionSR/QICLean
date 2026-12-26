/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction
public import QICLean.Channel.Irreducible.InvariantProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Irreducible actions of finite matrix families

A finite family of complex square matrices has no nontrivial invariant submodule if and only if
it has no nontrivial invariant orthogonal projection.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Kraus

variable {ι : Type*} {D : ℕ}

noncomputable section

/-- `Kraus.IsIrreducibleFamily` implies `Matrix.IsIrreducibleAction`.

If a nontrivial `K`-invariant submodule `W` existed, its orthogonal projection would give a
nontrivial invariant orthogonal projection matrix, contradicting `Kraus.IsIrreducibleFamily`. -/
lemma isIrreducibleAction_of_isIrreducibleFamily
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hIrr : Kraus.IsIrreducibleFamily K) :
    Matrix.IsIrreducibleAction (D := D) K := by
  classical
  intro W hW
  by_contra hWT
  push Not at hWT
  -- Transport `W` to the Hilbert space `EuclideanSpace ℂ (Fin D)` and take its projection.
  let e : (Fin D → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin D) := (WithLp.linearEquiv 2 ℂ (Fin D → ℂ)).symm
  let W' := W.map e.toLinearMap
  let T := (Matrix.toEuclideanLin : Matrix (Fin D) (Fin D) ℂ ≃ₗ[ℂ] _)
  let P : Matrix (Fin D) (Fin D) ℂ := T.symm W'.starProjection.toLinearMap
  have hTmul : ∀ A B : Matrix (Fin D) (Fin D) ℂ, T (A * B) = T A ∘ₗ T B :=
    Matrix.toLpLin_mul_same 2
  have hT1 : T 1 = LinearMap.id := Matrix.toLpLin_one 2
  have hTP : ∀ x, T P x = W'.starProjection x := fun x ↦ by simp [P]
  have hmem : ∀ x, T P x ∈ W' := fun x ↦ by rw [hTP]; exact W'.starProjection_apply_mem x
  have hfix : ∀ v ∈ W', T P v = v := fun v hv ↦ by
    rw [hTP]; exact Submodule.starProjection_eq_self_iff.mpr hv
  have hW' : ∀ i, ∀ v ∈ W', T (K i) v ∈ W' := by
    rintro i _ ⟨u, huW, rfl⟩
    exact ⟨_, hW i u huW, rfl⟩
  have hPP : P * P = P := T.injective <| LinearMap.ext fun x ↦ by
    rw [hTmul, LinearMap.comp_apply, hfix _ (hmem x)]
  have hHerm : P.IsHermitian :=
    (Matrix.isSymmetric_toEuclideanLin_iff (A := P)).mp <| by
      simpa [T, P] using W'.starProjection_isSymmetric
  have hP_ne0 : P ≠ 0 := by
    rintro hP0
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWT.1
    have := hfix (e v) (Submodule.mem_map_of_mem hvW)
    rw [hP0, map_zero, LinearMap.zero_apply] at this
    exact hv0 (e.injective (this.symm.trans (map_zero e).symm))
  have hP_ne1 : P ≠ 1 := by
    rintro hP1
    obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
      by_contra! h
      exact hWT.2 (eq_top_iff.mpr fun v _ ↦ h v)
    have := hmem (e v)
    rw [hP1, hT1, LinearMap.id_apply] at this
    obtain ⟨u, hu, huv⟩ := this
    exact hv (e.injective huv ▸ hu)
  refine hIrr ⟨P, ⟨hHerm, hPP⟩, hP_ne0, hP_ne1, fun i ↦ T.injective <| LinearMap.ext fun x ↦ ?_⟩
  rw [hTmul, hTmul, map_sub, hT1, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    hfix _ (hW' i _ (hmem x)), sub_self, map_zero, LinearMap.zero_apply]

/-- `IsIrreducibleAction` implies `Kraus.IsIrreducibleFamily`.

If there are no nontrivial invariant submodules, then there are no
nontrivial invariant orthogonal projections. -/
lemma isIrreducibleFamily_of_isIrreducibleAction
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (hIrr : Matrix.IsIrreducibleAction K) :
    Kraus.IsIrreducibleFamily K := by
  intro ⟨P, horth, hne0, hne1, hinv⟩
  let V : Type := Fin D → ℂ
  let f : V →ₗ[ℂ] V := Matrix.toLin' P
  -- The range of `f` is an invariant submodule.
  set W : Submodule ℂ V := LinearMap.range f
  have hW_inv : Matrix.IsInvariantSubmodule K W := by
    intro i v ⟨u, hu⟩
    have hAP : K i * P = P * (K i * P) := by
      rw [← sub_eq_zero]
      calc
        K i * P - P * (K i * P) = (1 - P) * K i * P := by noncomm_ring
        _ = 0 := hinv i
    refine ⟨(K i * P).mulVec u, ?_⟩
    simp only [V, f, Matrix.toLin'_apply', Matrix.mulVecLin_apply] at hu ⊢
    rw [Matrix.mulVec_mulVec, ← hAP, ← Matrix.mulVec_mulVec, hu]
  rcases hIrr W hW_inv with hW | hW
  · -- `W = ⊥`: the range is trivial, hence `P = 0`.
    apply hne0
    have hf0 : f = 0 := by
      have : f.range = ⊥ := by
        simpa [W] using hW
      exact (LinearMap.range_eq_bot).1 this
    have hP0 := congrArg LinearMap.toMatrix' hf0
    simpa [f, Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin] using hP0
  · -- `W = ⊤`: the range is all of `V`, hence `P = 1`.
    apply hne1
    have hsurj : Function.Surjective f := by
      have : f.range = ⊤ := by
        simpa [W] using hW
      exact (LinearMap.range_eq_top).1 this
    have hfid : f = LinearMap.id := by
      apply LinearMap.ext
      intro v
      rcases hsurj v with ⟨u, rfl⟩
      -- Simplify the goal and unfold `f`.
      simp only [f, LinearMap.id_apply]
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, horth.2]
    have hP1 := congrArg LinearMap.toMatrix' hfid
    simpa [V, f, Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin, LinearMap.toMatrix'_id] using hP1

/-- A finite matrix family acts irreducibly if and only if it has no nontrivial invariant
orthogonal projection. -/
theorem isIrreducibleAction_iff_isIrreducibleFamily
    (K : ι → Matrix (Fin D) (Fin D) ℂ) :
    Matrix.IsIrreducibleAction K ↔ IsIrreducibleFamily K :=
  ⟨isIrreducibleFamily_of_isIrreducibleAction K,
    isIrreducibleAction_of_isIrreducibleFamily K⟩

end

end Kraus
