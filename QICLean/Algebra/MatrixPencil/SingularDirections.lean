/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.MatrixPencil.BilinearRelation
public import QICLean.Algebra.MatrixPencil.LiftedSpan
public import QICLean.Algebra.Matrix.FullSpark
public import QICLean.Algebra.MatrixPencil.ParameterRoots
public import QICLean.Algebra.MatrixPencil.SymmetricRoots
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Simultaneous general position for the pencil and its right kernels

The two-sided rank computation applies to four linear coordinates
and to ten quadratic coordinates. It proves independence for every
selection up to the corresponding dimension, in any enumeration of
the roots over an algebraically closed field of characteristic zero.
-/

@[expose] public section

open Matrix

namespace MatrixPencil

variable {K L : Type*} [Field K] [Field L]

/-- The family and its quadratic lift are both in general position. -/
def GeneralPosition (x : Fin 20 → Fin 4 → K) : Prop :=
  FullSpark x ∧ FullSpark (fun i => quadratic (x i))

/-- Reordering the parameters preserves both independence properties. -/
theorem GeneralPosition.reindex {x : Fin 20 → Fin 4 → K} (hx : GeneralPosition x)
    {e : Fin 20 → Fin 20} (he : Function.Injective e) : GeneralPosition (x ∘ e) :=
  ⟨hx.1.reindex he, hx.2.reindex he⟩

private theorem generalPosition_of_orbit (φ : K →+* L) {t : Fin 20 → K}
    (hs : ∀ π : Equiv.Perm (Fin 20), ∃ σ : K ≃+* K, ∀ i, σ (t i) = t (π i))
    (u : K → Fin 4 → K) (v : L → Fin 4 → L)
    (hu : ∀ (σ : K ≃+* K) z i, σ (u z i) = u (σ z) i)
    (hv : ∀ z i, φ (u z i) = v (φ z) i)
    (h₁ : Function.Surjective (Matrix.of fun i j => u (t j) i).mulVec)
    (h₂ : Function.Surjective (Matrix.of fun i j => quadratic (u (t j)) i).mulVec) :
    GeneralPosition (fun i => v (φ (t i))) := by
  constructor
  · refine fullSpark_of_symmetric_columns φ (by simp) _ h₁ ?_ fun i j => hv (t j) i
    intro π
    obtain ⟨σ, hσ⟩ := hs π
    exact ⟨σ, fun i j => by rw [of_apply, hu, hσ]; rfl⟩
  · refine fullSpark_of_symmetric_columns φ (by simp) _ h₂ ?_ ?_
    · intro π
      obtain ⟨σ, hσ⟩ := hs π
      refine ⟨σ, fun i j => ?_⟩
      simp only [of_apply, quadratic, map_mul, hu, hσ]
    · intro i j
      simp only [of_apply, quadratic, map_mul, hv]

variable [CharZero K]

/-- Every enumeration of the roots gives two families in simultaneous linear
and quadratic general position. -/
theorem generalPosition_of_parameters [IsAlgClosed K] {x : Fin 20 → K}
    (hx : Function.Injective x) (he : ∀ i, IsParameter (x i)) :
    GeneralPosition (inputPoint ∘ x) ∧ GeneralPosition (kernelPoint ∘ x) := by
  obtain ⟨F, _, _, t, ht, hr, hs⟩ := exists_symmetric_parameters
  let φ : F →+* K := (IsAlgClosed.lift (R := ℚ) : F →ₐ[ℚ] K).toRingHom
  have hf : ∀ i, IsParameter (φ (t i)) := fun i => IsParameter.map (hr i) φ
  have hh : ∀ i, x i ∈ Set.range (φ ∘ t) :=
    fun i => (parameter_iff_mem_range (φ.injective.comp ht) hf (x i)).mp (he i)
  choose e h using hh
  have hi : Function.Injective e := fun i j hij =>
    hx ((h i).symm.trans ((congrArg (φ ∘ t) hij).trans (h j)))
  have ha := generalPosition_of_orbit φ hs inputPoint inputPoint
    (fun σ => map_inputPoint σ.toRingHom) (map_inputPoint φ)
    (input_surjective ht) (inputQuadratic_surjective ht hr)
  have hb := generalPosition_of_orbit φ hs kernelPoint kernelPoint
    (fun σ => map_kernelPoint σ.toRingHom) (map_kernelPoint φ)
    (kernel_surjective ht) (kernelQuadratic_surjective ht hr)
  rw [← show (φ ∘ t) ∘ e = x from funext h]
  exact ⟨ha.reindex hi, hb.reindex hi⟩

/-- A simultaneous solution of the six bilinear equations with
general position on both sides. -/
theorem exists_singular_directions [IsAlgClosed K] :
    ∃ x y : Fin 20 → Fin 4 → K, GeneralPosition x ∧ GeneralPosition y ∧
      ∀ i, pencil (x i) *ᵥ y i = 0 := by
  obtain ⟨F, _, _, t, ht, hr, _⟩ := exists_symmetric_parameters
  let φ : F →+* K := (IsAlgClosed.lift (R := ℚ) : F →ₐ[ℚ] K).toRingHom
  have he : ∀ i, IsParameter (φ (t i)) := fun i => IsParameter.map (hr i) φ
  obtain ⟨ha, hb⟩ := generalPosition_of_parameters (φ.injective.comp ht) he
  exact ⟨_, _, ha, hb, fun i => pencil_mulVec_kernelPoint (he i)⟩

end MatrixPencil
