/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.PencilRoots
public import QICLean.Algebra.MatrixPencil.SingularDirections
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Real representatives with complex general position

Every algebraic parameter of the pencil is real. Thus the
independence statements over the complex numbers hold for
representatives invariant under complex conjugation.
-/

@[expose] public section

open Matrix

namespace MatrixPencil

/-- All complex solutions of the primitive polynomial equation are real. -/
theorem IsParameter.conj_eq {z : ℂ} (hz : IsParameter z) : star z = z := by
  obtain ⟨t, ht, he, _⟩ := exists_real_parameters
  obtain ⟨i, rfl⟩ := (parameter_iff_mem_range
    (Complex.ofReal_injective.comp ht.injective)
    (fun i => (he i).map Complex.ofRealHom) z).mp hz
  simp

/-- Twenty simultaneous singular directions, real on both sides and
in general position even after extending scalars to the complex numbers. -/
theorem exists_real_singular_directions :
    ∃ x y : Fin 20 → Fin 4 → ℂ, GeneralPosition x ∧ GeneralPosition y ∧
      ∀ i, star (x i) = x i ∧ star (y i) = y i ∧ pencil (x i) *ᵥ y i = 0 := by
  obtain ⟨t, ht, he, _⟩ := exists_real_parameters
  let z := Complex.ofRealHom ∘ t
  have hz : ∀ i, IsParameter (z i) := fun i => (he i).map Complex.ofRealHom
  obtain ⟨ha, hb⟩ := generalPosition_of_parameters
    (show Function.Injective z from Complex.ofReal_injective.comp ht.injective) hz
  refine ⟨_, _, ha, hb, fun i => ⟨?_, ?_, pencil_mulVec_kernelPoint (hz i)⟩⟩
  · funext j
    exact (map_inputPoint Complex.conjAe.toRingHom (z i) j).trans
      (congrArg (fun u => inputPoint u j) (hz i).conj_eq)
  · funext j
    exact (map_kernelPoint Complex.conjAe.toRingHom (z i) j).trans
      (congrArg (fun u => kernelPoint u j) (hz i).conj_eq)

end MatrixPencil
