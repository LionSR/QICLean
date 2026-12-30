/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.PPTCompletion
import QICLean.Algebra.Unitary.MatrixCoordinateInclusion

/-!
# Disjoint sectors and their compression maps

The embeddings can use the whole ambient space. We keep the elementary
isometry identities independent of positivity and trace assumptions.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {a b c d : ℕ}
local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {E : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
  {F : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ}

/-- Any smaller coordinate space embeds isometrically. -/
theorem exists_fin_isometry (h : a ≤ d) :
    ∃ U : Matrix (Fin d) (Fin a) ℂ, Uᴴ * U = 1 := by
  exact ⟨_, coordinateInclusion_isometry (Fin.castLEEmb h)⟩

/-- Orthogonal isometries of prescribed sizes, also for zero-size sectors. -/
theorem exists_fin_orthogonal_frames (h : a + b ≤ d) :
    ∃ (U : Matrix (Fin d) (Fin a) ℂ) (V : Matrix (Fin d) (Fin b) ℂ),
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ Uᴴ * V = 0 := by
  let e : Fin a ↪ Fin d := Fin.castLEEmb (by omega)
  let f : Fin b ↪ Fin d := ⟨fun i => ⟨a + i.val, by omega⟩, by
    intro i j hij
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij))⟩
  refine ⟨_, _, coordinateInclusion_isometry e, coordinateInclusion_isometry f, ?_⟩
  rw [conjTranspose_coordinateInclusion_mul]
  ext i j
  have hne : e i ≠ f j := fun h' => by
    have : i.val = a + j.val := congrArg Fin.val h'
    omega
  simp [coordinateInclusion, hne]

variable {U : Matrix (Fin d) (Fin a) ℂ} {V : Matrix (Fin d) (Fin b) ℂ}

/-- The range of an isometry has projection `UU*`. -/
theorem isOrthogonalProjection_frame (hu : Uᴴ * U = 1) :
    IsOrthogonalProjection (U * Uᴴ) := by
  refine ⟨(posSemidef_self_mul_conjTranspose _).isHermitian, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.mul_assoc U Uᴴ, hu, Matrix.mul_one]

/-- Orthogonal ranges give a projection onto the sum. -/
theorem isOrthogonalProjection_two_frames (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hz : Uᴴ * V = 0) : IsOrthogonalProjection (U * Uᴴ + V * Vᴴ) := by
  have h := isOrthogonalProjection_frame hu
  have k := isOrthogonalProjection_frame hv
  have hz' : Vᴴ * U = 0 := by simpa using congrArg conjTranspose hz
  refine ⟨h.1.add k.1, ?_⟩
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h.2, k.2,
    ← Matrix.mul_assoc, Matrix.mul_assoc U Uᴴ V, hz, Matrix.mul_zero, Matrix.zero_mul,
    ← Matrix.mul_assoc (V * Vᴴ), Matrix.mul_assoc V Vᴴ U, hz', Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]

/-- The trace of an input filter is tested by its effect. -/
theorem trace_singleKrausMap_eq_trace_effect (U : Matrix (Fin d) (Fin a) ℂ) (X : Mat a) :
    trace (singleKrausMap U X) = trace (Uᴴ * U * X) := by
  rw [singleKrausMap_apply, trace_mul_cycle]

/-- Compression cancels a matching embedding. -/
theorem singleKrausMap_retract {R : Matrix (Fin a) (Fin d) ℂ} (h : R * U = 1) (X : Mat a) :
    singleKrausMap R (singleKrausMap U X) = X := by
  rw [← LinearMap.comp_apply, singleKrausMap_comp, h, singleKrausMap_apply,
    conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Compression annihilates an orthogonal embedding. -/
theorem singleKrausMap_disjoint {R : Matrix (Fin a) (Fin d) ℂ} (h : R * V = 0) (X : Mat b) :
    singleKrausMap R (singleKrausMap V X) = 0 := by
  rw [← LinearMap.comp_apply, singleKrausMap_comp, h, singleKrausMap_apply,
    Matrix.zero_mul, Matrix.zero_mul]

end Matrix
