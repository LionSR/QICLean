/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.MatrixPencil.LineCoordinates
public import QICLean.Channel.KrausMap.GramBlockMap

/-!
# PPT map with a line of rank drops

The four six-by-four blocks come
from Tomás Correia, *An Unconditional Dimension-14 Counterexample
to the Real and Complex IPT-Squared Conjecture*, 2026,
doi:10.5281/zenodo.25091375.
The third block has full column rank. Its Gram determinant is 56.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace MatrixPencil.Line

local notation "M" => Matrix (Fin 4) (Fin 4) ℂ

set_option maxRecDepth 8000 in
private theorem blocksZ_symm :
    ∀ i j, (blocksZ i)ᵀ * blocksZ j = (blocksZ j)ᵀ * blocksZ i := by
  decide +kernel

/-- The cross Gram matrices are symmetric in the input indices. -/
theorem blocks_symm {R : Type*} [CommRing R] (i j : Fin 4) :
    (blocks (R := R) i)ᵀ * blocks j = (blocks j)ᵀ * blocks i := by
  have h := congrArg (fun A => A.map (Int.castRingHom R)) (blocksZ_symm i j)
  simp only [Matrix.map_mul] at h
  exact h

/-- The blocks have real entries. -/
theorem blocks_conjTranspose (i : Fin 4) :
    (blocks (R := ℂ) i)ᴴ = (blocks (R := ℂ) i)ᵀ := by
  ext
  simp [blocks]

/-- Input symmetry for the complex Gram representation. -/
theorem blocks_hermitian_symm (i j : Fin 4) :
    (blocks (R := ℂ) i)ᴴ * blocks j = (blocks j)ᴴ * blocks i := by
  rw [blocks_conjTranspose, blocks_conjTranspose, blocks_symm]

/-- Four-dimensional map specified by the integer blocks. -/
noncomputable def pencilMap : M →ₗ[ℂ] M := gramBlockMap blocks

/-- Six Kraus operators suffice for complete positivity. -/
theorem pencilMap_cp : IsCPMap pencilMap :=
  gramBlockMap_isCPMap blocks

/-- Symmetry in the input slots gives complete copositivity. -/
theorem pencilMap_copositive : IsCompletelyCopositiveMap pencilMap :=
  gramBlockMap_isCompletelyCopositiveMap blocks_hermitian_symm

/-- Input transpose is redundant. -/
theorem pencilMap_transpose (X : M) : pencilMap Xᵀ = pencilMap X :=
  gramBlockMap_transpose blocks_hermitian_symm X

/-- Every output is complex symmetric. -/
theorem transpose_pencilMap (X : M) : (pencilMap X)ᵀ = pencilMap X :=
  transpose_gramBlockMap blocks_conjTranspose blocks_hermitian_symm X

/-- On every pure input the output is the Gram matrix of the pencil. -/
theorem pencilMap_pure (x : Fin 4 → ℂ) :
    pencilMap (vecMulVec x (star x)) = (pencil x)ᴴ * pencil x :=
  gramBlockMap_pure blocks_hermitian_symm x

/-- A right null vector of the pencil belongs to the kernel of the output. -/
theorem pencilMap_mulVec {x y : Fin 4 → ℂ} (h : pencil x *ᵥ y = 0) :
    pencilMap (vecMulVec x (star x)) *ᵥ y = 0 := by
  rw [pencilMap_pure, ← mulVec_mulVec, h, mulVec_zero]

/-- Rank loss of the pencil forces a zero determinant at the output. -/
theorem pencilMap_det_eq_zero {x y : Fin 4 → ℂ} (hy : y ≠ 0) (h : pencil x *ᵥ y = 0) :
    (pencilMap (vecMulVec x (star x))).det = 0 :=
  exists_mulVec_eq_zero_iff.mp ⟨y, hy, pencilMap_mulVec h⟩

private theorem third_det : ((blocksZ 2)ᵀ * blocksZ 2).det = 56 := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp only [det_fin_three]
  decide +kernel

/-- The output at the third basis vector has determinant 56. -/
theorem pencilMap_third_det :
    (pencilMap (vecMulVec (Pi.single 2 1) (star (Pi.single 2 1)))).det = 56 := by
  have he : pencil (Pi.single 2 (1 : ℂ)) = blocks 2 := by
    simp [pencil, Pi.single_apply, ite_smul]
  rw [pencilMap_pure, he, blocks_conjTranspose]
  have h := congrArg (Int.castRingHom ℂ) third_det
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, map_ofNat] at h
  exact h

end MatrixPencil.Line
