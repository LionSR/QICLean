/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.MatrixPencil.BlockGram
public import QICLean.Channel.KrausMap.GramBlockMap

/-!
# The four-dimensional PPT map of the pencil

The four integer matrices are from the dimension-ten construction in
OpenAI, *Entanglement with zero distillable secret key in local dimension ten*
(27 September 2026), github.com/openai/math, commit
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`, Apache 2.0.
We derive the action directly from symmetric cross Gram matrices.
The singular-output implication works over complex directions with no
reality assumption on the input.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace MatrixPencil

local notation "M" => Matrix (Fin 4) (Fin 4) ℂ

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
theorem transpose_pencilMap (X : M) : (pencilMap X)ᵀ = pencilMap X := by
  simp only [pencilMap, gramBlockMap_apply, transpose_sum, transpose_smul,
    blocks_conjTranspose, blocks_gram_transpose]

/-- On every pure input the output is the Gram matrix of the pencil. -/
theorem pencilMap_pure (x : Fin 4 → ℂ) :
    pencilMap (vecMulVec x (star x)) = (pencil x)ᴴ * pencil x := by
  rw [← pencilMap_transpose]
  exact gramBlockMap_transpose_pure blocks x

/-- A right null vector of the pencil belongs to the kernel of the output. -/
theorem pencilMap_mulVec {x y : Fin 4 → ℂ} (h : pencil x *ᵥ y = 0) :
    pencilMap (vecMulVec x (star x)) *ᵥ y = 0 := by
  rw [pencilMap_pure, ← mulVec_mulVec, h, mulVec_zero]

/-- Rank loss of the pencil forces a zero determinant at the output. -/
theorem pencilMap_det_eq_zero {x y : Fin 4 → ℂ} (hy : y ≠ 0) (h : pencil x *ᵥ y = 0) :
    (pencilMap (vecMulVec x (star x))).det = 0 :=
  exists_mulVec_eq_zero_iff.mp ⟨y, hy, pencilMap_mulVec h⟩

/-- The leading coordinate is a full-rank test direction. -/
theorem pencilMap_first :
    pencilMap (vecMulVec (Pi.single 0 1) (star (Pi.single 0 1))) = (36 : ℂ) • (1 : M) := by
  have he : pencil (Pi.single 0 (1 : ℂ)) = blocks 0 := by
    simp [pencil, Pi.single_apply, ite_smul]
  rw [pencilMap_pure, he, blocks_conjTranspose, blocks_first]

/-- In particular the determinant is nonzero in at least one direction. -/
theorem pencilMap_det_ne_zero :
    (pencilMap (vecMulVec (Pi.single 0 1) (star (Pi.single 0 1)))).det ≠ 0 := by
  rw [pencilMap_first, det_smul, det_one, mul_one]
  exact pow_ne_zero _ (by norm_num)

end MatrixPencil
