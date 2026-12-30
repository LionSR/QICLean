/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.IntegerKraus
public import QICLean.Channel.KrausMap.LineGramMap
public import QICLean.Channel.Entanglement.SingularTransitions

/-!
# Kraus operators for the two exterior legs

Use the tensor square without choosing an orthonormal basis of
antisymmetric tensors. The same ordered pairs index both legs. Because
the base map has both transpose symmetries, the second family is just
the transpose of the first followed on the right by the complement.
-/

@[expose] public section

open Matrix Kraus
open scoped Matrix Kronecker ComplexOrder

namespace MatrixPencil.Line

/-- Rearrange the four integer blocks into the six Kraus operators of the pencil. -/
def lineKraus (k : Fin 6) : Matrix (Fin 4) (Fin 4) ℤ :=
  of fun a i => blocksZ i k a

/-- The first family compresses two copies to the symmetric input and
alternating output. -/
def exteriorKraus (p : Fin 6 × Fin 6) : Matrix (Fin 6) (Fin 10) ℤ :=
  (alternatingColumns exteriorPairs)ᵀ * (lineKraus p.1 ⊗ₖ lineKraus p.2) * symmetricEmbedding

/-- The second family uses the complementary pair in the contracted index. -/
def dualKraus (p : Fin 6 × Fin 6) : Matrix (Fin 10) (Fin 6) ℤ :=
  (exteriorKraus p)ᵀ * complementMatrix

/-- The integer Kraus operators reproduce the given Gram map. -/
theorem intMap_lineKraus : intMap lineKraus = pencilMap := by
  have h (k : Fin 6) : complexOfInt (lineKraus k) = gramKraus blocks k := by
    ext a i
    simp [complexOfInt, lineKraus, gramKraus, blocks]
  apply LinearMap.ext
  intro X
  simp only [pencilMap, gramBlockMap_kraus, intMap, mapLM_apply, Kraus.map_apply,
    Function.comp_apply, h]

private theorem left_cast :
    complexOfInt (alternatingColumns exteriorPairs)ᵀ =
      (alternatingColumns exteriorPairs)ᴴ := by
  rw [complexOfInt_transpose]
  congr 1
  ext p i
  simp [complexOfInt, alternatingColumns]

private theorem right_cast : complexOfInt symmetricEmbedding = symmetricEmbedding := by
  ext p i
  simp [complexOfInt, symmetricEmbedding]

private theorem complement_cast : complexOfInt complementMatrix = complementMatrix := by
  ext i j
  simp [complexOfInt, complementMatrix, orientation]

/-- Exterior compression retains both partial-transpose symmetries. -/
theorem exteriorMap_ipt : IsIPTMap (exteriorMap pencilMap) := by
  have h : IsIPTMap pencilMap := ⟨pencilMap_cp, pencilMap_transpose, transpose_pencilMap⟩
  refine (h.tensorMapBothLM h).filter ?_ ?_
  · rw [conjTranspose_conjTranspose, alternatingColumns_conjTranspose, transpose_transpose]
  · ext p i
    simp [symmetricEmbedding]

/-- The rectangular map at the first step is the integer Kraus family. -/
theorem intMap_exteriorKraus : intMap exteriorKraus = firstLeg pencilMap := by
  have h : firstLeg pencilMap = exteriorMap pencilMap := LinearMap.ext exteriorMap_ipt.input
  rw [h, exteriorMap, ← intMap_lineKraus, ← intMap_kronecker]
  unfold exteriorKraus
  rw [intMap_filter, left_cast, right_cast]

/-- Transpose invariance removes the output transpose from the second step. -/
theorem intMap_dualKraus : intMap dualKraus = secondLeg pencilMap := by
  have h : (transposeLinearMapComplex (Fin 6)).comp (exteriorMap pencilMap) =
      exteriorMap pencilMap := LinearMap.ext exteriorMap_ipt.output
  have h' : firstLeg pencilMap = exteriorMap pencilMap := LinearMap.ext exteriorMap_ipt.input
  rw [secondLeg, dualExteriorMap, h, ← h', ← intMap_exteriorKraus, ← complement_cast,
    ← intMap_left, traceAdjointMap_intMap]
  simp only [transpose_mul, complementMatrix_transpose]
  rfl

end MatrixPencil.Line
