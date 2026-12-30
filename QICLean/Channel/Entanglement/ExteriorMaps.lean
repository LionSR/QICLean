/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.MatrixPencil.ComplementaryMinors
public import QICLean.Channel.Entanglement.CopositiveTensor
import QICLean.Algebra.Matrix.MatrixAux

/-!
# PPT compression from the symmetric to the alternating square

The symmetric and alternating spaces follow the tensor criterion in
OpenAI, *Entanglement with zero distillable secret key in local dimension ten*
(27 September 2026), github.com/openai/math, commit
`adc7f1241b42e322a6451854ab7e4b4c146bf78a` (Apache 2.0).
Here we use integral bases without square roots.
The two outputs obey a scalar matrix identity for every input direction.
No positive definiteness or rank case split is required.
-/

@[expose] public section

open Matrix
open scoped Matrix Kronecker ComplexOrder

namespace MatrixPencil

local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {L : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}

/-- Compress the tensor square between the symmetric input and
the alternating output. -/
noncomputable def exteriorMap (L : Mat 4 →ₗ[ℂ] Mat 4) : Mat 10 →ₗ[ℂ] Mat 6 :=
  (singleKrausMap (alternatingColumns exteriorPairs)ᴴ).comp
    ((tensorMapBothLM L L).comp (singleKrausMap symmetricEmbedding))

/-- Compress, transpose and apply the complementary permutation. -/
noncomputable def dualExteriorMap (L : Mat 4 →ₗ[ℂ] Mat 4) : Mat 10 →ₗ[ℂ] Mat 6 :=
  (singleKrausMap complementMatrix).comp
    ((transposeLinearMapComplex (Fin 6)).comp (exteriorMap L))

/-- The compression preserves complete positivity. -/
theorem exteriorMap_cp (h : IsCPMap L) : IsCPMap (exteriorMap L) :=
  (singleKrausMap_isCPMap _).comp ((h.tensorMapBothLM h).comp (singleKrausMap_isCPMap _))

/-- The same compression preserves complete copositivity. -/
theorem exteriorMap_copositive (h : IsCompletelyCopositiveMap L) :
    IsCompletelyCopositiveMap (exteriorMap L) :=
  (singleKrausMap_isCPMap _).comp_isCompletelyCopositiveMap
    ((h.tensorMapBothLM h).comp_isCPMap (singleKrausMap_isCPMap _))

/-- The dual construction exchanges the two positivity hypotheses. -/
theorem dualExteriorMap_cp (h : IsCompletelyCopositiveMap L) : IsCPMap (dualExteriorMap L) :=
  (singleKrausMap_isCPMap _).comp
    (isCompletelyCopositiveMap_iff_transpose_comp.mp (exteriorMap_copositive h))

/-- Complete positivity of the base map suffices for dual copositivity. -/
theorem dualExteriorMap_copositive (h : IsCPMap L) :
    IsCompletelyCopositiveMap (dualExteriorMap L) :=
  (singleKrausMap_isCPMap _).comp_isCompletelyCopositiveMap (exteriorMap_cp h).transpose_comp

/-- Pure quadratic inputs give ordinary second minors of the original
pure output. The factor two comes from the integral basis. -/
theorem exteriorMap_quadratic (L : Mat 4 →ₗ[ℂ] Mat 4) (x : Fin 4 → ℂ) :
    exteriorMap L (vecMulVec (quadratic x) (star (quadratic x))) =
      (2 : ℂ) • exteriorSquare (L (vecMulVec x (star x))) := by
  rw [exteriorMap, LinearMap.comp_apply, LinearMap.comp_apply,
    singleKrausMap_apply, singleKrausMap_apply, mul_vecMulVec_mul_conjTranspose,
    symmetricEmbedding_mulVec, vecMulVec_vecKronecker, tensorMapBothLM_kronecker,
    conjTranspose_conjTranspose, alternatingColumns_conjTranspose, alternatingColumns_kronecker]
  rfl

/-- No conjugations remain after the matrix transpose on the dual side. -/
theorem dualExteriorMap_apply (L : Mat 4 →ₗ[ℂ] Mat 4) (X : Mat 10) :
    dualExteriorMap L X = complementMatrix * (exteriorMap L X)ᵀ * complementMatrix := by
  rw [dualExteriorMap, LinearMap.comp_apply, singleKrausMap_apply,
    complementMatrix_conjTranspose]
  rfl

/-- The two outputs multiply to a scalar matrix. In particular the
product vanishes exactly at a singular base output. -/
theorem dualExteriorMap_mul_exteriorMap (L : Mat 4 →ₗ[ℂ] Mat 4) (x : Fin 4 → ℂ) :
    dualExteriorMap L (vecMulVec (quadratic x) (star (quadratic x))) *
      exteriorMap L (vecMulVec (quadratic x) (star (quadratic x))) =
        (4 * (L (vecMulVec x (star x))).det) • (1 : Mat 6) := by
  rw [dualExteriorMap_apply, exteriorMap_quadratic, integral_complement_pairing]

/-- Pairing the two outputs reads off the determinant, for arbitrary
complex directions. -/
theorem trace_dualExteriorMap_mul_exteriorMap (L : Mat 4 →ₗ[ℂ] Mat 4) (x : Fin 4 → ℂ) :
    trace (dualExteriorMap L (vecMulVec (quadratic x) (star (quadratic x))) *
      exteriorMap L (vecMulVec (quadratic x) (star (quadratic x)))) =
        24 * (L (vecMulVec x (star x))).det := by
  rw [dualExteriorMap_apply, exteriorMap_quadratic, trace_integral_complement_pairing]

end MatrixPencil
