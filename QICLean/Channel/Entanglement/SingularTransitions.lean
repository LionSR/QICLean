/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.ExteriorMaps
public import QICLean.Channel.Entanglement.ProductChoi

/-!
# A determinant test for a pair of PPT maps

The symmetric and alternating spaces follow the tensor criterion in
OpenAI, *Entanglement with zero distillable secret key in local dimension ten*
(27 September 2026), github.com/openai/math, commit
`adc7f1241b42e322a6451854ab7e4b4c146bf78a` (Apache 2.0).
Here we use integral bases without square roots.
We use just nineteen vanishing determinants in quadratic general
position, or a quantitative inequality permitting nonzero errors.
The intermediate dimension is six.
-/

@[expose] public section

open Matrix
open scoped Matrix Kronecker ComplexOrder

namespace MatrixPencil

local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {L : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}

open ChoiRectangular

/-- First leg, with input transpose to cancel the Choi convention. -/
noncomputable def firstLeg (L : Mat 4 →ₗ[ℂ] Mat 4) : Mat 10 →ₗ[ℂ] Mat 6 :=
  (exteriorMap L).comp (transposeLinearMapComplex (Fin 10))

/-- Second leg, with the complementary permutation incorporated in its adjoint. -/
noncomputable def secondLeg (L : Mat 4 →ₗ[ℂ] Mat 4) : Mat 6 →ₗ[ℂ] Mat 10 :=
  traceAdjointMap (dualExteriorMap L)

/-- The rectangular composition. -/
noncomputable def exteriorComposition (L : Mat 4 →ₗ[ℂ] Mat 4) : Mat 10 →ₗ[ℂ] Mat 10 :=
  (secondLeg L).comp (firstLeg L)

/-- Both legs are PPT whenever the original map is PPT. -/
theorem exteriorLegs_ppt (hc : IsCPMap L) (ht : IsCompletelyCopositiveMap L) :
    (IsCPMap (firstLeg L) ∧ IsCompletelyCopositiveMap (firstLeg L)) ∧
      (IsCPMap (secondLeg L) ∧ IsCompletelyCopositiveMap (secondLeg L)) :=
  ⟨⟨exteriorMap_copositive ht, (exteriorMap_cp hc).comp_transpose⟩,
    (dualExteriorMap_cp ht).traceAdjointMap, (dualExteriorMap_copositive hc).traceAdjointMap⟩

/-- Arbitrary product transitions are trace pairings of the two compressed maps. -/
theorem exteriorComposition_transition (L : Mat 4 →ₗ[ℂ] Mat 4) (u v : Fin 10 → ℂ) :
    productTransition (exteriorComposition L) u v =
      trace (dualExteriorMap L (vecMulVec v (star v)) * exteriorMap L (vecMulVec u (star u))) := by
  change trace (vecMulVec v (star v) * traceAdjointMap (dualExteriorMap L)
    (exteriorMap L (vecMulVec u (star u))ᵀᵀ)) = _
  rw [transpose_transpose, trace_mul_comm, trace_traceAdjointMap_mul, trace_mul_comm]

/-- The measured transition is exactly twenty-four times a determinant. -/
theorem exteriorComposition_quadratic (L : Mat 4 →ₗ[ℂ] Mat 4) (x : Fin 4 → ℂ) :
    productTransition (exteriorComposition L) (quadratic x) (quadratic x) =
      24 * (L (vecMulVec x (star x))).det := by
  rw [exteriorComposition_transition, trace_dualExteriorMap_mul_exteriorMap]

/-- A full-rank pure output certifies a nonzero composition. -/
theorem exteriorComposition_ne_zero {x : Fin 4 → ℂ}
    (h : (L (vecMulVec x (star x))).det ≠ 0) : exteriorComposition L ≠ 0 := by
  intro he
  have hz := exteriorComposition_quadratic L x
  rw [he, productTransition, LinearMap.zero_apply, Matrix.mul_zero, trace_zero] at hz
  exact (mul_ne_zero (by norm_num : (24 : ℂ) ≠ 0) h) hz.symm

/-- Each singular output gives a product vector in the kernel of the
normalized Choi matrix of the composite. -/
theorem exteriorComposition_kernel (hc : IsCPMap L) (ht : IsCompletelyCopositiveMap L)
    {x : Fin 4 → ℂ} (hz : (L (vecMulVec x (star x))).det = 0) :
    choiMatrix (exteriorComposition L) *ᵥ vecKronecker (quadratic x) (quadratic x) = 0 := by
  have hp := exteriorLegs_ppt hc ht
  have hj := (isCPMap_iff_choiMatrix_posSemidef (exteriorComposition L)).mp
    (hp.2.1.comp hp.1.1)
  apply hj.productProbe_eq_zero_iff.mp
  have h := exteriorComposition_quadratic L x
  rw [productTransition_eq, hz, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

variable {ι : Type*} [Fintype ι] {x : ι → Fin 4 → ℂ}

/-- Quantitative criterion allowing approximate singular directions.
No exact kernel constraint or separate nonzero test is needed. -/
theorem exteriorComposition_not_eb_of_gap (x : ι → Fin 4 → ℂ)
    (h : 24 * ∑ i, (L (vecMulVec (x i) (star (x i)))).det.re <
      productGap (quadratic ∘ x) (quadratic ∘ x) * (exteriorComposition L 1).trace.re) :
    ¬ IsEntanglementBreaking (exteriorComposition L) := by
  intro he
  apply h.not_ge
  have hh := he.productGap_mul_trace_le (quadratic ∘ x) (quadratic ∘ x)
  simpa [Function.comp_def, exteriorComposition_quadratic, Complex.mul_re,
    Finset.mul_sum] using hh

/-- Nineteen singular directions with independent quadratic lifts in
each selection of ten suffice for the determinant criterion. -/
theorem exteriorComposition_not_eb (hx : FullSpark (quadratic ∘ x))
    (hn : 19 ≤ Fintype.card ι) (hz : ∀ i, (L (vecMulVec (x i) (star (x i)))).det = 0)
    {z : Fin 4 → ℂ} (he : (L (vecMulVec z (star z))).det ≠ 0) :
    ¬ IsEntanglementBreaking (exteriorComposition L) := by
  apply not_isEntanglementBreaking_of_product_transitions hx hx (by omega)
    (exteriorComposition_ne_zero he)
  intro i
  rw [Function.comp_apply, exteriorComposition_quadratic, hz, mul_zero]

/-- The stronger range exclusion also needs only nineteen directions. -/
theorem exteriorComposition_no_product (hc : IsCPMap L) (ht : IsCompletelyCopositiveMap L)
    (hx : FullSpark (quadratic ∘ x)) (hn : 19 ≤ Fintype.card ι)
    (hz : ∀ i, (L (vecMulVec (x i) (star (x i)))).det = 0)
    {u v : Fin 10 → ℂ}
    (hm : vecKronecker u v ∈ Set.range (choiMatrix (exteriorComposition L)).mulVec) :
    u = 0 ∨ v = 0 := by
  have hp := exteriorLegs_ppt hc ht
  have hj := (isCPMap_iff_choiMatrix_posSemidef (exteriorComposition L)).mp
    (hp.2.1.comp hp.1.1)
  exact (hx.productUnextendible hx (by omega)).no_product_in_range hj.isHermitian
    (fun i => exteriorComposition_kernel hc ht (hz i)) hm

end MatrixPencil
