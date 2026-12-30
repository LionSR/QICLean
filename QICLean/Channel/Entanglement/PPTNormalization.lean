/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.PPTCompletion

/-!
# Exact normalization of rectangular PPT maps

For `H = E* I` apply the inverse of `√H` on its support and a replacement
channel on the complement. The discarded filter is positive and canonical.
Normalizing right to left moves all trace loss to a single input filter.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {a b c d : ℕ}
local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {E : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
  {F : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ}

/-- A PPT map factors as a single positive input filter followed by
a PPT channel of exactly the same dimensions. This includes singular effects. -/
theorem exists_pptChannel_filter (hb : 0 < b) (hE : IsCPMap E)
    (hE' : IsCompletelyCopositiveMap E) :
    ∃ S : Mat a →ₗ[ℂ] Mat b, IsChannel S ∧ IsCompletelyCopositiveMap S ∧
      S.comp (singleKrausMap (CFC.sqrt (traceAdjointMap E 1))) = E := by
  obtain ⟨ρ, hρ, ht⟩ := exists_posSemidef_trace_one hb
  let H := traceAdjointMap E 1
  have hH : H.PosSemidef := hE.traceAdjointMap.map_posSemidef PosSemidef.one
  let D := hH.supportInvSqrt
  let P := hH.supportProj
  have hP : IsOrthogonalProjection P := ⟨hH.supportProj_isHermitian, hH.supportProj_idem⟩
  let T := E.comp (singleKrausMap D)
  have heff : traceAdjointMap T 1 = P := by
    dsimp only [T, D]
    rw [traceAdjointMap_comp, LinearMap.comp_apply, traceAdjointMap_singleKrausMap,
      singleKrausMap_apply, conjTranspose_conjTranspose, hH.supportInvSqrt_isHermitian.eq]
    exact hH.supportInvSqrt_mul_self_mul_supportInvSqrt
  have htr (X) : trace (T X) = trace (P * X) := by
    rw [← heff, trace_traceAdjointMap_mul, Matrix.one_mul]
  refine ⟨supportCompletion T P ρ,
    supportCompletion_isChannel T P ρ (hE.comp (singleKrausMap_isCPMap D))
      hP.1 hP.2 htr hρ ht,
    supportCompletion_isCompletelyCopositiveMap
      (hE'.comp_isCPMap (singleKrausMap_isCPMap D)) P hρ, ?_⟩
  apply LinearMap.ext
  intro X
  rw [LinearMap.comp_apply, supportCompletion_singleKrausMap T hP ρ hH.supportProj_mul_sqrt]
  dsimp only [T, D]
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply (singleKrausMap _),
    singleKrausMap_comp, hH.supportInvSqrt_mul_sqrt]
  exact hE.apply_compress_of_traceAdjointMap hH.mul_supportProj_self X

/-- A two-map PPT composition factors through two PPT channels with
the original intermediate dimension and just one canonical input filter. -/
theorem exists_pptChannels_filter_comp (hb : 0 < b) (hc : 0 < c)
    (hE : IsCPMap E) (hE' : IsCompletelyCopositiveMap E)
    (hF : IsCPMap F) (hF' : IsCompletelyCopositiveMap F) :
    ∃ (S : Mat a →ₗ[ℂ] Mat b) (T : Mat b →ₗ[ℂ] Mat c),
      IsChannel S ∧ IsCompletelyCopositiveMap S ∧ IsChannel T ∧ IsCompletelyCopositiveMap T ∧
      T.comp (S.comp (singleKrausMap (CFC.sqrt (traceAdjointMap (F.comp E) 1)))) =
        F.comp E := by
  obtain ⟨T, hT, hT', hFT⟩ := exists_pptChannel_filter hc hF hF'
  let V := CFC.sqrt (traceAdjointMap F 1)
  have hV : V.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hv := singleKrausMap_isCPMap V
  obtain ⟨S, hS, hS', hSE⟩ :=
    exists_pptChannel_filter hb (hv.comp hE) (hv.comp_isCompletelyCopositiveMap hE')
  refine ⟨S, T, hS, hS', hT, hT', ?_⟩
  have heq : traceAdjointMap ((singleKrausMap V).comp E) 1 =
      traceAdjointMap (F.comp E) 1 := by
    rw [traceAdjointMap_comp, traceAdjointMap_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, traceAdjointMap_singleKrausMap, singleKrausMap_apply,
      Matrix.mul_one, conjTranspose_conjTranspose, hV.isHermitian.eq]
    exact congrArg (traceAdjointMap E)
      (CFC.sqrt_mul_sqrt_self _ (hF.traceAdjointMap.map_posSemidef PosSemidef.one).nonneg)
  rw [← heq, hSE, ← LinearMap.comp_assoc]
  exact congrArg (fun G => G.comp E) hFT

end Matrix
