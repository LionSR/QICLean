/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.PPTSquare
public import QICLean.Channel.Entanglement.Conjectures

/-!
# The PPT squared statements are equivalent

Failure for a rectangular pair forces failure for a single channel
in every dimension meeting the two-sector bound. Zero-dimensional
cases are handled at the level of arbitrary linear maps.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace QuantumInfo

variable {a b c d : ℕ}
local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {E : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
  {F : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ}

/-- The zero map breaks entanglement in all dimensions. -/
theorem _root_.Matrix.isEntanglementBreaking_zero :
    IsEntanglementBreaking (0 : Mat a →ₗ[ℂ] Mat b) := by
  intro r X _
  have hz : tensorMapId (0 : Mat a →ₗ[ℂ] Mat b) X = 0 := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [tensorMapId_apply]
  rw [hz]
  simpa using isSeparable_kronecker (A := (0 : Mat b)) (B := (0 : Mat r))
    PosSemidef.zero PosSemidef.zero

/-- A failure of entanglement breaking for two PPT maps yields a single
trace-preserving counterexample at any admissible dimension. -/
theorem exists_pptChannel_not_entanglementBreaking_square
    (hd : pptSquareDim a b c ≤ d) (hE : IsCPMap E) (hE' : IsCompletelyCopositiveMap E)
    (hF : IsCPMap F) (hF' : IsCompletelyCopositiveMap F)
    (hbad : ¬ IsEntanglementBreaking (F.comp E)) :
    ∃ L : Mat d →ₗ[ℂ] Mat d, IsChannel L ∧ IsCompletelyCopositiveMap L ∧
      ¬ IsEntanglementBreaking (L.comp L) := by
  have hb : 0 < b := by
    by_contra! h
    obtain rfl : b = 0 := by omega
    have hz : E = 0 := Subsingleton.elim _ _
    exact hbad (by rw [hz, LinearMap.comp_zero]; exact isEntanglementBreaking_zero)
  have hc : 0 < c := by
    by_contra! h
    obtain rfl : c = 0 := by omega
    have hz : F.comp E = 0 := Subsingleton.elim _ _
    exact hbad (by rw [hz]; exact isEntanglementBreaking_zero)
  obtain ⟨L, R, Z, hL, hL', heq⟩ := exists_pptChannel_square hb hc hd hE hE' hF hF'
  refine ⟨L, hL, hL', fun h => hbad ?_⟩
  rw [← heq]
  exact (singleKrausMap_isCPMap Z).isPositiveMap.comp_isEntanglementBreaking
    (h.comp_isCPMap (singleKrausMap_isCPMap R))

/-- The channel-only form of the PPT squared question in one dimension. -/
def PPTChannelSquare (d : ℕ) : Prop :=
  ∀ L : Mat d →ₗ[ℂ] Mat d, IsChannel L → IsCompletelyCopositiveMap L →
    IsEntanglementBreaking (L.comp L)

/-- A single fixed-dimension channel assertion controls all rectangular
compositions fitting that dimension. -/
theorem entanglementBreaking_comp_of_pptChannelSquare (h : PPTChannelSquare d)
    (hd : pptSquareDim a b c ≤ d) (hE : IsCPMap E) (hE' : IsCompletelyCopositiveMap E)
    (hF : IsCPMap F) (hF' : IsCompletelyCopositiveMap F) :
    IsEntanglementBreaking (F.comp E) := by
  by_contra hn
  obtain ⟨L, hL, hL', hbad⟩ :=
    exists_pptChannel_not_entanglementBreaking_square hd hE hE' hF hF' hn
  exact hbad (h L hL hL')

/-- The two-map statement follows already from the restriction to squares
of trace-preserving maps. -/
theorem pptSquaredCompositionConjecture_of_pptChannelSquare
    (h : ∀ d, PPTChannelSquare d) : PPTSquaredCompositionConjecture :=
  fun a b c _ _ => entanglementBreaking_comp_of_pptChannelSquare
    (h (pptSquareDim a b c)) le_rfl

/-- Converse in Christandl--Müller-Hermes--Wolf, Section 4.1, with the
dimension-sensitive channel reduction. -/
theorem pptSquaredCompositionConjecture_of_pptSquaredConjecture (h : PPTSquaredConjecture) :
    PPTSquaredCompositionConjecture :=
  pptSquaredCompositionConjecture_of_pptChannelSquare fun d L hL => h d L hL.cp

/-- The two published formulations are equivalent. -/
theorem pptSquaredConjecture_iff_pptSquaredCompositionConjecture :
    PPTSquaredConjecture ↔ PPTSquaredCompositionConjecture :=
  ⟨pptSquaredCompositionConjecture_of_pptSquaredConjecture,
    pptSquaredConjecture_of_pptSquaredCompositionConjecture⟩

/-- It suffices to test trace-preserving maps. -/
theorem pptSquaredConjecture_iff_forall_pptChannelSquare :
    PPTSquaredConjecture ↔ ∀ d, PPTChannelSquare d :=
  ⟨fun h d L hL => h d L hL.cp, fun h =>
    pptSquaredConjecture_of_pptSquaredCompositionConjecture
      (pptSquaredCompositionConjecture_of_pptChannelSquare h)⟩

end QuantumInfo
