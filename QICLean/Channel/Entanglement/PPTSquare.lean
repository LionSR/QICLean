/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.PPTComposition
public import QICLean.Channel.Entanglement.PPTPostselection
public import QICLean.Channel.Entanglement.PPTNormalization

/-!
# Dimension-sensitive simulation by a PPT channel square

Choosing between the two-sector constructions gives the smaller of
`max (a+b) c` and `max a (b+c)`. A single-Kraus filter at each end
suffices, even if the original maps are singular or change the trace.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {a b c d : ℕ}
local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {E : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
  {F : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ}

/-- Sufficient square dimension for a PPT composition of shape `a → b → c`. -/
def pptSquareDim (a b c : ℕ) : ℕ :=
  max (max a c) (b + min a c)

/-- The dimension criterion is the disjunction of the two realizations. -/
theorem pptSquareDim_le_iff :
    pptSquareDim a b c ≤ d ↔ (a + b ≤ d ∧ c ≤ d) ∨ (a ≤ d ∧ b + c ≤ d) := by
  unfold pptSquareDim
  omega

/-- The construction saves at least the larger endpoint dimension relative
to three disjoint spaces whenever the internal sector is large enough.
The exact saving is the smaller of `max a c` and `b + min a c`. -/
theorem pptSquareDim_add_saving (a b c : ℕ) :
    pptSquareDim a b c + min (max a c) (b + min a c) = a + b + c := by
  unfold pptSquareDim
  omega

/-- Compared with doubling the largest dimension, either asymmetric
realization is at least as economical. -/
theorem pptSquareDim_le_twice_max (a b c : ℕ) :
    pptSquareDim a b c ≤ 2 * max (max a b) c := by
  unfold pptSquareDim
  omega

/-- The square of a PPT channel realizes any rectangular PPT composition
between local filters as soon as the two-sector dimension fits. -/
theorem exists_pptChannel_square (hb : 0 < b) (hc : 0 < c)
    (hd : pptSquareDim a b c ≤ d) (hE : IsCPMap E) (hE' : IsCompletelyCopositiveMap E)
    (hF : IsCPMap F) (hF' : IsCompletelyCopositiveMap F) :
    ∃ (L : Mat d →ₗ[ℂ] Mat d) (R : Matrix (Fin d) (Fin a) ℂ) (Z : Matrix (Fin c) (Fin d) ℂ),
      IsChannel L ∧ IsCompletelyCopositiveMap L ∧
      (singleKrausMap Z).comp ((L.comp L).comp (singleKrausMap R)) = F.comp E := by
  obtain ⟨A, B, hA, hA', hB, hB', heq⟩ :=
    exists_pptChannels_filter_comp hb hc hE hE' hF hF'
  let C := CFC.sqrt (traceAdjointMap (F.comp E) 1)
  suffices ∃ (L : Mat d →ₗ[ℂ] Mat d) (U : Matrix (Fin d) (Fin a) ℂ)
      (Z : Matrix (Fin c) (Fin d) ℂ), IsChannel L ∧ IsCompletelyCopositiveMap L ∧
      ∀ X, singleKrausMap Z (L (L (singleKrausMap U X))) = B (A X) by
    obtain ⟨L, U, Z, hL, hL', hsim⟩ := this
    refine ⟨L, U * C, Z, hL, hL', ?_⟩
    apply LinearMap.ext
    intro X
    rw [← singleKrausMap_comp]
    simp only [LinearMap.comp_apply, hsim]
    exact DFunLike.congr_fun heq X
  rcases pptSquareDim_le_iff.mp hd with ⟨hab, hcd⟩ | ⟨ha, hbc⟩
  · obtain ⟨L, U, W, hL, hL', _, hw, hsim⟩ :=
      exists_pptChannel_isometric_square (hc.trans_le hcd) hab hcd hA hA' hB hB'
    exact ⟨L, U, Wᴴ, hL, hL', fun X => by rw [hsim, singleKrausMap_retract hw]⟩
  · exact exists_pptChannel_filtered_square hb ha hbc hA hA' hB hB'

end Matrix
