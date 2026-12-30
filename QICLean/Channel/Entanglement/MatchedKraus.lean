/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.MatchedCoordinates
public import QICLean.Channel.Entanglement.ExteriorKraus
public import QICLean.Channel.Entanglement.BlockFolding
public import QICLean.Channel.Entanglement.LineIntersection

/-!
# Two rectangular families as the constant terms of a square

The block coordinates and weights are taken from Tomás Correia,
*A Rational IPT Quantum Channel in Dimension 10 with Entanglement-Breaking
Index Three over Both Real and Complex Scalars*, 2026, § on simultaneous
block symmetrization and two-step folding, doi:10.5281/zenodo.25113569.

The last four rows vanish identically. Only two shared three-by-three
blocks and one vanishing three-by-three block require arithmetic.
The second family follows by transposing the first and reflecting.
-/

@[expose] public section

open Matrix Kraus Kraus.BlockFolding
open scoped Matrix

namespace MatrixPencil.Line

local notation "Pair" => Fin 6 × Fin 6
local notation "M" => Matrix (Fin 10) (Fin 10) ℤ

/-- Block labels for the partition `3 + 3 + 4`. -/
def blockIndex : Fin 10 → Fin 3 := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 2]

/-- The rectangular family in the new coordinates, extended by zero. -/
def leg (p : Pair) : M := middleFilter * exteriorKraus p * inputFilter

private theorem leg_zero (p : Pair) (a i : Fin 10) (ha : blockIndex a = 2) :
    leg p a i = 0 := by
  have h : ∀ a : Fin 10, blockIndex a = 2 → ∀ i, middleFilter a i == 0 := by
    decide +kernel
  simp only [beq_iff_eq] at h
  simp [leg, Matrix.mul_apply, h a ha]

private def top (p : Pair) (a i : Fin 10) : Bool :=
  if blockIndex a = 2 then true
  else if first blockIndex (a, i) ≠ 0 then leg p a i == 0
  else if second blockIndex (a, i) = 0 then
    leg p a i == leg p (flipTriples i) (flipTriples a)
  else true

set_option maxRecDepth 10000 in
private theorem check_top : ∀ p a i, top p a i = true := by decide +kernel

/-- The two masks agree in the common coordinates. -/
theorem leg_matches : Matches blockIndex flipTriples leg where
  blocks := by decide +kernel
  inv := by unfold Function.Involutive; decide +kernel
  support p a i hf := by
    by_cases ha : blockIndex a = 2
    · exact leg_zero p a i ha
    simpa [top, ha, hf] using check_top p a i
  overlap p a i hf hs := by
    by_cases ha : blockIndex a = 2
    · have h : ∀ a i, blockIndex a = 2 → first blockIndex (a, i) = 0 →
          blockIndex (flipTriples i) = 2 := by decide +kernel
      rw [leg_zero p a i ha, leg_zero p _ _ (h a i ha hf)]
    simpa [top, ha, hf, hs] using check_top p a i

/-- The complement in the dual family precisely implements the reflection
on the six middle coordinates. -/
theorem reflect_leg :
    reflect flipTriples leg = fun p => outputFilter * dualKraus p * middleFilterᵀ := by
  have h : complementMatrix * middleFilterᵀ =
      of fun i j => middleFilter (flipTriples j) i := by decide +kernel
  funext p
  ext a i
  change (middleFilter * exteriorKraus p * inputFilter)ᵀ (flipTriples a) (flipTriples i) = _
  simp only [dualKraus, transpose_mul, Matrix.mul_assoc, h]
  simp only [Matrix.mul_apply, outputFilter, of_apply, transpose_apply]

/-- One square family whose zero-weight entries realize both rectangular legs. -/
def matchedKraus : Pair → M := fold blockIndex flipTriples leg

/-- The two zero masks have a composition which is not entanglement breaking. -/
theorem matched_not_eb :
    ¬ IsEntanglementBreaking ((intMap (zeroMask (second blockIndex) ∘ matchedKraus)).comp
      (intMap (zeroMask (first blockIndex) ∘ matchedKraus))) := by
  rw [matchedKraus, leg_matches.first_mask, leg_matches.second_mask, reflect_leg,
    show leg = fun p => middleFilter * exteriorKraus p * inputFilter from rfl,
    intMap_filter, intMap_filter, intMap_exteriorKraus, intMap_dualKraus]
  exact not_eb_of_matched_filters pencilComposition_not_entanglementBreaking

end MatrixPencil.Line
