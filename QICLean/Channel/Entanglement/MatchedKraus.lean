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
open scoped Matrix Kronecker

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

-- The middle filter chooses six oriented pairs. Repeated indices
-- give the four zero rows without a separate padding operation.
private def selected : Fin 10 → Fin 4 × Fin 4 :=
  ![(0, 3), (1, 3), (2, 3), (1, 2), (2, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0)]

private def alternatingRows (p : Pair) : Matrix (Fin 10) (Fin 4 × Fin 4) ℤ :=
  of fun a z =>
    let u := selected a
    lineKraus p.1 u.1 z.1 * lineKraus p.2 u.2 z.2 -
      lineKraus p.1 u.2 z.1 * lineKraus p.2 u.1 z.2

-- Apply the two coordinate selectors before checking the blocks.
private def compressedLeg (p : Pair) : M :=
  of fun a i => ∑ z : Fin 4 × Fin 4,
    let x := inputFilter (symmetricIndex z.1 z.2) i
    if x = 0 then 0 else alternatingRows p a z * x

private theorem compressedLeg_eq (p : Pair) : compressedLeg p = leg p := by
  have hj : middleFilter * (alternatingColumns exteriorPairs)ᵀ =
      (alternatingColumns selected)ᵀ := by decide +kernel
  have h : alternatingRows p =
      (alternatingColumns selected)ᵀ * (lineKraus p.1 ⊗ₖ lineKraus p.2) := by
    ext a z
    rw [alternatingColumns_transpose_mul]
    rfl
  have hs : symmetricEmbedding * inputFilter =
      of fun z i => inputFilter (symmetricIndex z.1 z.2) i := by
    ext z i
    simp [Matrix.mul_apply, symmetricEmbedding, ite_mul]
  rw [leg, exteriorKraus, ← Matrix.mul_assoc middleFilter,
    ← Matrix.mul_assoc middleFilter, hj, ← h, Matrix.mul_assoc, hs]
  ext a i
  rw [compressedLeg, of_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : inputFilter (symmetricIndex z.1 z.2) i = 0 <;> simp [hz]

private def top (p : Pair) (a i : Fin 10) : Bool :=
  if blockIndex a = 2 then true
  else if first blockIndex (a, i) ≠ 0 then compressedLeg p a i == 0
  else if second blockIndex (a, i) = 0 then
    compressedLeg p a i == compressedLeg p (flipTriples i) (flipTriples a)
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
    simpa [top, compressedLeg_eq, ha, hf] using check_top p a i
  overlap p a i hf hs := by
    by_cases ha : blockIndex a = 2
    · have h : ∀ a i, blockIndex a = 2 → first blockIndex (a, i) = 0 →
          blockIndex (flipTriples i) = 2 := by decide +kernel
      rw [leg_zero p a i ha, leg_zero p _ _ (h a i ha hf)]
    simpa [top, compressedLeg_eq, ha, hf, hs] using check_top p a i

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
