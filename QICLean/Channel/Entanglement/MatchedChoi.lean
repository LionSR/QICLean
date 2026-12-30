/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.MatchedKraus
public import QICLean.Channel.Entanglement.BlockWeights

/-!
# An IPT square preserving entanglement in dimension ten

The block coordinates and weights are taken from Tomás Correia,
*A Rational IPT Quantum Channel in Dimension 10 with Entanglement-Breaking
Index Three over Both Real and Complex Scalars*, 2026, § on simultaneous
block symmetrization and two-step folding, doi:10.5281/zenodo.25113569.

The Gram identity is a consequence of the transpose symmetries of the
exterior leg. The weighted completion supplies a positive definite Choi
matrix and two-sided partial-transpose symmetry.
-/

@[expose] public section

open Matrix Kraus ChoiRectangular Kraus.BlockFolding
open scoped Matrix ComplexOrder

namespace MatrixPencil.Line

/-- Every equal-weight pair agrees after the row swap. Every entry on the
lower-weight side of a strict inequality vanishes. -/
theorem matched_compatible :
    WeightCompatible (exponent blockIndex) (intChoi matchedKraus) := by
  apply leg_matches.compatible
  apply outputSymmetric_intChoi
  have h : firstLeg pencilMap = exteriorMap pencilMap := LinearMap.ext exteriorMap_ipt.input
  unfold leg
  rw [intMap_filter, intMap_exteriorKraus, h]
  exact exteriorMap_ipt.filter (complexOfInt_transpose _).symm (complexOfInt_transpose _).symm

/-- The square of a single IPT map on ten levels can preserve entanglement,
even for a positive definite Choi matrix. -/
theorem exists_ipt_square_ten :
    ∃ T : Module.End ℂ (Matrix (Fin 10) (Fin 10) ℂ), (choiMatrix T).PosDef ∧ IsIPTMap T ∧
      ¬ IsEntanglementBreaking (T ^ 2) :=
  exists_ipt_square_of_intChoi (m := fun a => (blockIndex a).val)
    (n := fun a => outside (blockIndex a)) matched_compatible
    (first_add blockIndex) (second_add blockIndex) matched_not_eb

end MatrixPencil.Line
