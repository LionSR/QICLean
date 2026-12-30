/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.IntegerKraus
import QICLean.Channel.Entanglement.CoordinateEmbedding

/-!
# Coordinates for two consecutive uses in dimension ten

The block coordinates and weights are taken from Tomás Correia,
*A Rational IPT Quantum Channel in Dimension 10 with Entanglement-Breaking
Index Three over Both Real and Complex Scalars*, 2026, § on simultaneous
block symmetrization and two-step folding, doi:10.5281/zenodo.25113569.

The rows of the input filter use the lexicographic order on the
symmetric pairs. A single integer inverse certificate works at
both ends by transposing and interchanging the two triples.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace MatrixPencil.Line

local notation "M" => Matrix (Fin 10) (Fin 10) ℤ

/-- Input filter in the order of `symmetricPairs`. -/
def inputFilter : M :=
  !![1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 4, 0, -4, 0, 0, 0, 0;
     0, 0, 0, 2, 4, 2, 0, 0, 0, 0;
     1, -2, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -10, -8, -10, 0, 0, 0, 0;
     0, 0, 0, -1, 0, 1, 1, 0, 0, 0;
     0, 0, 0, -4, 0, 4, 0, 1, 0, 0;
     0, 0, 0, -2, 0, -2, 0, 0, 1, 0;
     0, 0, 0, -1, 0, 1, 0, 0, 0, 1]

/-- Twenty-four times the inverse of the input filter. -/
private def recovery : M :=
  !![12, 12, 0, 0, 0, 0, 0, 0, 0, 0;
     12, 0, 0, 0, -12, 0, 0, 0, 0, 0;
     12, -12, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 3, -4, 0, -2, 0, 0, 0, 0;
     0, 0, 0, 10, 0, 2, 0, 0, 0, 0;
     0, 0, -3, -4, 0, -2, 0, 0, 0, 0;
     0, 0, 6, 0, 0, 0, 24, 0, 0, 0;
     0, 0, 24, 0, 0, 0, 0, 24, 0, 0;
     0, 0, 0, -16, 0, -8, 0, 0, 24, 0;
     0, 0, 6, 0, 0, 0, 0, 0, 0, 24]

/-- Interchange the first two blocks of three coordinates. -/
def flipTriples : Fin 10 → Fin 10 :=
  ![3, 4, 5, 0, 1, 2, 6, 7, 8, 9]

/-- Output filter with the two triples exchanged. -/
def outputFilter : M :=
  of fun i j => inputFilter j (flipTriples i)

/-- The signed permutation of six alternating columns followed by zero padding. -/
def middleFilter : Matrix (Fin 10) (Fin 6) ℤ :=
  !![0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, 0, 0;
     0, -1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]

set_option maxRecDepth 8000 in
private theorem input_recovery : inputFilter * recovery = (24 : ℤ) • (1 : M) := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem recovery_output :
    (of fun i j => recovery (flipTriples j) i) * outputFilter = (24 : ℤ) • (1 : M) := by
  decide +kernel

private theorem cast_recovery {A B : M} (h : A * B = (24 : ℤ) • (1 : M)) :
    complexOfInt A * complexOfInt B = (24 : ℂ) • (1 : Matrix (Fin 10) (Fin 10) ℂ) := by
  rw [← complexOfInt_mul, h]
  ext i j
  simp only [complexOfInt, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
  split <;> norm_num

/-- Both coordinate changes can be undone, and the middle filters cancel. -/
theorem filter_retractions :
    ∃ R S : Matrix (Fin 10) (Fin 10) ℂ,
      complexOfInt inputFilter * R = 1 ∧ S * complexOfInt outputFilter = 1 ∧
      complexOfInt middleFilterᵀ * complexOfInt middleFilter = 1 := by
  refine ⟨(24 : ℂ)⁻¹ • complexOfInt recovery,
    (24 : ℂ)⁻¹ • complexOfInt (of fun i j => recovery (flipTriples j) i), ?_, ?_, ?_⟩
  · rw [Matrix.mul_smul, cast_recovery input_recovery, inv_smul_smul₀ (by norm_num)]
  · rw [Matrix.smul_mul, cast_recovery recovery_output, inv_smul_smul₀ (by norm_num)]
  · have h : middleFilterᵀ * middleFilter = 1 := by decide +kernel
    rw [← complexOfInt_mul, h]
    ext i j
    simp [complexOfInt, Matrix.one_apply]

/-- The two-step product still contains the rectangular composition
after the changes of coordinates. -/
theorem not_eb_of_matched_filters
    {E : Matrix (Fin 10) (Fin 10) ℂ →ₗ[ℂ] Matrix (Fin 6) (Fin 6) ℂ}
    {F : Matrix (Fin 6) (Fin 6) ℂ →ₗ[ℂ] Matrix (Fin 10) (Fin 10) ℂ}
    (hne : ¬ IsEntanglementBreaking (F.comp E)) :
    ¬ IsEntanglementBreaking
      (((singleKrausMap (complexOfInt outputFilter)).comp
        (F.comp (singleKrausMap (complexOfInt middleFilterᵀ)))).comp
        ((singleKrausMap (complexOfInt middleFilter)).comp
          (E.comp (singleKrausMap (complexOfInt inputFilter))))) := by
  obtain ⟨R, S, hR, hS, hM⟩ := filter_retractions
  intro hb
  apply hne
  convert (singleKrausMap_isCPMap S).isPositiveMap.comp_isEntanglementBreaking
    (hb.comp_isCPMap (singleKrausMap_isCPMap R)) using 1
  apply LinearMap.ext
  intro X
  simp only [LinearMap.comp_apply, singleKrausMap_retract hR, singleKrausMap_retract hM,
    singleKrausMap_retract hS]

end MatrixPencil.Line
