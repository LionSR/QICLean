/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Semigroup.LindbladForm.GKSLTheorem
public import QICLean.Channel.Semigroup.ReducibleQDS.Defs
import QICLean.Channel.Semigroup.ReducibleQDS.FixedDensity
import QICLean.Channel.Semigroup.ReducibleQDS.GeneratorCompression
import QICLean.Channel.FixedPoint.MeanErgodic.Cesaro
import QICLean.Channel.Semigroup.Kernel

/-!
# Reducibility Definition and Full Equivalence (Wolf Proposition 7.6)

This file proves the generator-level characterization of invariant compressions
and the full four-way equivalence of Wolf Proposition 7.6.
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators NNReal MatrixOrder TNOperatorSpace
open Matrix Finset

noncomputable section

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ## Generator-level criterion -/

/-- A QDS has a nontrivial invariant compression iff its generator preserves some
nontrivial compression. -/
theorem isReducibleQDS_iff_generator_preserves_compression
    (L : Mat →ₗ[ℂ] Mat) :
    HasInvariantCompression L ↔
      ∃ P : Mat, IsNontrivialProjection P ∧
        GeneratorPreservesCompression L P := by
  constructor
  · -- Reducible → nontrivial invariant P at generator level
    intro ⟨P, hP_nt, hT⟩
    exact ⟨P, hP_nt,
      generatorPreservesCompression_of_semigroupPreservesCompression hT⟩
  · -- Nontrivial invariant P at generator level → reducible
    intro ⟨P, hP_nt, hgen⟩
    exact ⟨P, hP_nt,
      semigroup_preserves_compression_of_generator hP_nt.1 hgen⟩

/-! ## The full equivalence (Wolf Proposition 7.6) -/

/-- **Wolf Proposition 7.6, (4) → (2)**: Block-upper-triangular Lindblad data
give a rank-deficient density matrix in the kernel of the generator.

The triangular form yields an invariant compression. Choose `t₀ > 0` for
which the fixed-point space of `exp(t₀L)` equals `ker L`; a stationary density
matrix in the invariant compression then lies in `ker L`. -/
theorem hasRankDeficientKernelElement_of_hasBlockUpperTriangularLindblad
    {L : Mat →ₗ[ℂ] Mat}
    (hGKSL : IsGKSLGenerator L)
    (h : HasBlockUpperTriangularLindblad L) :
    HasRankDeficientKernelElement L := by
  obtain ⟨P, hP_nt, hT_pres⟩ :=
    hasInvariantCompression_of_hasBlockUpperTriangularLindblad h
  obtain ⟨t₀, ht₀, hfix⟩ :=
    exists_pos_expSemigroup_fixedPoint_iff_generator_apply_eq_zero L
  have hCh := hGKSL t₀ ht₀.le
  obtain ⟨ρ, hρ_mem, hρ_corner, hρ_fix⟩ :=
    IsPositiveMap.exists_fixed_density_of_preserves_compression
      (expSemigroup L t₀) hCh.pos hCh.tp hP_nt.1 hP_nt.2.1 (hT_pres t₀ ht₀.le)
  exact ⟨ρ, hρ_mem, ⟨P, hP_nt, hρ_corner⟩, (hfix ρ).1 hρ_fix⟩

/-- **Wolf Proposition 7.6, (2) → (4)**: A rank-deficient kernel element of a
GKSL generator yields a block-upper-triangular Lindblad form. -/
theorem hasBlockUpperTriangularLindblad_of_hasRankDeficientKernelElement
    {L : Mat →ₗ[ℂ] Mat}
    (hGKSL : IsGKSLGenerator L)
    (h : HasRankDeficientKernelElement L) :
    HasBlockUpperTriangularLindblad L := by
  apply hasBlockUpperTriangularLindblad_of_hasInvariantCompression hGKSL
  exact wolf_prop_7_6_one_implies_three hGKSL
    (hasRankDeficientFixedDensity_of_hasRankDeficientKernelElement h)

/-- **Wolf Proposition 7.6, (3) ↔ (4)**: For a GKSL generator `L`, the semigroup
preserves a nontrivial compression if and only if the Lindblad data can be
chosen block-upper-triangular. -/
theorem wolf_prop_7_6_three_iff_four
    {L : Mat →ₗ[ℂ] Mat}
    (hGKSL : IsGKSLGenerator L) :
    HasInvariantCompression L ↔ HasBlockUpperTriangularLindblad L :=
  ⟨hasBlockUpperTriangularLindblad_of_hasInvariantCompression hGKSL,
    hasInvariantCompression_of_hasBlockUpperTriangularLindblad⟩

/-- **Wolf Proposition 7.6 (full equivalence)**: For a GKSL generator `L`, the
four reducibility conditions are equivalent. The conclusion records the three
adjacent equivalences in the order printed by Wolf. -/
theorem wolf_prop_7_6_full_equivalence
    {L : Mat →ₗ[ℂ] Mat}
    (hGKSL : IsGKSLGenerator L) :
    (HasRankDeficientFixedDensity L ↔ HasRankDeficientKernelElement L) ∧
      (HasRankDeficientKernelElement L ↔ HasInvariantCompression L) ∧
      (HasInvariantCompression L ↔ HasBlockUpperTriangularLindblad L) := by
  refine ⟨wolf_prop_7_6_one_iff_two L, ?_, wolf_prop_7_6_three_iff_four hGKSL⟩
  constructor
  · intro h2
    exact hasInvariantCompression_of_hasBlockUpperTriangularLindblad
      (hasBlockUpperTriangularLindblad_of_hasRankDeficientKernelElement hGKSL h2)
  · intro h3
    exact hasRankDeficientKernelElement_of_hasBlockUpperTriangularLindblad hGKSL
      (hasBlockUpperTriangularLindblad_of_hasInvariantCompression hGKSL h3)

end -- noncomputable section
