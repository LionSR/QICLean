/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Semigroup.ReducibleQDS.Defs
public import QICLean.Channel.FixedPoint.Stationary.SupportInvariance
public import QICLean.Channel.Semigroup.Kernel
public import QICLean.Channel.Semigroup.LindbladForm.GKSLTheorem

/-!
# Fixed Density ↔ Kernel Element (Wolf Proposition 7.6, (1) ↔ (2)) and (1) → (3)

This file proves the equivalence between conditions (1) and (2) of Wolf
Proposition 7.6, and the implication (1) → (3).
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators NNReal MatrixOrder TNOperatorSpace
open Matrix Finset

noncomputable section

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ## (1) ↔ (2): Fixed density ↔ kernel element

This is the simplest equivalence, following directly from the equivalence
`L X = 0 ↔ exp(tL) X = X ∀ t ≥ 0` (Wolf Section 7.1, formalized in `Kernel.lean`).
-/

/-- **(2) → (1)**: A rank-deficient kernel element of `L` is automatically
a fixed point of the semigroup.

**Proof**: Apply `expSemigroup_apply_eq_self_of_generator_apply_eq_zero`. -/
theorem hasRankDeficientFixedDensity_of_hasRankDeficientKernelElement
    {L : Mat →ₗ[ℂ] Mat}
    (h : HasRankDeficientKernelElement L) :
    HasRankDeficientFixedDensity L := by
  obtain ⟨ρ₀, hρ_mem, hρ_rank, hL_zero⟩ := h
  exact ⟨ρ₀, hρ_mem, hρ_rank,
    expSemigroup_apply_eq_self_of_generator_apply_eq_zero L hL_zero⟩

/-- **(1) → (2)**: A rank-deficient fixed density of the semigroup lies in `ker(L)`.

**Proof**: Apply `generator_apply_eq_zero_of_expSemigroup_apply_eq_self`. -/
theorem hasRankDeficientKernelElement_of_hasRankDeficientFixedDensity
    {L : Mat →ₗ[ℂ] Mat}
    (h : HasRankDeficientFixedDensity L) :
    HasRankDeficientKernelElement L := by
  obtain ⟨ρ₀, hρ_mem, hρ_rank, hρ_fix⟩ := h
  exact ⟨ρ₀, hρ_mem, hρ_rank,
    generator_apply_eq_zero_of_expSemigroup_apply_eq_self L hρ_fix⟩

/-- **Wolf Proposition 7.6, (1) ↔ (2)**: A rank-deficient density matrix is
a fixed point of `exp(tL)` for all `t ≥ 0` if and only if it lies in the
kernel of `L`. -/
theorem wolf_prop_7_6_one_iff_two (L : Mat →ₗ[ℂ] Mat) :
    HasRankDeficientFixedDensity L ↔ HasRankDeficientKernelElement L :=
  ⟨hasRankDeficientKernelElement_of_hasRankDeficientFixedDensity,
   hasRankDeficientFixedDensity_of_hasRankDeficientKernelElement⟩

/-! ## (1) → (3): Fixed density → invariant compression

For a fixed density matrix `ρ₀`, every channel `expSemigroup L t` preserves the
support of `ρ₀`. Taking the support projection therefore produces a nontrivial
compression invariant under the whole semigroup.
-/

private lemma not_posDef_of_proj_sandwich_eq_self
    {P ρ : Mat}
    (hP : IsOrthogonalProjection P)
    (hP1 : P ≠ 1)
    (hρ : P * ρ * P = ρ) :
    ¬ ρ.PosDef := by
  refine fun hρ_pd ↦ hP1 (sub_eq_zero.1 (hρ_pd.isUnit.mul_left_eq_zero.1 ?_)).symm
  rw [← hρ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, IsIdempotentElem.one_sub_mul_self hP.2,
    Matrix.zero_mul, Matrix.zero_mul]

/-- **Wolf Proposition 7.6, (1) → (3)**: A rank-deficient fixed density matrix
produces an invariant compression via its support projection. -/
theorem wolf_prop_7_6_one_implies_three
    {L : Mat →ₗ[ℂ] Mat}
    (hGKSL : IsGKSLGenerator L)
    (h : HasRankDeficientFixedDensity L) :
    HasInvariantCompression L := by
  obtain ⟨ρ₀, ⟨hρ, htr⟩, ⟨Q, hQ_nt, hQρ⟩, hρ_fix⟩ := h
  have hρ_ne : ρ₀ ≠ 0 := by
    rintro rfl
    simp at htr
  exact ⟨hρ.supportProj, ⟨hρ.isOrthogonalProjection_supportProj,
    hρ.supportProj_ne_zero_of_ne_zero hρ_ne, hρ.supportProj_ne_one_of_not_posDef
      (not_posDef_of_proj_sandwich_eq_self hQ_nt.1 hQ_nt.2.2 hQρ)⟩, fun t ht ↦
    (Kraus.invariantCompression_of_supportProj_fixed_by_cpMap (hGKSL t ht).cp hρ (hρ_fix t ht)).2⟩

end -- noncomputable section
