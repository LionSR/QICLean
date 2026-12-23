/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Order.DensityMatrix
public import QICLean.Channel.Dilation.GramEffectInterval

/-!
# Compact convex families dominated by a density matrix

A pair `(ρ, W)` with `ρ` a density matrix and `0 ≤ W i ≤ ρ` for every
label is a common Gram factor together with one effect per label. Neither
a sum constraint nor invertibility of `ρ` is required. These pairs form a
compact convex test set for variational problems over a common input.
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.Frobenius

noncomputable section

namespace Matrix

variable {ι : Type*} {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- All density matrices with a family of positive matrices dominated by
the same density matrix. This represents independent effect tests, so
the labels need not describe the outcomes of a single POVM. -/
def densitySubstateFamilies (d : ℕ) (ι : Type*) :
    Set (Matrix (Fin d) (Fin d) ℂ × (ι → Matrix (Fin d) (Fin d) ℂ)) :=
  {X | X.1 ∈ densityMatrices d ∧ ∀ i, X.2 i ∈ Set.Icc 0 X.1}

/-- A density and dominated family admit a common Gram realization on the
rank-sized reference. The trace condition is on the Gram, not on the
individual effects. -/
theorem mem_densitySubstateFamilies_iff_rank_gram (X : Mat × (ι → Mat)) :
    X ∈ densitySubstateFamilies d ι ↔
      ∃ (B : Matrix (Fin X.1.rank) (Fin d) ℂ)
        (E : ι → Matrix (Fin X.1.rank) (Fin X.1.rank) ℂ),
        Bᴴ * B = X.1 ∧ (Bᴴ * B).trace = 1 ∧
          ∀ i, E i ∈ Set.Icc 0 1 ∧ Bᴴ * E i * B = X.2 i := by
  constructor
  · intro hX
    obtain ⟨B, _, hB, _, E, hE, _⟩ :=
      hX.1.1.exists_common_rank_gram_effects X.2 hX.2
    exact ⟨B, E, hB, hB.symm ▸ hX.1.2, hE⟩
  · rintro ⟨B, E, hB, ht, hE⟩
    refine ⟨⟨hB ▸ posSemidef_conjTranspose_mul_self B, ?_⟩, fun i ↦ ?_⟩
    · simpa only [hB] using ht
    · simpa only [hB] using
        (mem_Icc_gram_iff_exists_effect B (X.2 i)).2 ⟨E i, (hE i).1, (hE i).2⟩

/-- Convex combinations preserve the shared order bounds and trace
normalization. -/
theorem convex_densitySubstateFamilies : Convex ℝ (densitySubstateFamilies d ι) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨densityMatrices_isConvex hX.1 hY.1 ha hb hab, fun i ↦ ?_⟩
  have haC : (0 : ℂ) ≤ (a : ℂ) := by exact_mod_cast ha
  have hbC : (0 : ℂ) ≤ (b : ℂ) := by exact_mod_cast hb
  have hX0 := Matrix.nonneg_iff_posSemidef.mp ((hX.2 i).1)
  have hY0 := Matrix.nonneg_iff_posSemidef.mp ((hY.2 i).1)
  have hXd := Matrix.le_iff.mp ((hX.2 i).2)
  have hYd := Matrix.le_iff.mp ((hY.2 i).2)
  change 0 ≤ a • X.2 i + b • Y.2 i ∧
    a • X.2 i + b • Y.2 i ≤ a • X.1 + b • Y.1
  refine ⟨Matrix.nonneg_iff_posSemidef.mpr ?_, Matrix.le_iff.mpr ?_⟩
  · exact_mod_cast (hX0.smul haC).add (hY0.smul hbC)
  · have heq : a • X.1 + b • Y.1 - (a • X.2 i + b • Y.2 i) =
        a • (X.1 - X.2 i) + b • (Y.1 - Y.2 i) := by
      rw [smul_sub, smul_sub]
      abel
    rw [heq]
    exact_mod_cast (hXd.smul haC).add (hYd.smul hbC)

/-- The set is nonempty in positive system dimension. Zero substates
can be used regardless of how many tests are requested. -/
theorem densitySubstateFamilies_nonempty (hd : 0 < d) :
    (densitySubstateFamilies d ι).Nonempty := by
  obtain ⟨ρ, hρ⟩ := densityMatrices_nonempty hd
  exact ⟨(ρ, fun _ ↦ 0), hρ, fun _ ↦ ⟨le_rfl, hρ.1.nonneg⟩⟩

/-- Positivity, domination, and normalization are closed conditions in
the matrix-entry topology. -/
theorem isClosed_densitySubstateFamilies : IsClosed (densitySubstateFamilies d ι) := by
  have heq : densitySubstateFamilies d ι = Prod.fst ⁻¹' densityMatrices d ∩
      ⋂ i : ι, ({X : Mat × (ι → Mat) | (X.2 i).PosSemidef} ∩
        {X : Mat × (ι → Mat) | (X.1 - X.2 i).PosSemidef}) := by
    ext X
    simp only [densitySubstateFamilies, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Icc, Matrix.le_iff, sub_zero]
  rw [heq]
  refine (densityMatrices_isCompact.isClosed.preimage continuous_fst).inter
    (isClosed_iInter fun i ↦ ?_)
  have hc : Continuous (fun X : Mat × (ι → Mat) ↦ X.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact (isClosed_setOfPred_posSemidef.preimage hc).inter
    (isClosed_setOfPred_posSemidef.preimage (continuous_fst.sub hc))

/-- The substate-family test set is compact, also when the family is
empty. Each substate has trace bounded by the trace-one density. -/
theorem isCompact_densitySubstateFamilies : IsCompact (densitySubstateFamilies d ι) := by
  let _ : ProperSpace Mat := FiniteDimensional.proper_rclike ℂ _
  let K : Set Mat := {W | W.PosSemidef ∧ ‖W.trace‖ ≤ 1}
  have hc : Continuous (fun W : Mat ↦ ‖W.trace‖) :=
    (continuous_id.matrix_trace (n := Fin d)).norm
  have hclosed : IsClosed K := isClosed_setOfPred_posSemidef.inter (isClosed_le hc continuous_const)
  have hK : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded hclosed (posSemidef_trace_bounded_isBounded 1)
  refine (densityMatrices_isCompact.prod (isCompact_univ_pi fun _ : ι ↦ hK)).of_isClosed_subset
    isClosed_densitySubstateFamilies ?_
  intro X hX
  refine ⟨hX.1, fun i _ ↦ ?_⟩
  have hpos := Matrix.nonneg_iff_posSemidef.mp ((hX.2 i).1)
  refine ⟨hpos, ?_⟩
  have htr := (Complex.nonneg_iff.mp (Matrix.le_iff.mp ((hX.2 i).2)).trace_nonneg).1
  rw [Matrix.trace_sub, Complex.sub_re, hX.1.2] at htr
  change ‖(X.2 i).trace‖ ≤ 1
  have hnorm : ‖(X.2 i).trace‖ = (X.2 i).trace.re := by
    simpa only [Complex.ofReal_re] using
      congrArg Complex.re (Complex.norm_of_nonneg' hpos.trace_nonneg)
  rw [hnorm]
  simpa using sub_nonneg.mp htr

end Matrix
