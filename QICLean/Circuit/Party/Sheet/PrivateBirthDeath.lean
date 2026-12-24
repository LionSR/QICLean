/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Party.Syntax.Word
public import QICLean.Circuit.Party.Sheet.Defs
public import QICLean.ManyBody.Sites.ThreeRegion.Birth
public import QICLean.Circuit.Party.Sheet.Placement
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.ManyBody.Sites.RegionUnion

/-!
# Births and deaths of a sheet at one party

In Lemma 6.5 of the polynomial-PEPS manuscript the party `Q∘` receiving the sites `T` may be
the party `P∘` that owns them. Then the sheet does not change, and the birth needs no pair
source: the canonical map `𝐁 = 1_E ⊗ Kᴴ K` of the splitting data is supported on the sites
outside the environment `E`, which `P∘` owns, so it is the placement of a contraction at `P∘`.
The death is the same contraction.

## Main results

* `QuantumCircuit.Party.Sheet.exists_privateBirthWord`,
  `QuantumCircuit.Party.Sheet.exists_privateDeathChain`.

## References

* Polynomial-PEPS manuscript (September 24, 2026), proof of Lemma 6.5 `lem:birth`,
  `05-frames.tex`, lines 420–426 (the canonical map) and 445–446 (the two owners agree).
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace QuantumCircuit.Party.Sheet

variable {ι P : Type} [Fintype ι] [DecidableEq ι] [DecidableEq P]
  {q : ℕ} {S : Sheet ι P} {T E : Finset ι} {P₀ : P}

/-- A private birth with a prescribed environment has a local matrix at `P∘` of norm at most one
whose operator is the canonical map of the splitting data. -/
private theorem exists_privateBirthMatrix [Fintype P]
    (hTP : ∀ x ∈ T, S.owner x = P₀) (hU : ∀ x ∉ T ∪ E, S.owner x = P₀)
    (σ : SplittingData (fun _ : ι ↦ Fin q) T (T ∪ E)) :
    ∃ L : Matrix (S.system q P₀) (S.system q P₀) ℂ, ‖L‖ ≤ 1 ∧
      (PartyCircuit.localOp (G := SourceGate) P₀ (fun _ _ ↦ rfl) L).op SourceGate.ev =
        reindex (blockConfigEquiv S.owner (fun _ ↦ Fin q)).symm
          (blockConfigEquiv S.owner (fun _ ↦ Fin q)).symm
          (configBirthOp Finset.subset_union_left σ) := by
  classical
  let X : ι → Type := fun _ ↦ Fin q
  let D := blockPreimage S.owner {P₀}
  have hsub : ((T ∪ E) \ T)ᶜ ⊆ D := by
    intro x hx
    apply (mem_blockPreimage_singleton S.owner).mpr
    by_cases hT : x ∈ T
    · exact hTP x hT
    · exact hU x fun hTE' ↦ (Finset.mem_compl.mp hx) (Finset.mem_sdiff.mpr ⟨hTE', hT⟩)
  have hsup := (isSupportedOn_configBirthOp Finset.subset_union_left σ).mono hsub
  let e := blockConfigEquiv S.owner X
  rcases isEmpty_or_nonempty (Config X) with he | hx
  · let : IsEmpty (Config (S.system q)) := ⟨fun z ↦ he.false (e z)⟩
    let L : Matrix (S.system q P₀) (S.system q P₀) ℂ := 0
    refine ⟨L, ?_, Subsingleton.elim _ _⟩
    simp [L]
  · let x := Classical.choice hx
    have hsites : ∀ _ : ι, Nonempty (Fin q) := fun v ↦ ⟨x v⟩
    obtain ⟨K, hK⟩ := exists_eq_place_of_mem_supportedOperators hsup
    have hn : ‖K‖ ≤ 1 := by
      rw [← @norm_place ι _ _ (fun _ ↦ Fin q) _ D _ hsites K, ← hK]
      exact norm_configBirthOp_le_one Finset.subset_union_left σ
    let ε := blockRegionConfigEquiv S.owner X {P₀}
    let M := reindex ε.symm ε.symm K
    let a := siteEquiv (S.system q) P₀
    let L := reindex a a M
    have hL : ‖L‖ ≤ 1 :=
      (l2_opNorm_reindex_le _ _ _).trans ((l2_opNorm_reindex_le _ _ _).trans hn)
    let w : Word (S.system q) (S.system q) := PartyCircuit.localOp P₀ (fun _ _ ↦ rfl) L
    refine ⟨L, hL, ?_⟩
    change w.op = _
    have hop : w.op = place {P₀} M := by
      dsimp only [w]
      rw [Word.op, PartyCircuit.op_localOp, placeBetween_eq_place]
      congr 1
      ext y z
      change M (a.symm (a y)) (a.symm (a z)) = M y z
      simp
    rw [hop, hK]
    apply (reindex e e).injective
    change reindex (blockConfigEquiv S.owner X) (blockConfigEquiv S.owner X) (place {P₀} M) =
      reindex e e (reindex e.symm e.symm (place D K))
    refine (reindex_blockConfigEquiv_place S.owner (X := X) {P₀} M).trans ?_
    calc
      place D (reindex ε ε M) = place D K :=
        congrArg (place D) ((reindex ε ε).apply_symm_apply K)
      _ = reindex e e (reindex e.symm e.symm (place D K)) :=
        ((reindex e e).apply_symm_apply (place D K)).symm

/-- If the recipient is the central party itself, the canonical birth operator is one
allowed local contraction. The environment may contain sites of the central party.
The contraction leaves the environment fixed. Source: polynomial-PEPS, Lemma 6.5,
`05-frames.tex`, lines 434–446. -/
theorem exists_privateBirthWord [Fintype P]
    (hTP : ∀ x ∈ T, S.owner x = P₀) (hU : ∀ x ∉ T ∪ E, S.owner x = P₀)
    (σ : SplittingData (fun _ : ι ↦ Fin q) T (T ∪ E)) :
    ∃ w : Word (S.system q) (S.system q),
      w.IsAllowed ∧ w.UsesOnly {P₀} ∧ w.sourceCount = 0 ∧
      w.op = reindex (blockConfigEquiv S.owner (fun _ ↦ Fin q)).symm
        (blockConfigEquiv S.owner (fun _ ↦ Fin q)).symm
        (configBirthOp Finset.subset_union_left σ) := by
  obtain ⟨L, hn, hop⟩ := exists_privateBirthMatrix hTP hU σ
  exact ⟨PartyCircuit.localOp P₀ (fun _ _ ↦ rfl) L, Word.isAllowed_localOp _ _ _ hn,
    Set.mem_singleton P₀, rfl, hop⟩

/-- A private death with a prescribed environment is the same allowed local contraction
as the private birth. Its chain has no pair effects. Source: polynomial-PEPS, Lemma 6.5,
`05-frames.tex`, lines 445–446. -/
theorem exists_privateDeathChain [Fintype P]
    (hTP : ∀ x ∈ T, S.owner x = P₀) (hU : ∀ x ∉ T ∪ E, S.owner x = P₀)
    (σ : SplittingData (fun _ : ι ↦ Fin q) T (T ∪ E)) :
    ∃ M : PartyCircuit (ChainGate (P := P)) (S.system q) (S.system q),
      M.IsAllowed chainEv ChainGate.IsAllowed ∧ M.UsesOnly {P₀} ∧
      M.ForallGate (fun _ _ _ g ↦ Sum.isRight g) ∧ M.numGates = 0 ∧
      M.op chainEv = reindex (blockConfigEquiv S.owner (fun _ ↦ Fin q)).symm
        (blockConfigEquiv S.owner (fun _ ↦ Fin q)).symm
        (configBirthOp Finset.subset_union_left σ) := by
  obtain ⟨L, hn, hop⟩ := exists_privateBirthMatrix hTP hU σ
  refine ⟨PartyCircuit.localOp P₀ (fun _ _ ↦ rfl) L, hn, Set.mem_singleton P₀, trivial, rfl, ?_⟩
  simpa only [PartyCircuit.op_localOp] using hop

end QuantumCircuit.Party.Sheet
