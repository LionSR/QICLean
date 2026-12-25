/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.MatrixReindex
public import QICLean.Circuit.Party.Compression.SourceReplacement.CorrectedTerm
public import QICLean.Circuit.Party.Compression.PartialExpansion.Substitution
public import QICLean.Circuit.Party.Compression.PartialExpansion.Residual
public import QICLean.Analysis.TraceNorm.SourceContraction
public import QICLean.Circuit.Party.Compression.SourceReplacement.PreparedMatrix
import QICLean.Circuit.Party.Compression.SourceReplacement.Contraction

/-!
# Corrected source terms as source contractions

In a partial expansion, a label-selective basis substitution vanishes unless its labels are the
labels the branch chooses at the gates of the selected positions
(`SourceCircuit.partialSourceBasisMatrix_eq_ite`). Summing the labels therefore leaves the
corrected source operators at the ket and bra choices of the branches
(`SourceCircuit.correctedSourceTerm_eq_sum_coordinates`). The remaining operators are the
residuals of the branches applied after prepared slots, whatever vectors the selected slots
carry (`SourceCircuit.partialCoordinateBasisMatrix_eq_preparedMatrix`), so the corrected term of
a set of positions is a weighted sum over pairs of branches of source contractions of the
residuals (`SourceCircuit.correctedSourceTerm_eq_sourceContraction`): the selected slots carry
the corrected operators at the labels of the gates, all other slots their exact rank-one
operators.

## Main results

* `QuantumCircuit.Party.SourceCircuit.partialSourceBasisMatrix_eq_ite`,
  `QuantumCircuit.Party.SourceCircuit.correctedSourceTerm_eq_sum_coordinates`.
* `QuantumCircuit.Party.SourceCircuit.partialCoordinateBasisMatrix_eq_preparedMatrix`,
  `QuantumCircuit.Party.SourceCircuit.partialCoordinateBasisMatrix_reindex`.
* `QuantumCircuit.Party.SourceCircuit.correctedSourceTerm_eq_sourceContraction`.

## References

* Polynomial-PEPS manuscript (September 24, 2026), Theorem 5.2, `04-compression.tex`,
  lines 338–434 (equation `eq:compression-subset-expansion`).

Adapted from TNLean, `TNLean/Lattice/Compression/SourceCorrectedContraction.lean`,
`TNLean/Lattice/Compression/SourceCorrectedSlots.lean` and
`TNLean/Lattice/Compression/SourceCorrectedContractionIdentity.lean` (Apache-2.0). Changes: the
input and output coordinates are configurations; the input density of a branch is read on the
blocks along `ManyBody.blockConfigEquiv`.
-/

@[expose] public section

open Matrix ManyBody
open scoped ComplexConjugate

section SubstitutionResidual

namespace QuantumCircuit.Party

variable {P : Type} [DecidableEq P] [Fintype P]

namespace SourceCircuit

variable (A : P → Bool) {X Y : P → Type} [∀ p, Fintype (X p)] [∀ p, DecidableEq (X p)]

/-- The sources of a substituted branch: the kept pair sources of the positions with the
substituted vectors at the chosen labels. -/
private theorem sources_partialWithSources_eq_filterMap : {X Y : P → Type} →
    [∀ p, Fintype (X p)] → [∀ p, DecidableEq (X p)] → (w : SourceCircuit X Y) →
    (η : ∀ e : w.sourceLocations, w.branchLabels e.1 →
      EuclideanSpace ℂ (w.leftBasis e × w.rightBasis e)) → (ξ : Choices A w) →
      (partialWithSources A w η ξ).sources = (sourceOrder w).filterMap fun e ↦
        if h : IsTouched A w e.1 then
          (pairSourceAt w e (η e (choiceAt A w ξ e.1 h))).mapOwner (affectedOwner A)
        else none
  | _, _, _, _, PartyCircuit.done _, _, _ => rfl
  | _, _, _, _, PartyCircuit.gate D hY g, η, ξ => by
    refine Eq.trans ?_ ((congrArg _ (sourceOrder_gate D hY g)).trans (List.filterMap_map ..)).symm
    by_cases h : PreparedGate.IsTouched A D
    · rw [show partialWithSources A (PartyCircuit.gate D hY g : SourceCircuit _ _) η ξ = _ from
        dite_eq_left h, Word.sources_coarsen, Word.sources_onCell]
      erw [PreparedSourceGate.sources_branchWithSources]
      simp only [SourceInventory.mapOwner, SourceInventory.ofSlots, List.ofFn_eq_map,
        List.filterMap_map, List.filterMap_filterMap]
      refine List.filterMap_congr rfl fun i _ ↦ ?_
      let w₀ : SourceCircuit _ _ := PartyCircuit.gate D hY g
      let e₀ : w₀.sourceLocations := ⟨(), i⟩
      refine Eq.trans ?_ (dite_eq_left (c := IsTouched A w₀ e₀.1)
        (t := fun h ↦ (pairSourceAt w₀ e₀ (η e₀ (choiceAt A w₀ ξ e₀.1 h))).mapOwner
          (affectedOwner A)) (e := fun _ ↦ none) h).symm
      rw [Function.comp_apply, PairSource.mapOwner,
        dite_eq_right fun h' ↦ (g.gate.slots.get i).distinct (Subtype.ext h'), Option.bind_some]
      rfl
    · rw [show partialWithSources A (PartyCircuit.gate D hY g : SourceCircuit _ _) η ξ = _ from
        dite_eq_right h]
      exact (List.filterMap_eq_nil_iff.mpr fun i _ ↦ dite_eq_right h).symm
  | _, _, _, _, PartyCircuit.localOp _ _ _, _, _ => by
    rw [show partialWithSources A _ _ _ = Word.coarsen _ _ from rfl, Word.sources_coarsen]
    rfl
  | _, _, _, _, PartyCircuit.localOps _, _, _ => by
    rw [show partialWithSources A _ _ _ = Word.coarsen _ _ from rfl, Word.sources_coarsen]
    rfl
  | _, _, _, _, PartyCircuit.comp c c', η, ξ => by
    rw [partialWithSources_comp, Word.sources_comp]
    refine (congrArg₂ (· ++ ·) (sources_partialWithSources_eq_filterMap c' _ _)
      (sources_partialWithSources_eq_filterMap c _ _)).trans ?_
    rw [sourceOrder_comp]
    erw [List.filterMap_append, List.filterMap_map, List.filterMap_map]
    rfl

/-! ### Words that differ only in the vectors of their sources -/

section Variants

variable {Q : Type} [DecidableEq Q]

/-- Two pair sources with the same endpoints and bases. -/
private def SameShape (s t : PairSource Q) : Prop :=
  ∃ v : EuclideanSpace ℂ (s.leftBasis × s.rightBasis), t = { s with vector := v }

omit [DecidableEq Q] in
/-- Every pair source has its own shape. -/
private theorem sameShape_refl (s : PairSource Q) : SameShape s s := ⟨s.vector, rfl⟩

/-- Inventories of the same shape prepare the same system. -/
private theorem system_eq_of_forall₂ {S T : SourceInventory Q} (h : List.Forall₂ SameShape S T)
    (Z : Q → Type) : S.system Z = T.system Z := by
  induction h with
  | nil => rfl
  | cons hst _ ih =>
    obtain ⟨v, rfl⟩ := hst
    rw [SourceInventory.system_cons, SourceInventory.system_cons, ih]

private theorem heq_addPairMatrix {p q : Q} (hpq : p ≠ q) (α β : Type) [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] {Y₁ Y₂ Y₁' Y₂' : Q → Type} (h : Y₁ = Y₂)
    (h' : Y₁' = Y₂') (C₁ : ∀ s, Matrix (Y₁' s) (Y₁ s) ℂ) (C₂ : ∀ s, Matrix (Y₂' s) (Y₂ s) ℂ)
    (hC : HEq C₁ C₂) : HEq (addPairMatrix hpq α β C₁) (addPairMatrix hpq α β C₂) := by
  subst h h'
  cases hC
  rfl

/-- Running party operations beside the fresh factors of inventories of the same shape. -/
private theorem heq_liftOps {S T : SourceInventory Q} (h : List.Forall₂ SameShape S T)
    {X₁ X₂ X' : Q → Type} (hX : X₁ = X₂) (A₁ : ∀ q, Matrix (X' q) (X₁ q) ℂ)
    (A₂ : ∀ q, Matrix (X' q) (X₂ q) ℂ) (hA : HEq A₁ A₂) :
    HEq (S.liftOps A₁) (T.liftOps A₂) := by
  subst hX
  cases hA
  induction h with
  | nil => rfl
  | @cons s t S T hst hST ih =>
    obtain ⟨v, rfl⟩ := hst
    exact heq_addPairMatrix s.distinct s.leftBasis s.rightBasis (system_eq_of_forall₂ hST _)
      (system_eq_of_forall₂ hST _) _ _ ih

omit [DecidableEq Q] in
/-- Products read through identifications of equal families agree. -/
private theorem heq_submatrix_mul {Z F₁ F₂ G₁ G₂ H₁ H₂ : Q → Type} [i₁ : ∀ q, Fintype (F₁ q)]
    [i₂ : ∀ q, Fintype (F₂ q)] (hF : F₁ = F₂) (hG : G₁ = G₂) (hH : H₁ = H₂)
    (L₁ : ∀ q, Matrix (Z q) (F₁ q) ℂ) (L₂ : ∀ q, Matrix (Z q) (F₂ q) ℂ)
    (M₁ : ∀ q, Matrix (F₁ q) (G₁ q) ℂ) (M₂ : ∀ q, Matrix (F₂ q) (G₂ q) ℂ)
    (c₁ : ∀ q, H₁ q = G₁ q) (c₂ : ∀ q, H₂ q = G₂ q) (hL : HEq L₁ L₂) (hM : HEq M₁ M₂) :
    HEq (fun q ↦ (L₁ q * M₁ q).submatrix id (Equiv.cast (c₁ q)))
      (fun q ↦ (L₂ q * M₂ q).submatrix id (Equiv.cast (c₂ q))) := by
  subst hF hG hH
  cases hL
  cases hM
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  rfl

/-- Words with the same operations whose sources differ only in their vectors, a vector being
allowed to change only at a source whose endpoints are not related by `R`. -/
private inductive Variant (R : Q → Q → Prop) : {X Y : Q → Type} → Word X Y → Word X Y → Prop
  | refl {X Y : Q → Type} (u : Word X Y) : Variant R u u
  | gate {X Y : Q → Type} [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)] {D : Finset Q}
      (hY : ∀ s ∉ D, Y s = X s) (g : SourceGate D X Y)
      (v : EuclideanSpace ℂ (g.leftBasis × g.rightBasis)) (hv : R g.left g.right → v = g.vector) :
      Variant R (PartyCircuit.gate D hY g) (PartyCircuit.gate D hY { g with vector := v })
  | comp {X Y Z : Q → Type} [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)] {u u' : Word X Y}
      {w w' : Word Y Z} :
      Variant R u u' → Variant R w w' →
        Variant R (PartyCircuit.comp u w) (PartyCircuit.comp u' w')

/-- Variants have sources of the same shape. -/
private theorem Variant.forall₂_sources {R : Q → Q → Prop} {X Y : Q → Type} {u u' : Word X Y}
    (h : Variant R u u') : List.Forall₂ SameShape u.sources u'.sources := by
  induction h with
  | refl u => exact List.forall₂_same.mpr fun s _ ↦ sameShape_refl s
  | gate hY g v hv => exact .cons ⟨v, rfl⟩ .nil
  | comp _ _ ihu ihw => exact List.rel_append ihw ihu

/-- **The local part of a word does not read the vectors of its sources.** -/
private theorem Variant.heq_localPartOp {R : Q → Q → Prop} {X Y : Q → Type}
    {u u' : Word X Y} (h : Variant R u u') :
    ∀ [∀ q, DecidableEq (X q)], HEq u.localPartOp u'.localPartOp := by
  induction h with
  | refl u => intro _; rfl
  | gate hY g v hv => intro _; rfl
  | @comp X Y Z _ _ u u' w w' hu hw ihu ihw =>
    intro _
    exact heq_submatrix_mul (system_eq_of_forall₂ hw.forall₂_sources _)
      (by rw [system_eq_of_forall₂ hw.forall₂_sources, system_eq_of_forall₂ hu.forall₂_sources])
      (system_eq_of_forall₂ (List.rel_append hw.forall₂_sources hu.forall₂_sources) _) _ _ _ _
      _ _ ihw (heq_liftOps hw.forall₂_sources (system_eq_of_forall₂ hu.forall₂_sources _) _ _ ihu)

/-- Reading variants on blocks keeps them variants, when merged sources keep their vectors. -/
private theorem Variant.coarsen [Fintype Q] {Q' : Type} [DecidableEq Q'] (f : Q → Q')
    {R : Q → Q → Prop} {R' : Q' → Q' → Prop} (h₁ : ∀ a b, a ≠ b → f a = f b → R a b)
    (h₂ : ∀ a b, R' (f a) (f b) → R a b) {X Y : Q → Type} {u u' : Word X Y}
    (h : Variant R u u') :
    ∀ [∀ q, Fintype (X q)] [∀ q, DecidableEq (X q)],
      Variant R' (Word.coarsen f u) (Word.coarsen f u') := by
  induction h with
  | refl u => intro _ _; exact .refl _
  | gate hY g v hv =>
    intro _ _
    by_cases hf : f g.left = f g.right
    · obtain rfl := hv (h₁ _ _ g.distinct hf)
      exact .refl _
    · change Variant R' (dite _ _ _) (dite _ _ _)
      rw [dite_eq_right hf, dite_eq_right hf]
      exact .gate _ (g.coarse f hf) v fun h ↦ hv (h₂ _ _ h)
  | comp _ _ ihu ihw => intro _ _; exact .comp ihu ihw

/-- Variants beside spectator factors are variants. -/
private theorem Variant.frame (W : Q → Type) [∀ q, Fintype (W q)] [∀ q, DecidableEq (W q)]
    {R : Q → Q → Prop} {X Y : Q → Type} {u u' : Word X Y} (h : Variant R u u') :
    ∀ [∀ q, Fintype (X q)] [∀ q, DecidableEq (X q)],
      Variant R (PartyCircuit.frame W u) (PartyCircuit.frame W u') := by
  induction h with
  | refl u => intro _ _; exact .refl _
  | gate hY g v hv => intro _ _; exact .gate _ (g.frame W) v hv
  | comp _ _ ihu ihw => intro _ _; exact .comp ihu ihw

/-- Variants run on a cell are variants. -/
private theorem Variant.onCell (D : Finset Q) {R : Q → Q → Prop} {X Y : Q → Type}
    [∀ q, Fintype (X q)] [∀ q, DecidableEq (X q)] [∀ q, Fintype (Y q)] [∀ q, DecidableEq (Y q)]
    (hY : ∀ s ∉ D, Y s = X s) {w w' : Word (fun s : ↥D ↦ X s) (fun s : ↥D ↦ Y s)}
    (h : Variant (fun a b ↦ R a.val b.val) w w') :
    Variant R (Word.onCell D hY w) (Word.onCell D hY w') :=
  .comp (.comp (.refl _) ((h.coarsen Subtype.val (fun _ _ hab h ↦ (hab (Subtype.ext h)).elim)
    fun _ _ h ↦ h).frame _)) (.refl _)

/-- Slot preparations with vectors that differ only at slots whose endpoints are not related are
variants. -/
private theorem Variant.prepareSlots {R : Q → Q → Prop} {Z : Q → Type} [∀ q, Fintype (Z q)]
    [∀ q, DecidableEq (Z q)] : (S : SourceInventory Q) → (B : SourceInventory.SlotBases S.length) →
    (η η' : ∀ i, EuclideanSpace ℂ (B.left i × B.right i)) →
    (∀ i, R (S.get i).left (S.get i).right → η' i = η i) →
      Variant R (SourceInventory.prepareSlots S B η Z) (SourceInventory.prepareSlots S B η' Z)
  | [], _, _, _, _ => .refl _
  | _ :: S, B, η, η', h =>
    .comp (Variant.prepareSlots S B.tail (fun i ↦ η i.succ) (fun i ↦ η' i.succ)
      fun i ↦ h i.succ)
      (.gate _ (SourceGate.ofAddPair _ (B.left 0) (B.right 0) (η 0) _) (η' 0) (h 0))

end Variants

/-- A substituted branch is a variant of the branch: only kept vectors change. -/
private theorem variant_partialWithSources : {X Y : P → Type} → [∀ p, Fintype (X p)] →
    [∀ p, DecidableEq (X p)] → (w : SourceCircuit X Y) →
    (η : ∀ e : w.sourceLocations, w.branchLabels e.1 →
      EuclideanSpace ℂ (w.leftBasis e × w.rightBasis e)) →
    (∀ e ξ, A (w.endpoints e).1 = false → A (w.endpoints e).2 = false →
      η e ξ = w.sourceVectorAt e ξ) → (ξ : Choices A w) →
      Variant (fun _ _ ↦ False) (partialWord A w ξ) (partialWithSources A w η ξ)
  | _, _, _, _, PartyCircuit.done _, _, _, _ => .refl _
  | _, _, _, _, PartyCircuit.gate D hY g, η, hη, ξ => by
    by_cases h : PreparedGate.IsTouched A D
    · rw [partialWord_gate_of_isTouched A D hY g h,
        show partialWithSources A (PartyCircuit.gate D hY g : SourceCircuit _ _) η ξ = _ from
          dite_eq_left h]
      refine Variant.coarsen (affectedOwner A)
        (R := fun a b ↦ affectedOwner A a = affectedOwner A b) (fun _ _ _ h ↦ h)
        (fun _ _ h ↦ h.elim) ?_
      refine Variant.onCell D hY (.comp (Variant.prepareSlots _ _ _ _ fun i hi ↦ ?_) (.refl _))
      obtain hne | ⟨hl, hr⟩ := (affectedOwner_eq_iff A _ _).mp hi
      · exact ((g.gate.slots.get i).distinct (Subtype.ext hne)).elim
      · exact hη ⟨(), i⟩ _ hl hr
    · rw [partialWithSources_gate_of_not_isTouched A D hY g h]
      exact .refl _
  | _, _, _, _, PartyCircuit.localOp _ _ _, _, _, _ => .refl _
  | _, _, _, _, PartyCircuit.localOps _, _, _, _ => .refl _
  | _, _, _, _, PartyCircuit.comp c c', η, hη, ξ =>
    .comp (variant_partialWithSources c _ (fun e ξ ↦ hη ⟨Sum.inl e.1, e.2⟩ ξ) ξ.1)
      (variant_partialWithSources c' _ (fun e ξ ↦ hη ⟨Sum.inr e.1, e.2⟩ ξ) ξ.2)

/-- The operator of a residual: the party operations of the local part read through the
identification of the slot system. -/
private theorem op_residualInSlots {Z : P → Type} [∀ p, Fintype (Z p)] [∀ p, DecidableEq (Z p)]
    {Y' : P → Type} [∀ p, Fintype (Y' p)] [∀ p, DecidableEq (Y' p)] (u : Word Z Y')
    (S : SourceInventory P) (B : SourceInventory.SlotBases S.length)
    (e : ∀ p, SourceInventory.slotSystem S B Z p ≃ u.sources.system Z p) :
    (u.residualInSlots S B e).op = piKronecker fun p ↦ (u.localPartOp p).submatrix id (e p) := by
  rw [Word.residualInSlots, Word.op_comp, Word.op_localPart]
  unfold Word.op
  rw [PartyCircuit.op_relabel, PEquiv.mul_toMatrix_toPEquiv]
  rfl

omit [DecidableEq P] [Fintype P] in
/-- Party operations read through identifications of equal families agree. -/
private theorem submatrix_cast_eq_of_heq {Z Y' F₁ F₂ : P → Type} (hF : F₁ = F₂)
    (L₁ : ∀ q, Matrix (Y' q) (F₁ q) ℂ) (L₂ : ∀ q, Matrix (Y' q) (F₂ q) ℂ) (hL : HEq L₁ L₂)
    (c₁ : ∀ q, Z q = F₁ q) (c₂ : ∀ q, Z q = F₂ q) :
    (fun q ↦ (L₁ q).submatrix id (Equiv.cast (c₁ q))) =
      fun q ↦ (L₂ q).submatrix id (Equiv.cast (c₂ q)) := by
  subst hF
  cases hL
  rfl

/-- **The sources of a substituted branch are the common slots with the substituted vectors at
the chosen labels**; no normalization is needed. Source: Theorem 5.2, `04-compression.tex`,
lines 338–417. -/
theorem ofSlots_partialWithSources (w : SourceCircuit X Y)
    (η : ∀ e : w.sourceLocations, w.branchLabels e.1 →
      EuclideanSpace ℂ (w.leftBasis e × w.rightBasis e)) (ξ : Choices A w) :
    SourceInventory.ofSlots (partialSlots A w) (partialSlotBases A w)
        (fun i ↦ η (partialSlotEquiv A w i).val (partialSlotChoice A w ξ i)) =
      (partialWithSources A w η ξ).sources := by
  let v : ∀ e : w.sourceLocations, EuclideanSpace ℂ (w.leftBasis e × w.rightBasis e) :=
    fun e ↦ if h : IsTouched A w e.1 then η e (choiceAt A w ξ e.1 h) else 0
  have hv : (fun i ↦ η (partialSlotEquiv A w i).val (partialSlotChoice A w ξ i)) =
      fun i ↦ v (partialSlotEquiv A w i).val :=
    funext fun i ↦ by
      simp only [v, dite_eq_left
        (isTouched_of_source_endpoint A w _ (partialSlotEquiv A w i).property)]
      rfl
  rw [hv, ofSlots_partialSlots, sources_partialWithSources_eq_filterMap]
  refine List.filterMap_congr rfl fun e _ ↦ ?_
  by_cases h : IsTouched A w e.1
  · simp only [v, dite_eq_left h]
  · rw [dite_eq_right h]
    refine dite_eq_left (not_not.mp fun hne ↦ h ?_)
    exact isTouched_of_source_endpoint A w e
      (((pairSourceAt w e (v e)).affectedOwner_ne_iff A).mp hne)

/-- **The residual of a branch evaluates every substitution of its kept vectors**: preparing the
substituted vectors in the common slots and then applying the residual gives the substituted
branch. Only the vectors at positions with two exterior endpoints must be those of the gates.
Source: Theorem 5.2, `04-compression.tex`, lines 409–434. -/
theorem op_partialResidual_mul_prepareSlots_substituted [∀ p, Fintype (Y p)]
    [∀ p, DecidableEq (Y p)] (w : SourceCircuit X Y)
    (η : ∀ e : w.sourceLocations, w.branchLabels e.1 →
      EuclideanSpace ℂ (w.leftBasis e × w.rightBasis e))
    (hη : ∀ e ξ, A (w.endpoints e).1 = false → A (w.endpoints e).2 = false →
      η e ξ = w.sourceVectorAt e ξ) (ξ : Choices A w) :
    (partialResidual A w ξ).op *
        (SourceInventory.prepareSlots (partialSlots A w) (partialSlotBases A w)
          (fun i ↦ η (partialSlotEquiv A w i).val (partialSlotChoice A w ξ i))
          (blockSystem (affectedOwner A) X)).op =
      Word.op (partialWithSources A w η ξ) := by
  rw [← Word.op_residualInSlots_mul_prepareSlots _ _ _ _ (ofSlots_partialWithSources A w η ξ),
    partialResidual, op_residualInSlots, op_residualInSlots]
  have hv := variant_partialWithSources A w η hη ξ
  congr 2
  exact submatrix_cast_eq_of_heq (system_eq_of_forall₂ hv.forall₂_sources _) _ _
    hv.heq_localPartOp _ _

end SourceCircuit

end QuantumCircuit.Party

end SubstitutionResidual

namespace QuantumCircuit.Party

/-- Summing label-selective coefficients leaves the labels `l`, `l'`. The decidability instances
are arbitrary, so that the identity applies to the instances of its users. -/
private theorem sum_labelBasis_density {I m n : Type} [Fintype I] [DecidableEq I] [Fintype n]
    {L C : I → Type} [∀ i, Fintype (L i)] [∀ i, Fintype (C i)]
    (l l' : ∀ i, L i) [dl : ∀ u : (∀ i, L i), Decidable (u = l)]
    [dl' : ∀ u : (∀ i, L i), Decidable (u = l')] (E : ∀ i, L i → L i → C i → C i → ℂ)
    (K K' : (∀ i, C i) → Matrix m n ℂ) (ρ : Matrix n n ℂ) :
    (∑ u : ∀ i, L i × C i, ∑ v : ∀ i, L i × C i,
      (∏ i, E i (u i).1 (v i).1 (u i).2 (v i).2) •
        ((if (fun i ↦ (u i).1) = l then K (fun i ↦ (u i).2) else 0) * ρ *
          (if (fun i ↦ (v i).1) = l' then K' (fun i ↦ (v i).2) else 0)ᴴ)) =
      ∑ a, ∑ b, (∏ i, E i (l i) (l' i) (a i) (b i)) • (K a * ρ * (K' b)ᴴ) := by
  let : DecidableEq (∀ i, L i) := Classical.decEq _
  obtain rfl : dl = fun u ↦ this u l := Subsingleton.elim _ _
  obtain rfl : dl' = fun u ↦ this u l' := Subsingleton.elim _ _
  let e := Equiv.arrowProdEquivProdArrow I L C
  calc
    _ = ∑ u : (∀ i, L i) × (∀ i, C i), ∑ v : (∀ i, L i) × (∀ i, C i),
      (∏ i, E i (u.1 i) (v.1 i) (u.2 i) (v.2 i)) •
        ((if u.1 = l then K u.2 else 0) * ρ * (if v.1 = l' then K' v.2 else 0)ᴴ) :=
      Fintype.sum_equiv e _ _ fun u ↦ Fintype.sum_equiv e _ _ fun v ↦ rfl
    _ = _ := by
      have h (p q : Prop) [Decidable p] [Decidable q] (M N : Matrix m n ℂ) :
          (if p then M else 0) * ρ * (if q then N else 0)ᴴ =
            if p then if q then M * ρ * Nᴴ else 0 else 0 := by
        split_ifs <;> simp
      simp only [Fintype.sum_prod_type, h, smul_ite, smul_zero]
      simp

variable {P : Type} [DecidableEq P] [Fintype P]

namespace SourceInventory

/-- A zero slot vector prepares nothing. -/
private theorem op_prepareSlots_eq_zero (R : SourceInventory P) (B : SlotBases R.length)
    (η : ∀ i, EuclideanSpace ℂ (B.left i × B.right i)) (X : P → Type) [∀ p, Fintype (X p)]
    [∀ p, DecidableEq (X p)] (i : Fin R.length) (hi : η i = 0) :
    (prepareSlots R B η X).op = 0 := by
  rw [op_prepareSlots]
  ext y x
  simp only [prepMatrix_apply, slotVector_apply, Matrix.zero_apply]
  split_ifs
  · exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; rfl)
  · rfl

end SourceInventory

namespace SourceCircuit

variable (A : P → Bool) {X Y : P → Type}

omit [Fintype P] in
/-- A substitution at positions with an affected endpoint changes no position with two exterior
endpoints. -/
private theorem selectedSourceVectors_exterior (w : SourceCircuit X Y)
    (S : Finset w.sourceLocations)
    (η : ∀ e : w.sourceLocations, w.branchLabels e.1 →
      EuclideanSpace ℂ (w.leftBasis e × w.rightBasis e))
    (hS : ∀ e ∈ S, A (w.endpoints e).1 = true ∨ A (w.endpoints e).2 = true) :
    ∀ e ξ, A (w.endpoints e).1 = false → A (w.endpoints e).2 = false →
      selectedSourceVectors w S η e ξ = w.sourceVectorAt e ξ := by
  intro e ξ hl hr
  have he : e ∉ S := fun h ↦ by simpa [hl, hr] using hS e h
  simp only [selectedSourceVectors, he, ite_false]

/-- A substituted branch reads only the vectors at the labels it chooses at the touched gates. -/
private theorem partialWithSources_congr : {X Y : P → Type} → [∀ p, Fintype (X p)] →
    [∀ p, DecidableEq (X p)] → (w : SourceCircuit X Y) →
    (η θ : ∀ e : w.sourceLocations, w.branchLabels e.1 →
      EuclideanSpace ℂ (w.leftBasis e × w.rightBasis e)) → (ξ : Choices A w) →
    (∀ e (h : IsTouched A w e.1), η e (choiceAt A w ξ e.1 h) = θ e (choiceAt A w ξ e.1 h)) →
      partialWithSources A w η ξ = partialWithSources A w θ ξ
  | _, _, _, _, PartyCircuit.done _, _, _, _, _ => rfl
  | _, _, _, _, @PartyCircuit.gate _ _ _ _ _ _ D hY g, η, θ, ξ, h => by
    by_cases hD : PreparedGate.IsTouched A D
    · change dite _ _ _ = dite _ _ _
      rw [dite_eq_left hD, dite_eq_left hD]
      congr 3
      funext i
      exact h ⟨(), i⟩ hD
    · change dite _ _ _ = dite _ _ _
      rw [dite_eq_right hD, dite_eq_right hD]
  | _, _, _, _, PartyCircuit.localOp _ _ _, _, _, _, _ => rfl
  | _, _, _, _, PartyCircuit.localOps _, _, _, _, _ => rfl
  | _, _, _, _, @PartyCircuit.comp _ _ _ _ _ _ _ c c', _, _, ξ, h =>
    congrArg₂ PartyCircuit.comp
      (partialWithSources_congr c _ _ ξ.1 fun e he ↦ h ⟨Sum.inl e.1, e.2⟩ he)
      (partialWithSources_congr c' _ _ ξ.2 fun e he ↦ h ⟨Sum.inr e.1, e.2⟩ he)

/-- A substituted branch with the zero vector at a chosen label of a touched gate vanishes. -/
private theorem op_partialWithSources_eq_zero : {X Y : P → Type} → [∀ p, Fintype (X p)] →
    [∀ p, DecidableEq (X p)] → (w : SourceCircuit X Y) →
    (η : ∀ e : w.sourceLocations, w.branchLabels e.1 →
      EuclideanSpace ℂ (w.leftBasis e × w.rightBasis e)) → (ξ : Choices A w) →
    (e : w.sourceLocations) → (h : IsTouched A w e.1) → η e (choiceAt A w ξ e.1 h) = 0 →
      Word.op (partialWithSources A w η ξ) = 0
  | _, _, _, _, PartyCircuit.done _, _, _, e, _, _ => Empty.elim e.1
  | _, _, _, _, @PartyCircuit.gate _ _ _ _ _ _ D hY g, η, ξ, e, h, hz => by
    change Word.op (dite _ _ _) = 0
    rw [dite_eq_left (show PreparedGate.IsTouched A D from h), Word.op_coarsen, Word.op_onCell]
    have hb : Word.op (g.gate.branchWithSources (choiceLabel A hY g h ξ)
        fun i ↦ η ⟨(), i⟩ (choiceLabel A hY g h ξ)) = 0 := by
      refine (Word.op_comp _ _).trans ?_
      rw [SourceInventory.op_prepareSlots_eq_zero g.gate.slots g.gate.bases
        (fun i ↦ η ⟨(), i⟩ (choiceLabel A hY g h ξ)) _ e.2 hz, Matrix.mul_zero]
    rw [hb, placeBetween_zero]
    ext
    rfl
  | _, _, _, _, PartyCircuit.localOp _ _ _, _, _, e, _, _ => Empty.elim e.1
  | _, _, _, _, PartyCircuit.localOps _, _, _, e, _, _ => Empty.elim e.1
  | _, _, _, _, @PartyCircuit.comp _ _ _ _ _ _ _ c c', η, ξ, e, h, hz => by
    rw [partialWithSources_comp, Word.op_comp]
    match e, h, hz with
    | ⟨Sum.inl g, i⟩, h, hz =>
      rw [op_partialWithSources_eq_zero c (fun e ↦ η ⟨Sum.inl e.1, e.2⟩) ξ.1 ⟨g, i⟩ h hz,
        Matrix.mul_zero]
    | ⟨Sum.inr g, i⟩, h, hz =>
      rw [op_partialWithSources_eq_zero c' (fun e ↦ η ⟨Sum.inr e.1, e.2⟩) ξ.2 ⟨g, i⟩ h hz,
        Matrix.zero_mul]

variable [∀ p, Fintype (X p)] [∀ p, DecidableEq (X p)]

open Classical in
/-- **A label-selective partial matrix vanishes unless its labels are the choices of the
branch**; otherwise only basis vectors are inserted. Source: Theorem 5.2, `04-compression.tex`,
lines 351–417. -/
theorem partialSourceBasisMatrix_eq_ite (w : SourceCircuit X Y) (S : Finset w.sourceLocations)
    (hS : ∀ e ∈ S, A (w.endpoints e).1 = true ∨ A (w.endpoints e).2 = true)
    (u : SourceBasisChoice w S) (ξ : Choices A w) :
    partialSourceBasisMatrix A w S u ξ =
      if (fun e : S ↦ (u e).1) =
          fun e : S ↦ choiceAt A w ξ e.val.1
            (isTouched_of_source_endpoint A w e.val (hS e.val e.property))
      then partialCoordinateBasisMatrix A w S (fun e ↦ (u e).2) ξ else 0 := by
  split_ifs with hu
  · unfold partialSourceBasisMatrix partialCoordinateBasisMatrix
    rw [partialWithSources_congr A w _ _ ξ fun e h ↦ ?_]
    by_cases he : e ∈ S
    · have hc : choiceAt A w ξ e.1 h = (u ⟨e, he⟩).1 := (congrFun hu ⟨e, he⟩).symm
      simp only [selectedSourceVectors, he, ite_true, labelBasisVectors, coordinateBasisVectors,
        dite_true, hc, ite_true]
    · simp only [selectedSourceVectors, he, ite_false]
  · obtain ⟨e, he⟩ := Function.ne_iff.mp hu
    unfold partialSourceBasisMatrix
    rw [op_partialWithSources_eq_zero A w _ ξ e.val
      (isTouched_of_source_endpoint A w e.val (hS e.val e.property))]
    · ext
      rfl
    · simp only [selectedSourceVectors, e.property, ite_true, labelBasisVectors, dite_true,
        ite_eq_right_iff]
      exact fun h ↦ absurd h.symm he

/-- **Each corrected source operator is read at the labels the branches choose**: different
corrected slots of one gate share its label, and its coefficient occurs once. Source:
Theorem 5.2, `04-compression.tex`, lines 351–417. -/
theorem correctedSourceTerm_eq_sum_coordinates (w : SourceCircuit X Y)
    (S : Finset w.sourceLocations)
    (hS : ∀ e ∈ S, A (w.endpoints e).1 = true ∨ A (w.endpoints e).2 = true)
    (E : ∀ e : w.sourceLocations, w.branchLabels e.1 → w.branchLabels e.1 →
      Matrix (w.leftBasis e × w.rightBasis e) (w.leftBasis e × w.rightBasis e) ℂ)
    (ρ : Matrix (Config X) (Config X) ℂ) :
    correctedSourceTerm w S E ρ =
      ∑ ξ, ∑ ζ, (coefficient A w ξ * conj (coefficient A w ζ)) •
        (∑ u : SelectedSourceCoordinates w S, ∑ v : SelectedSourceCoordinates w S,
          (∏ e : S, E e.val
            (choiceAt A w ξ e.val.1 (isTouched_of_source_endpoint A w e.val (hS e.val e.property)))
            (choiceAt A w ζ e.val.1 (isTouched_of_source_endpoint A w e.val (hS e.val e.property)))
            (u e) (v e)) •
            (partialCoordinateBasisMatrix A w S u ξ * ρ *
              (partialCoordinateBasisMatrix A w S v ζ)ᴴ)) := by
  classical
  rw [correctedSourceTerm_eq_sum_partial A w S hS E ρ]
  refine Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun ζ _ ↦ congrArg (_ • ·) ?_
  have hK (u : SourceBasisChoice w S) := partialSourceBasisMatrix_eq_ite A w S hS u ξ
  have hK' (u : SourceBasisChoice w S) := partialSourceBasisMatrix_eq_ite A w S hS u ζ
  simp only [hK, hK']
  exact sum_labelBasis_density (L := fun e : S ↦ w.branchLabels e.val.1)
    (C := fun e : S ↦ w.leftBasis e.val × w.rightBasis e.val) _ _ (fun e ↦ E e.val)
    (partialCoordinateBasisMatrix A w S · ξ) (partialCoordinateBasisMatrix A w S · ζ) ρ

variable [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)]

/-- **The coordinate-substituted partial matrix is the residual of the branch after prepared
slots**, for every choice of basis vectors; the unselected slots keep their vectors. Source:
Theorem 5.2, `04-compression.tex`, lines 409–434. -/
theorem partialCoordinateBasisMatrix_eq_preparedMatrix (w : SourceCircuit X Y)
    (S : Finset w.sourceLocations)
    (hS : ∀ e ∈ S, A (w.endpoints e).1 = true ∨ A (w.endpoints e).2 = true)
    (u : SelectedSourceCoordinates w S) (ξ : Choices A w) :
    partialCoordinateBasisMatrix A w S u ξ =
      reindex (blockConfigEquiv (affectedOwner A) Y) (blockConfigEquiv (affectedOwner A) X)
        ((partialResidual A w ξ).preparedMatrix (partialSlots A w) (partialSlotBases A w)
          (fun i ↦ selectedSourceVectors w S (coordinateBasisVectors w S u)
            (partialSlotEquiv A w i).val (partialSlotChoice A w ξ i))
          (blockSystem (affectedOwner A) X)) := by
  exact congrArg _ (op_partialResidual_mul_prepareSlots_substituted A w _
    (selectedSourceVectors_exterior A w S (coordinateBasisVectors w S u) hS) ξ).symm

/-- **The substitution at the selected positions is the preparation of basis vectors in the
selected slots**, read through the identification of the selected slots with the positions.
Source: Theorem 5.2, `04-compression.tex`, lines 409–434. -/
theorem partialCoordinateBasisMatrix_reindex (w : SourceCircuit X Y)
    (S : Finset w.sourceLocations)
    (hS : ∀ e ∈ S, A (w.endpoints e).1 = true ∨ A (w.endpoints e).2 = true)
    (u : ∀ i : selectedPartialSlots A w S,
      w.leftBasis (partialSlotEquiv A w i.val).val × w.rightBasis (partialSlotEquiv A w i.val).val)
    (ξ : Choices A w) :
    partialCoordinateBasisMatrix A w S (selectedSourceCoordinateEquiv A w S hS u) ξ =
      reindex (blockConfigEquiv (affectedOwner A) Y) (blockConfigEquiv (affectedOwner A) X)
        ((partialResidual A w ξ).preparedMatrix (partialSlots A w) (partialSlotBases A w)
          (fun i ↦ if h : i ∈ selectedPartialSlots A w S then EuclideanSpace.single (u ⟨i, h⟩) 1
            else partialSlotVector A w ξ i)
          (blockSystem (affectedOwner A) X)) := by
  rw [partialCoordinateBasisMatrix_eq_preparedMatrix A w S hS]
  let B := partialSlotBases A w
  refine congrArg (fun η : ∀ i, EuclideanSpace ℂ (B.left i × B.right i) ↦
    reindex (blockConfigEquiv (affectedOwner A) Y) (blockConfigEquiv (affectedOwner A) X)
      ((partialResidual A w ξ).preparedMatrix (partialSlots A w) B η
        (blockSystem (affectedOwner A) X))) ?_
  funext i
  by_cases hi : i ∈ selectedPartialSlots A w S
  · have he := (mem_selectedPartialSlots A w S i).mp hi
    have hc := selectedSourceCoordinateEquiv_apply A w S hS u ⟨i, hi⟩
    simp only [selectedSourceVectors, he, ite_true, coordinateBasisVectors, dite_true, hi]
    exact congrArg (fun z ↦ EuclideanSpace.single z (1 : ℂ)) hc
  · have he := mt (mem_selectedPartialSlots A w S i).mpr hi
    rw [dite_eq_right hi]
    simp only [selectedSourceVectors, he, ite_false, partialSlotVector]

/-- **The corrected term of a set of positions is the partial-branch sum of source contractions
of the residuals**: for every affected set meeting each selected position, the selected slots
carry the corrected operators at the labels of the branches, all other slots the rank-one
operators of their vectors. Source: Theorem 5.2, `04-compression.tex`, lines 338–434. -/
theorem correctedSourceTerm_eq_sourceContraction (w : SourceCircuit X Y)
    (S : Finset w.sourceLocations)
    (hS : ∀ e ∈ S, A (w.endpoints e).1 = true ∨ A (w.endpoints e).2 = true)
    (E : ∀ e : w.sourceLocations, w.branchLabels e.1 → w.branchLabels e.1 →
      Matrix (w.leftBasis e × w.rightBasis e) (w.leftBasis e × w.rightBasis e) ℂ)
    (ρ : Matrix (Config X) (Config X) ℂ) :
    correctedSourceTerm w S E ρ =
      ∑ ξ, ∑ ζ, (coefficient A w ξ * conj (coefficient A w ζ)) •
        reindex (blockConfigEquiv (affectedOwner A) Y) (blockConfigEquiv (affectedOwner A) Y)
          (sourceContraction
            (fun z ↦ (partialResidual A w ξ).preparedDensityCoefficient (partialSlots A w)
              (partialSlotBases A w) (blockSystem (affectedOwner A) X)
              (fun _ a ↦ EuclideanSpace.single a 1) (fun _ a ↦ EuclideanSpace.single a 1)
              (fun _ a ↦ EuclideanSpace.single a 1) (fun _ a ↦ EuclideanSpace.single a 1)
              (partialResidual A w ζ)
              (reindex (blockConfigEquiv (affectedOwner A) X).symm
                (blockConfigEquiv (affectedOwner A) X).symm ρ)
              (fun i ↦ (z i).1) (fun i ↦ (z i).2))
            (fun i ↦ if i ∈ selectedPartialSlots A w S then
                E (partialSlotEquiv A w i).val
                  (partialSlotChoice A w ξ i) (partialSlotChoice A w ζ i)
              else vecMulVec (fun a ↦ partialSlotVector A w ξ i a)
                (fun a ↦ conj (partialSlotVector A w ζ i a)))) := by
  classical
  rw [correctedSourceTerm_eq_sum_coordinates A w S hS]
  refine Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun ζ _ ↦ congrArg (_ • ·) ?_
  rw [Word.sourceContraction_preparedDensityCoefficient_selected (partialSlots A w)
    (partialSlotBases A w) (blockSystem (affectedOwner A) X) (partialSlotVector A w ξ)
    (partialSlotVector A w ζ) (selectedPartialSlots A w S)
    (fun i ↦ E (partialSlotEquiv A w i).val (partialSlotChoice A w ξ i) (partialSlotChoice A w ζ i))
    (partialResidual A w ξ) (partialResidual A w ζ)]
  rw [← Matrix.coe_reindexLinearEquiv ℂ ℂ, map_sum]
  symm
  refine Fintype.sum_equiv (selectedSourceCoordinateEquiv A w S hS) _ _ fun a ↦ ?_
  rw [map_sum]
  refine Fintype.sum_equiv (selectedSourceCoordinateEquiv A w S hS) _ _ fun b ↦ ?_
  rw [LinearEquiv.map_smul, partialCoordinateBasisMatrix_reindex,
    partialCoordinateBasisMatrix_reindex, reindex_mul_mul_conjTranspose,
    Matrix.coe_reindexLinearEquiv]
  congr 1
  refine Fintype.prod_equiv (selectedPartialSlotEquiv A w S hS) _ _ fun i ↦ ?_
  rw [selectedSourceCoordinateEquiv_apply, selectedSourceCoordinateEquiv_apply]
  rfl

end SourceCircuit

end QuantumCircuit.Party
