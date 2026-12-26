/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Party.Sheet.Defs
public import QICLean.ManyBody.Sites.ThreeRegion.Birth
public import Mathlib.Logic.Equiv.Set

/-!
# The basis of a party of a sheet, read on regions of sites

The basis of a party `p` of a sheet is the configurations of the sites owned by `p`. When these
sites are described by a predicate, or split into two disjoint regions, the basis is read as the
configurations of that region, or as the pairs of configurations of the two regions
(`Sheet.regionEquiv`, `Sheet.splitEquiv`); both are relabellings of sites and involve no cast.
These are the coordinates in which the births, deaths and exchange corrections of a sheet act
at their parties: the manuscript compares vectors in their canonical site coordinates while
specifying the owners of the registers separately.

Two sheets in which a party owns the same sites give that party the same basis up to such a
relabelling, and the identification of the two bases along the equality of the systems is that
relabelling (`Sheet.cast_system_eq_regionEquiv`).

## Main definitions

* `QuantumCircuit.Party.Sheet.regionEquiv`, `QuantumCircuit.Party.Sheet.splitEquiv`,
  `QuantumCircuit.Party.Sheet.complSplitEquiv`: a party's basis read on regions.
* `QuantumCircuit.Party.Sheet.birthEquivP`, `QuantumCircuit.Party.Sheet.birthEquivP'`,
  `QuantumCircuit.Party.Sheet.birthEquivQ`: the bases of `P∘` and `Q∘` around a birth whose
  environment `E` may contain sites of `P∘`.

## Main results

* `QuantumCircuit.Party.Sheet.configBirthOp_apply_changeOwner`: the canonical map of a birth in
  the coordinates of the parties; `QuantumCircuit.Party.Sheet.forall_mem_environment_iff` reads
  the agreement on the environment party by party.

## References

* Polynomial-PEPS manuscript (September 24, 2026), `05-frames.tex`, lines 13–18 (sheets) and
  94–96 (canonical site and sheet coordinates); the canonical map of a birth, Lemma 6.5,
  lines 413–426.
-/

@[expose] public section

open Matrix ManyBody

namespace QuantumCircuit.Party

namespace Sheet

variable {ι P : Type} [Fintype ι] [DecidableEq P] (q : ℕ) (S : Sheet ι P)

/-- **The basis of a party read on a region.** If the sites owned by `p` are those satisfying
`a`, the basis of `p` is the configurations of these sites. -/
def regionEquiv (p : P) (a : ι → Prop) (h : ∀ x, S.owner x = p ↔ a x) :
    S.system q p ≃ ({x // a x} → Fin q) where
  toFun z v := z ⟨v.val, (mem_blockPreimage_singleton _).mpr ((h v.val).mpr v.property)⟩
  invFun c v := c ⟨v.val, (h v.val).mp ((mem_blockPreimage_singleton _).mp v.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The region coordinates of a basis element. -/
@[simp] theorem regionEquiv_apply (p : P) (a : ι → Prop) (h : ∀ x, S.owner x = p ↔ a x)
    (z : S.system q p) (v : {x // a x}) :
    S.regionEquiv q p a h z v = z ⟨v.val, (mem_blockPreimage_singleton _).mpr ((h
      v.val).mpr v.property)⟩ :=
  rfl

/-- The basis element of given region coordinates. -/
@[simp] theorem regionEquiv_symm_apply (p : P) (a : ι → Prop) (h : ∀ x, S.owner x = p ↔ a x)
    (c : {x // a x} → Fin q) (v : {x // x ∈ blockPreimage S.owner {p}}) :
    (S.regionEquiv q p a h).symm c v =
      c ⟨v.val, (h v.val).mp ((mem_blockPreimage_singleton _).mp v.property)⟩ :=
  rfl

/-- **The basis of a party read on two regions.** If the sites owned by `p` are those satisfying
`a` or `b`, never both, the basis of `p` is the pairs of configurations of the two regions. -/
def splitEquiv (p : P) (a b : ι → Prop) [DecidablePred a] (h : ∀ x, S.owner x = p ↔ a x ∨ b x)
    (hab : ∀ x, a x → ¬b x) : S.system q p ≃ ({x // a x} → Fin q) × ({x // b x} → Fin q) where
  toFun z := (fun v ↦ z ⟨v.val, (mem_blockPreimage_singleton _).mpr ((h v.val).mpr (Or.inl
    v.property))⟩,
    fun v ↦ z ⟨v.val, (mem_blockPreimage_singleton _).mpr ((h v.val).mpr (Or.inr v.property))⟩)
  invFun c v := if hv : a v.val then c.1 ⟨v.val, hv⟩ else
    c.2 ⟨v.val, ((h v.val).mp ((mem_blockPreimage_singleton _).mp v.property)).resolve_left hv⟩
  left_inv z := by
    funext v
    by_cases hv : a v.val <;> simp [hv]
  right_inv c := by
    refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
    · simp [v.property]
    · exact dite_eq_right fun h' ↦ hab v.val h' v.property

/-- The coordinates on the first region. -/
@[simp] theorem splitEquiv_apply_fst (p : P) (a b : ι → Prop) [DecidablePred a]
    (h : ∀ x, S.owner x = p ↔ a x ∨ b x) (hab : ∀ x, a x → ¬b x) (z : S.system q p)
    (v : {x // a x}) :
    (S.splitEquiv q p a b h hab z).1 v =
      z ⟨v.val, (mem_blockPreimage_singleton _).mpr ((h v.val).mpr (Or.inl v.property))⟩ :=
  rfl

/-- The coordinates on the second region. -/
@[simp] theorem splitEquiv_apply_snd (p : P) (a b : ι → Prop) [DecidablePred a]
    (h : ∀ x, S.owner x = p ↔ a x ∨ b x) (hab : ∀ x, a x → ¬b x) (z : S.system q p)
    (v : {x // b x}) :
    (S.splitEquiv q p a b h hab z).2 v =
      z ⟨v.val, (mem_blockPreimage_singleton _).mpr ((h v.val).mpr (Or.inr v.property))⟩ :=
  rfl

variable {q}

/-- The equality of the bases of a party in two sheets in which it owns the same sites. -/
theorem system_eq_of_owner_iff {S' : Sheet ι P} {p : P} (h : ∀ x, S'.owner x = p ↔ S.owner x = p) :
    S'.system q p = S.system q p := by
  have hD : blockPreimage S'.owner {p} = blockPreimage S.owner {p} := by
    ext x
    simpa using h x
  simp only [system, blockSystem, hD]

/-- **The identification of equal bases is a relabelling of sites.** In two sheets in which a
party owns the same sites, reading a configuration of the first along the equality of the bases
is reading it site by site. -/
theorem cast_system_eq_regionEquiv {S' : Sheet ι P} {p : P}
    (h : ∀ x, S'.owner x = p ↔ S.owner x = p) (e : S'.system q p = S.system q p)
    (y : S'.system q p) :
    cast e y = (S.regionEquiv q p (S.owner · = p) fun _ ↦ Iff.rfl).symm
      (S'.regionEquiv q p (S.owner · = p) h y) := by
  have hD : blockPreimage S'.owner {p} = blockPreimage S.owner {p} := by
    ext x
    simpa using h x
  have key : ∀ (D D' : Finset ι) (hD : D' = D)
      (e : RegionConfig (fun _ : ι ↦ Fin q) D' = RegionConfig (fun _ : ι ↦ Fin q) D)
      (y : RegionConfig (fun _ : ι ↦ Fin q) D'), cast e y = fun v ↦ y ⟨v.val, hD ▸ v.property⟩ := by
    rintro D _ rfl e y
    rfl
  exact key _ _ hD e y

/-! ### Two sheets -/

section TwoSheets

variable (S₁ S₂ : Sheet ι P)

/-- The canonical coordinate of a site on the first of two sheets is read at its owner. -/
theorem twoConfigEquiv_fst_eq (y : Config fun p ↦ S₁.system q p × S₂.system q p) {x : ι} {p : P}
    (h : S₁.owner x = p) :
    (twoConfigEquiv q S₁ S₂ y).1 x = (y p).1 ⟨x, (mem_blockPreimage_singleton _).mpr h⟩ :=
  blockConfigEquiv_apply_of_eq S₁.owner (fun r ↦ (y r).1) h

/-- The canonical coordinate of a site on the second of two sheets is read at its owner. -/
theorem twoConfigEquiv_snd_eq (y : Config fun p ↦ S₁.system q p × S₂.system q p) {x : ι} {p : P}
    (h : S₂.owner x = p) :
    (twoConfigEquiv q S₁ S₂ y).2 x = (y p).2 ⟨x, (mem_blockPreimage_singleton _).mpr h⟩ :=
  blockConfigEquiv_apply_of_eq S₂.owner (fun r ↦ (y r).2) h

end TwoSheets

variable (q) in
/-- **The basis of a party owning every site outside `B`**, read on the sites of `B` it owns and
on the sites outside `B`. -/
def complSplitEquiv [DecidableEq ι] {B : Finset ι} {P₀ : P} (hU : ∀ x ∉ B, S.owner x = P₀) :
    S.system q P₀ ≃ ({x // x ∈ B ∧ S.owner x = P₀} → Fin q) × ComplConfig (fun _ : ι ↦ Fin q) B :=
  S.splitEquiv q P₀ (fun x ↦ x ∈ B ∧ S.owner x = P₀) (· ∉ B)
    (fun x ↦ ⟨fun h ↦ (em (x ∈ B)).imp (⟨·, h⟩) id, fun h ↦ h.elim And.right (hU x)⟩)
    fun _ h hB ↦ hB h.1

/-! ### The coordinates of a birth -/

section Birth

variable [DecidableEq ι] (S : Sheet ι P) {T E : Finset ι} {P₀ Q : P}

omit [Fintype ι] [DecidableEq P] in
/-- After a birth, the sites owned by `Q∘` are those of `T` and those it owned before. -/
theorem changeOwner_owner_eq_iff (x : ι) :
    (S.changeOwner T Q).owner x = Q ↔ x ∈ T ∨ S.owner x = Q := by
  by_cases hx : x ∈ T <;> simp [changeOwner, hx]

omit [Fintype ι] [DecidableEq P] in
/-- In a birth, a party other than `P∘` and `Q∘` keeps its sites. -/
theorem changeOwner_owner_eq_iff_of_ne (hTP : ∀ x ∈ T, S.owner x = P₀) {r : P} (hrQ : r ≠ Q)
    (hrP : r ≠ P₀) (x : ι) : (S.changeOwner T Q).owner x = r ↔ S.owner x = r := by
  by_cases hx : x ∈ T
  · simp [changeOwner, hx, hTP x hx, Ne.symm hrQ, Ne.symm hrP]
  · simp [changeOwner, hx]

variable {S}

omit [Fintype ι] [DecidableEq P] in
/-- A site is owned by `P∘` exactly when it is a site of `E` owned by `P∘`, a site of `T`, or a
site outside `T ∪ E`. -/
theorem owner_eq_iff_of_birth (hTP : ∀ x ∈ T, S.owner x = P₀)
    (hU : ∀ x ∉ T ∪ E, S.owner x = P₀) (x : ι) :
    S.owner x = P₀ ↔ (x ∈ E ∧ S.owner x = P₀) ∨ (x ∈ T ∨ x ∉ T ∪ E) :=
  ⟨fun h ↦ if hE : x ∈ E then Or.inl ⟨hE, h⟩
    else if hT : x ∈ T then Or.inr (Or.inl hT)
    else Or.inr (Or.inr (fun hx ↦ (Finset.mem_union.mp hx).elim hT hE)),
    fun h ↦ h.elim And.right (fun h' ↦ h'.elim (hTP x) (hU x))⟩

/-- The central basis before a birth consists of its environmental sites, the sites of
`T`, and the sites outside `T ∪ E`. -/
def birthEquivP (hTE : Disjoint T E) (hTP : ∀ x ∈ T, S.owner x = P₀)
    (hU : ∀ x ∉ T ∪ E, S.owner x = P₀) :
    S.system q P₀ ≃ ({x // x ∈ E ∧ S.owner x = P₀} → Fin q) ×
      (RegionConfig (fun _ : ι ↦ Fin q) T × ComplConfig (fun _ : ι ↦ Fin q) (T ∪ E)) := by
  have hdis : Disjoint (↑T : Set ι) {x | x ∉ T ∪ E} :=
    Set.disjoint_left.mpr fun x hT hU' ↦ hU' (Finset.mem_union_left E hT)
  let e := (Equiv.Set.union hdis).arrowCongr (Equiv.refl (Fin q))
  exact (S.splitEquiv q P₀ (fun x ↦ x ∈ E ∧ S.owner x = P₀)
    (fun x ↦ x ∈ T ∨ x ∉ T ∪ E) (owner_eq_iff_of_birth hTP hU)
    (fun x hx hb ↦ hb.elim (fun hT ↦ Finset.disjoint_left.mp hTE hT hx.1)
      (fun hU' ↦ hU' (Finset.mem_union_right T hx.1)))).trans
    ((Equiv.refl _).prodCongr (e.trans (Equiv.sumArrowEquivProdArrow _ _ _)))

/-- After a birth to a different party, the central basis retains the same environmental
factor and the sites outside `T ∪ E`. -/
def birthEquivP' (hTE : Disjoint T E) (hQP : Q ≠ P₀)
    (hU : ∀ x ∉ T ∪ E, S.owner x = P₀) :
    (S.changeOwner T Q).system q P₀ ≃ ({x // x ∈ E ∧ S.owner x = P₀} → Fin q) ×
      ComplConfig (fun _ : ι ↦ Fin q) (T ∪ E) :=
  (S.changeOwner T Q).splitEquiv q P₀ (fun x ↦ x ∈ E ∧ S.owner x = P₀)
    (· ∉ T ∪ E) (fun x ↦ by
      by_cases hT : x ∈ T
      · have hE : x ∉ E := Finset.disjoint_left.mp hTE hT
        simp [changeOwner, hT, hE, hQP]
      · by_cases hE : x ∈ E
        · simp [changeOwner, hT, hE]
        · simpa [changeOwner, hT, hE] using hU x (by simp [hT, hE]))
    fun _ hE hU' ↦ hU' (Finset.mem_union_right T hE.1)

/-- The basis of `Q∘` after a birth, read on `T` and on the sites it owned before. -/
def birthEquivQ (hTP : ∀ x ∈ T, S.owner x = P₀) (hQP : Q ≠ P₀) :
    (S.changeOwner T Q).system q Q ≃ RegionConfig (fun _ : ι ↦ Fin q) T × S.system q Q :=
  ((S.changeOwner T Q).splitEquiv q Q (· ∈ T) (S.owner · = Q) S.changeOwner_owner_eq_iff
      fun x hx hQ ↦ hQP (hQ.symm.trans (hTP x hx))).trans
    (Equiv.prodCongr (Equiv.refl _) (S.regionEquiv q Q (S.owner · = Q) fun _ ↦ Iff.rfl).symm)

/-- In a birth, the configurations before and after agree at a party other than `P∘` and `Q∘`
when they agree on the sites it owns. -/
theorem cast_changeOwner_system_iff (hTP : ∀ x ∈ T, S.owner x = P₀) {r : P} (hrQ : r ≠ Q)
    (hrP : r ≠ P₀) (y : Config ((S.changeOwner T Q).system q)) (x : Config (S.system q))
    (e₁ : (S.changeOwner T Q).system q r = S.system q r) :
    cast e₁ (y r) = x r ↔ ∀ v, S.owner v = r →
      blockConfigEquiv (S.changeOwner T Q).owner (fun _ ↦ Fin q) y v =
        blockConfigEquiv S.owner (fun _ ↦ Fin q) x v := by
  have hown := S.changeOwner_owner_eq_iff_of_ne hTP hrQ hrP
  rw [cast_system_eq_regionEquiv S hown, Equiv.symm_apply_eq, funext_iff]
  refine ⟨fun h v hv ↦ ?_, fun h v ↦ ?_⟩
  · rw [blockConfigEquiv_apply_of_eq (S.changeOwner T Q).owner y ((hown v).mpr hv),
      blockConfigEquiv_apply_of_eq S.owner x hv]
    exact h ⟨v, hv⟩
  · have := h v.val v.property
    rwa [blockConfigEquiv_apply_of_eq (S.changeOwner T Q).owner y ((hown v).mpr v.property),
      blockConfigEquiv_apply_of_eq S.owner x v.property] at this

/-- In a birth, the configurations before and after agree on the environment `E` when they agree
at `Q∘` on the sites it owned before, at `P∘` on the sites of `E` it owns, and at every other
party. -/
theorem forall_mem_environment_iff [Fintype P] (hTE : Disjoint T E)
    (hTP : ∀ x ∈ T, S.owner x = P₀) (hU : ∀ x ∉ T ∪ E, S.owner x = P₀) (hQP : Q ≠ P₀)
    (y : Config ((S.changeOwner T Q).system q)) (x : Config (S.system q)) :
    (∀ v ∈ E, blockConfigEquiv (S.changeOwner T Q).owner (fun _ ↦ Fin q) y v =
        blockConfigEquiv S.owner (fun _ ↦ Fin q) x v) ↔
      (birthEquivQ hTP hQP (y Q)).2 = x Q ∧
        (birthEquivP' hTE hQP hU (y P₀)).1 = (birthEquivP hTE hTP hU (x P₀)).1 ∧
        ∀ r ∈ (Finset.univ.erase Q).erase P₀, ∀ v, S.owner v = r →
          blockConfigEquiv (S.changeOwner T Q).owner (fun _ ↦ Fin q) y v =
            blockConfigEquiv S.owner (fun _ ↦ Fin q) x v := by
  set c' := blockConfigEquiv (S.changeOwner T Q).owner (fun _ ↦ Fin q) y
  set c := blockConfigEquiv S.owner (fun _ ↦ Fin q) x
  have hQ : (birthEquivQ hTP hQP (y Q)).2 = x Q ↔ ∀ v, S.owner v = Q → c' v = c v := by
    simp only [birthEquivQ, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
      Equiv.symm_apply_eq, funext_iff, Subtype.forall]
    refine forall₂_congr fun v hv ↦ ?_
    rw [show c' v = _ from blockConfigEquiv_apply_of_eq _ y
        ((S.changeOwner_owner_eq_iff v).mpr (Or.inr hv)),
      show c v = _ from blockConfigEquiv_apply_of_eq S.owner x hv]
    rfl
  have hP : (birthEquivP' hTE hQP hU (y P₀)).1 = (birthEquivP hTE hTP hU (x P₀)).1 ↔
      ∀ v ∈ E, S.owner v = P₀ → c' v = c v := by
    simp only [funext_iff, Subtype.forall]
    refine forall_congr' fun v ↦ Iff.trans (forall_congr' fun ⟨hE, hv⟩ ↦ ?_) and_imp
    have ht : v ∉ T := fun ht ↦ Finset.disjoint_left.mp hTE ht hE
    rw [show c' v = _ from blockConfigEquiv_apply_of_eq _ y
        (show (S.changeOwner T Q).owner v = P₀ by simpa [changeOwner, ht] using hv),
      show c v = _ from blockConfigEquiv_apply_of_eq S.owner x hv]
    rfl
  have mem (v : ι) (hv : S.owner v ≠ P₀) : v ∈ E := by
    by_contra hn
    exact hv (hU v (by simpa [hn] using fun ht ↦ hv (hTP v ht)))
  rw [hQ, hP]
  constructor
  · intro h
    exact ⟨fun v hv ↦ h v (mem v (hv ▸ hQP)), fun v hv _ ↦ h v hv,
      fun r hr v hv ↦ h v (mem v (hv ▸ (Finset.mem_erase.mp hr).1))⟩
  · rintro ⟨h₁, h₂, h₃⟩ v hv
    by_cases hvQ : S.owner v = Q
    · exact h₁ v hvQ
    by_cases hvP : S.owner v = P₀
    · exact h₂ v hv hvP
    · exact h₃ (S.owner v) (by simp [hvQ, hvP]) v rfl

/-- **The canonical map of a birth in the coordinates of the parties.** Its entry between a
configuration after the birth and one before is `Kᴴ K` between their parts on `T` and on the sites
outside `T ∪ E`, read at `Q∘` and `P∘`, when the two configurations agree on the environment `E`.
Source: `05-frames.tex`, lines 413–426. -/
theorem configBirthOp_apply_changeOwner (hTE : Disjoint T E)
    (hTP : ∀ x ∈ T, S.owner x = P₀) (hU : ∀ x ∉ T ∪ E, S.owner x = P₀) (hQP : Q ≠ P₀)
    (σ : SplittingData (fun _ : ι ↦ Fin q) T (T ∪ E))
    (y : Config ((S.changeOwner T Q).system q)) (x : Config (S.system q)) :
    configBirthOp Finset.subset_union_left σ
        (blockConfigEquiv (S.changeOwner T Q).owner (fun _ ↦ Fin q) y)
        (blockConfigEquiv S.owner (fun _ ↦ Fin q) x) =
      (if ∀ v ∈ E, blockConfigEquiv (S.changeOwner T Q).owner (fun _ ↦ Fin q) y v =
          blockConfigEquiv S.owner (fun _ ↦ Fin q) x v then 1 else 0) *
        ((birthKernel σ.V σ.s)ᴴ * birthKernel σ.V σ.s)
          ((birthEquivQ hTP hQP (y Q)).1, (birthEquivP' hTE hQP hU (y P₀)).2)
          (birthEquivP hTE hTP hU (x P₀)).2 := by
  have hy {r : P} {v : ι} (hv : (S.changeOwner T Q).owner v = r) :=
    blockConfigEquiv_apply_of_eq (S.changeOwner T Q).owner y hv
  have hx {r : P} {v : ι} (hv : S.owner v = r) := blockConfigEquiv_apply_of_eq S.owner x hv
  rw [configBirthOp, submatrix_apply, birthOp_eq_submatrix, submatrix_apply, kroneckerMap_apply,
    Matrix.one_apply]
  refine congrArg₂ (· * ·) (if_congr ?_ rfl rfl)
    (congrArg₂ _ (Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_))
      (Prod.ext (funext fun v ↦ hx (hTP v v.property)) (funext fun v ↦ hx (hU v v.property))))
  · refine funext_iff.trans ⟨fun h v hv ↦ ?_, fun h v ↦ ?_⟩
    · exact h ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hv,
        fun ht ↦ Finset.disjoint_left.mp hTE ht hv⟩⟩
    · obtain ⟨hv, ht⟩ := Finset.mem_sdiff.mp v.property
      exact h v ((Finset.mem_union.mp hv).resolve_left ht)
  · exact hy (by simp [changeOwner, v.property])
  · have ht : (v : ι) ∉ T := fun ht ↦ v.property (Finset.mem_union_left _ ht)
    exact hy (by simpa [changeOwner, ht] using hU v v.property)

end Birth

end Sheet

end QuantumCircuit.Party
