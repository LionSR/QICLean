/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Enumerations listing a subset first and finite union bounds

Every finite type has an enumeration by `Fin (Fintype.card α)` whose first `|S|` indices list a
given finite subset `S` (`Finset.exists_equiv_val_lt_card_iff_mem`).

Also includes the inclusion–exclusion union-coefficient bound
`Finset.norm_sum_powerset_biUnion_sign_le_two_pow` for marked finite families, auxiliary to ALVV,
arXiv:1602.08828v2, `thm:cluster-approx`, lines 1270–1291 and 1935–1968. The false printed spatial
approximation estimate remains distinct; see
https://sirui-lu.com/TNLean/paper-gaps/alvv16_cluster_approximation.pdf.

Moved from TNLean, `TNLean/Algebra/FinsetEnumeration.lean` at commit `49b78ed821`
(Apache-2.0).
-/

@[expose] public section

namespace Finset

/-- An enumeration of a finite type listing the elements of a finite subset `S` first: the
elements of `S` are those with index below `|S|`. -/
theorem exists_equiv_val_lt_card_iff_mem {α : Type*} [Fintype α] (S : Finset α) :
    ∃ π : Fin (Fintype.card α) ≃ α, ∀ x, x.val < S.card ↔ π x ∈ S := by
  classical
  have hc : S.card + Sᶜ.card = Fintype.card α := Finset.card_add_card_compl S
  let e : Fin (S.card + Sᶜ.card) ≃ α :=
    finSumFinEquiv.symm.trans ((S.equivFin.symm.sumCongr Sᶜ.equivFin.symm).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun _ => Finset.mem_compl)).trans
        (Equiv.sumCompl (· ∈ S))))
  have he : ∀ y, y.val < S.card ↔ e y ∈ S := fun y => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) y
    · simp [e]
    · simpa [e, Nat.not_lt.mpr (Nat.le_add_right S.card j)] using
        Finset.mem_compl.mp (Sᶜ.equivFin.symm j).property
  exact ⟨(finCongr hc.symm).trans e, fun x => he (finCongr hc.symm x)⟩

/-- A finite union over the elements of a set satisfying a predicate, written as a union of
conditional sets. -/
theorem biUnion_ite_empty {α β : Type*} [DecidableEq β] (s : Finset α) (p : α → Prop)
    [DecidablePred p] (g : α → Finset β) :
    (s.biUnion fun x ↦ if p x then g x else ∅) = (s.filter p).biUnion g := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨x, hx, hv⟩
    split_ifs at hv with hp
    · exact ⟨x, ⟨hx, hp⟩, hv⟩
    · exact absurd hv (Finset.notMem_empty v)
  · rintro ⟨x, ⟨hx, hp⟩, hv⟩
    exact ⟨x, hx, by simpa only [hp, ↓reduceIte] using hv⟩

/-- Signed inclusion–exclusion coefficients with a fixed union are bounded
by the number of subsets of that union, when each member of the original
family has a distinct chosen element belonging to it. This is an auxiliary
coefficient bound for a corrected interaction-label expansion in ALVV,
arXiv:1602.08828v2, `thm:cluster-approx`, source lines 1935–1968. -/
lemma norm_sum_powerset_biUnion_sign_le_two_pow
    {κ : Type*} [DecidableEq κ] (W : Finset (Finset κ)) (marker : W → κ)
    (hmarker : ∀ I : W, marker I ∈ (I : Finset κ)) (hinj : Function.Injective marker)
    (U : Finset κ) :
    ‖∑ F ∈ W.powerset with F.Nonempty ∧ F.biUnion id = U,
      (-1 : ℤ) ^ (F.card + 1)‖ ≤ (2 : ℝ) ^ U.card := by
  let V := W.filter (fun I ↦ I ⊆ U)
  have hcardV : V.card ≤ U.card := by
    let f : V → U := fun I ↦
      ⟨marker ⟨I.val, (Finset.mem_filter.mp I.property).1⟩,
        (Finset.mem_filter.mp I.property).2 (hmarker ⟨I.val, (Finset.mem_filter.mp I.property).1⟩)⟩
    apply Finset.card_le_card_of_injective (f := f)
    exact fun I J hij ↦ Subtype.ext (congrArg (fun K : W ↦ (K : Finset κ))
      (hinj (congrArg (fun K : U ↦ (K : κ)) hij)))
  have hfamilies :
      {F ∈ W.powerset | F.Nonempty ∧ F.biUnion id = U} ⊆ V.powerset := by
    exact fun F hF ↦ Finset.mem_powerset.mpr fun I hIF ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1 hIF,
        fun x hx ↦ (Finset.mem_filter.mp hF).2.2 ▸
          Finset.mem_biUnion.mpr ⟨I, hIF, hx⟩⟩
  have hcard : {F ∈ W.powerset | F.Nonempty ∧ F.biUnion id = U}.card ≤ 2 ^ U.card :=
    (Finset.card_le_card hfamilies).trans
      ((Finset.card_powerset V).trans_le (Nat.pow_le_pow_right (by decide) hcardV))
  refine (norm_sum_le _ _).trans ?_
  have hcardR : ({F ∈ W.powerset | F.Nonempty ∧ F.biUnion id = U}.card : ℝ) ≤
      (2 : ℝ) ^ U.card := by exact_mod_cast hcard
  simpa using hcardR

end Finset
