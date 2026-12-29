/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.Return
public import QICLean.Kraus.Wielandt.Shitov.BasicLanguage
import QICLean.Kraus.Wielandt.Shitov.PrefixSpans
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.Algebra
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Transitions between persistent prefixes

At the first deterministic position of long basic words, a persistent prefix `w`
has just one persistent extension `wa`. Deleting the first letter gives another
persistent prefix `v`. The contribution of `w` to the column filtration is measured
by `P w`, its evaluation modulo the earlier columns. The rows of `P w` multiplied
by `A a` are linear combinations of the rows of `P v`, with no loss of rank.
The sum of the ranks of these maps is at most the dimension of the original space.

We use the lexicographic order and the column filtration of Y. Shitov,
*Growth in Matrix Algebras and a Conjecture of Pérez-García, Verstraete, Wolf and Cirac*,
§4, DOI 10.1007/s00023-026-01728-6.
-/

@[expose] public section

namespace Wielandt

open Module WordLanguage

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [LinearOrder ι]
  {A : ι → End F V} {h e N : ℕ}

/-- The contribution of a prefix to the column filtration. -/
noncomputable def headMap (A : ι → End F V) (w : List ι) :
    V →ₗ[F] V ⧸ earlierColumns A w :=
  (earlierColumns A w).mkQ.comp (wordEval A w)

theorem IsPersistentPrefix.headMap_ne_zero {w : List ι} (hw : IsPersistentPrefix A w) :
    headMap A w ≠ 0 := by
  intro he
  apply hw
  rw [← Submodule.ker_mkQ (earlierColumns A w), LinearMap.range_le_ker_iff]
  exact he

variable [Module.Finite F V]

private theorem finrank_headMap_add (A : ι → End F V) (w : List ι) :
    finrank F (LinearMap.range (headMap A w)) + finrank F (earlierColumns A w) =
      finrank F ↥(earlierColumns A w ⊔ LinearMap.range (wordEval A w)) := by
  let C := earlierColumns A w
  let D := LinearMap.range (wordEval A w)
  have ht := (C.mkQ.domRestrict D).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← Submodule.finrank_map_subtype_eq D,
    LinearMap.ker_domRestrict, Submodule.map_comap_eq, Submodule.range_subtype,
    Submodule.ker_mkQ, inf_comm] at ht
  rw [headMap, LinearMap.range_comp]
  have hs := C.finrank_sup_add_finrank_inf_eq D
  change finrank F (D.map C.mkQ) + finrank F C = finrank F ↥(C ⊔ D)
  omega

/-- The nonzero ranks at a fixed length occupy disjoint intervals in the column filtration. -/
theorem sum_finrank_headMap_le (A : ι → End F V) (h : ℕ)
    (s : Finset (wordsAt {w | IsPersistentPrefix A w} h)) :
    ∑ w ∈ s, finrank F (LinearMap.range (headMap A w.val)) ≤ finrank F V := by
  suffices ∀ C : Submodule F V, (∀ w ∈ s, earlierColumns A w.val ⊔
      LinearMap.range (wordEval A w.val) ≤ C) →
      ∑ w ∈ s, finrank F (LinearMap.range (headMap A w.val)) ≤ finrank F C by
    simpa only [finrank_top] using this ⊤ (fun _ _ ↦ le_top)
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert w s hw ih =>
    intro C hC
    have hn : w ∉ s := fun hs ↦ (lt_irrefl _) (hw _ hs)
    rw [Finset.sum_insert hn]
    have he := ih (earlierColumns A w.val) fun u hu ↦
      earlierColumns_sup_le (u.property.1.trans w.property.1.symm) (hw u hu)
    exact (Nat.add_le_add_left he _).trans
      ((finrank_headMap_add A w.val).le.trans
        (Submodule.finrank_mono (hC w (Finset.mem_insert_self _ _))))

variable [WellFoundedLT ι]

omit [Module.Finite F V] in
private theorem earlier_eval_eq_zero {w : List ι} {a : ι}
    (hfull : Submodule.span F (Set.range A) ^ e = ⊤)
    (hs : ∀ v ∈ wordsAt {z | IsBasicWord (F := F) A z} ((w ++ [a]).length + e),
      v.take w.length = w → v.take (w ++ [a]).length = w ++ [a])
    {u : List ι} (hlen : u.length = (w ++ [a]).length) (hu : u < w ++ [a]) :
    (earlierColumns A w).mkQ.comp (wordEval A u) = 0 := by
  have ht : (u.take w.length).length = w.length := by simp [hlen]
  have hle : u.take w.length ≤ w := by
    by_contra! hbad
    have hlt : w ++ [a] < u.take w.length ++ u.drop w.length :=
      (List.append_lt_append_iff_of_length_eq ht.symm).2 (Or.inl hbad)
    rw [List.take_append_drop] at hlt
    exact (not_lt_of_gt hu) hlt
  rcases hle.lt_or_eq with h | h
  · nth_rw 1 [← List.take_append_drop w.length u]
    rw [postcomp_eval_append, earlierColumns_mkQ_comp_eval_eq_zero ht h, LinearMap.zero_comp]
  · apply comp_eval_eq_zero_of_earlier_prefix (A := A) _ (w := w) (by simp [hlen])
      hfull h (fun _ hv hv' ↦ earlierColumns_mkQ_comp_eval_eq_zero hv hv')
    rw [hlen]
    intro v hv he
    rwa [hs v hv he]

/-- The extension `wa = bv` realizes the whole contribution of `w`, while every earlier
extension has zero contribution modulo the columns before `w`. -/
def HeadStep (A : ι → End F V) (w v : List ι) : Prop :=
  ∃ a b : ι, w ++ [a] = [b] ++ v ∧
    (∀ u : List ι, u.length = (w ++ [a]).length → u < w ++ [a] →
      (earlierColumns A w).mkQ.comp (wordEval A u) = 0) ∧
    LinearMap.range ((earlierColumns A w).mkQ.comp (wordEval A (w ++ [a]))) =
      LinearMap.range (headMap A w)

private theorem step_of_extension {w : List ι} {a b : ι} {v : List ι}
    (hN : 0 < N) (hfull : Submodule.span F (Set.range A) ^ N = ⊤) (he : N ≤ e)
    (hs : Steady {z | IsBasicWord (F := F) A z} w.length ((w ++ [a]).length + e))
    (ha : IsPersistentPrefix A (w ++ [a])) (hb : w ++ [a] = [b] ++ v) :
    HeadStep A w v := by
  let P := (earlierColumns A w).mkQ
  let S := Submodule.span F (Set.range A)
  have he' : S ^ e = ⊤ := submodule_pow_eq_top_of_le hN hfull he
  obtain ⟨t, ht, ht'⟩ := ha.exists_basic_append he'
  have hprefix : ∀ z ∈ wordsAt {u | IsBasicWord (F := F) A u} ((w ++ [a]).length + e),
      z.take w.length = w → z.take (w ++ [a]).length = w ++ [a] := by
    intro z hz heq
    have hx := steady_iff.mp hs z hz (w ++ [a] ++ t) ⟨by rw [List.length_append, ht], ht'⟩
      (by simpa using heq)
    rw [← show (w ++ [a]).length = w.length + 1 by simp] at hx
    exact hx.trans List.take_append_length
  refine ⟨a, b, hb, fun _ hlen hu ↦ earlier_eval_eq_zero he' hprefix hlen hu, ?_⟩
  have hm := postcomp_map_eq_range_of_common_prefix (A := A) P (w := w) (u := w ++ [a])
    (e := e) ⟨[a], rfl⟩ (submodule_pow_eq_top_of_le hN hfull (by simp; omega))
    (fun _ hv hv' ↦ earlierColumns_mkQ_comp_eval_eq_zero hv hv') hprefix
  rw [show Submodule.span F (Set.range A) ^ e = ⊤ from he', Submodule.map_top] at hm
  obtain ⟨f, hf⟩ := hm.ge ⟨1, show postcomp V (headMap A w) 1 = headMap A w by ext; rfl⟩
  apply le_antisymm
  · rw [postcomp_eval_append]
    exact LinearMap.range_comp_le_range _ _
  · rw [← show (P.comp (wordEval A (w ++ [a]))).comp f = headMap A w from hf]
    exact LinearMap.range_comp_le_range _ _

omit [Module.Finite F V] [WellFoundedLT ι] in
/-- In a step `wa = bv`, the action of `b` descends to the two column quotients.
Every smaller first letter gives zero on words of the same length. -/
theorem HeadStep.exists_factor {w v : List ι} (hs : HeadStep A w v) :
    ∃ (a b : ι) (T : (V ⧸ earlierColumns A v) →ₗ[F] V ⧸ earlierColumns A w),
      T.comp (earlierColumns A v).mkQ = (earlierColumns A w).mkQ.comp (A b) ∧
      (∀ i < b, ∀ u : List ι, u.length = v.length →
        ((earlierColumns A w).mkQ.comp (A i)).comp (wordEval A u) = 0) ∧
      (headMap A w).comp (A a) = T.comp (headMap A v) ∧
      LinearMap.range ((headMap A w).comp (A a)) = LinearMap.range (headMap A w) := by
  obtain ⟨a, b, hb, hkill, hr⟩ := hs
  let P := (earlierColumns A w).mkQ
  have hk : earlierColumns A v ≤ LinearMap.ker (P.comp (A b)) := by
    refine iSup_le fun c ↦ LinearMap.range_le_ker_iff.mpr ?_
    have hl : [b] ++ c.val < w ++ [a] := hb.symm ▸ List.append_left_lt c.property.2
    have hh := hkill _ (by rw [hb]; simp [c.property.1]) hl
    simpa only [P, postcomp_eval_append, wordEval, List.map_singleton,
      List.prod_singleton] using hh
  let T := (earlierColumns A v).liftQ (P.comp (A b)) hk
  have ha' : (headMap A w).comp (A a) = P.comp (wordEval A (w ++ [a])) := by
    rw [postcomp_eval_append]
    simp [headMap, P, wordEval]
  refine ⟨a, b, T, rfl, ?_, ?_, ?_⟩
  · intro i hi u hu
    have hl : [i] ++ u < w ++ [a] := hb.symm ▸ List.Lex.rel hi
    have hh := hkill _ (by rw [hb]; simp [hu]) hl
    simpa only [postcomp_eval_append, wordEval, List.map_singleton, List.prod_singleton] using hh
  · rw [ha', hb, postcomp_eval_append]
    simp only [wordEval, List.map_singleton, List.prod_singleton]
    rfl
  · rw [ha']
    exact hr

omit [Module.Finite F V] [WellFoundedLT ι] in
/-- Shifting the head one letter to the right preserves the rank of its rows. -/
theorem HeadStep.rowTransition {w v : List ι} (hs : HeadStep A w v) :
    RowTransition (Submodule.span F (Set.range A)) 1 (headMap A w) (headMap A v) := by
  obtain ⟨a, _, T, _, _, he, hr⟩ := hs.exists_factor
  exact ⟨A a, by rw [pow_one]; exact Submodule.subset_span ⟨a, rfl⟩, T, he, hr⟩

/-- The persistent prefixes of length `h`, ordered lexicographically. -/
abbrev PersistentHead (A : ι → End F V) (h : ℕ) :=
  ↥(wordsAt {w | IsPersistentPrefix A w} h)

/-- A head has a finite set of possible successors. At the first deterministic
position of the long basic words there is a single successor, and it gives a
row transition of length one. -/
theorem exists_head_transitions (hd : 0 < finrank F V) (hN : 0 < N)
    (hfull : Submodule.span F (Set.range A) ^ N = ⊤) :
    ∃ h : ℕ, Finite (PersistentHead A h) ∧ h ≤ Nat.card (PersistentHead A h) - 1 ∧
      ∃ f : PersistentHead A h → PersistentHead A h, ∀ w, HeadStep A w.val (f w).val := by
  classical
  let q := N + finrank F V
  let L := {z | IsBasicWord (F := F) A z}
  have hx := exists_steady_near_head (A := A) hd hfull
  have he : ∃ i, Steady L i q := hx.imp fun _ h ↦ h.2
  let h := Nat.find he
  obtain ⟨i, hi, hsi⟩ := hx
  have hh : h < finrank F V := (Nat.find_min' he hsi).trans_lt hi
  have hs : Steady L h q := Nat.find_spec he
  have hfin : (wordsAt L q).Finite := finite_wordsAt_basicWords A _
  have hset : heads L q h = wordsAt {w | IsPersistentPrefix A w} h :=
    heads_basicWords_eq (by unfold q; omega)
      (submodule_pow_eq_top_of_le hN hfull (by unfold q; omega))
  refine ⟨h, ?_, ?_, ?_⟩
  · have hf : (heads L q h).Finite := hfin.image _
    rw [hset] at hf
    exact hf
  · by_cases hh0 : h = 0
    · simp [hh0]
    by_contra! hbad
    have hc : (heads L q h).ncard ≤ h := by
      rw [hset, ← Nat.card_coe_set_eq]
      change Nat.card (PersistentHead A h) ≤ h
      omega
    obtain ⟨j, hj, hsj⟩ := exists_steady_of_ncard_heads_le hfin (by omega) hc
    exact Nat.find_min he hj hsj
  · have hstep (w : PersistentHead A h) : ∃ v : PersistentHead A h,
        HeadStep A w.val v.val := by
      obtain ⟨a, ha⟩ := IsPersistentPrefix.exists_persistent_snoc w.property.2 hN hfull
      have hw : w.val.length = h := w.property.1
      obtain ⟨b, v, hb⟩ : ∃ b v, w.val ++ [a] = [b] ++ v := by
        cases hw' : w.val ++ [a] with
        | nil => simp at hw'
        | cons b v => exact ⟨b, v, rfl⟩
      have hv : v.length = h := by
        have heq := congrArg List.length hb
        simp only [List.length_append, List.length_singleton, hw] at heq
        omega
      have hp : IsPersistentPrefix A v := by
        have hext := (factorClosed_persistentPrefixes hN hfull).drop ha 1
        rw [hb] at hext
        exact hext
      refine ⟨⟨v, hv, hp⟩, step_of_extension (e := q - (h + 1)) hN hfull
        (by unfold q; omega) ?_ ha hb⟩
      rwa [show (w.val ++ [a]).length + (q - (h + 1)) = q by
        simp only [List.length_append, List.length_singleton, hw]; unfold q; omega, hw]
    exact Classical.axiomOfChoice hstep

end Wielandt
