/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.Cycle
import QICLean.Algebra.Module.PencilKernel
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Shortlex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Exact word length in a singular matrix space

Suppose a nonzero vector `x` lies in the kernel of a letter `B` and every letter
maps `x` into the range of `B`. Put `B` first. The first head whose column filtration
contains `x` cannot have a predecessor of equal rank. Thus the shift of heads misses
at least one head and `n² - n + 1` letters suffice.

Over an infinite field, a singular matrix space satisfies this hypothesis by taking
`B` of maximum rank. The criterion also applies to some spaces containing invertible
matrices.
-/

@[expose] public section

namespace Wielandt

open Module

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

section Heads

variable [LinearOrder ι] {A : ι → End F V} {h N : ℕ} {x : V}

private theorem exists_column_cut (p : Set (List ι)) (hlen : ∀ v ∈ p, v.length = h)
    (hx : x ≠ 0) (hp : x ∈ ⨆ v : p, LinearMap.range (wordEval A v.val)) :
    ∃ v ∈ p, x ∈ earlierColumns A v ⊔ LinearMap.range (wordEval A v) := by
  let C (v : p) := earlierColumns A v.val ⊔ LinearMap.range (wordEval A v.val)
  have hmono : Monotone C := by
    intro a b hab
    rcases hab.lt_or_eq with hlt | rfl
    · exact (earlierColumns_sup_le (A := A)
        ((hlen a a.property).trans (hlen b b.property).symm) hlt).trans le_sup_left
    · exact le_rfl
  have hne : Nonempty p := by
    by_contra! hem
    rw [iSup_of_empty] at hp
    exact hx hp
  have hC : x ∈ ⨆ v, C v :=
    (iSup_mono (f := fun v : p ↦ LinearMap.range (wordEval A v.val))
      (g := C) (fun _ ↦ le_sup_right)) hp
  obtain ⟨v, hv⟩ := (Submodule.mem_iSup_of_directed C hmono.directed_le).mp hC
  exact ⟨v, v.property, hv⟩

omit [LinearOrder ι] in
private theorem iSup_range_wordEval_eq_top (hN : 0 < N)
    (hfull : Submodule.span F (Set.range A) ^ N = ⊤) (h : ℕ) :
    (⨆ v : {w : List ι | w.length = h}, LinearMap.range (wordEval A v.val)) = ⊤ := by
  let C := ⨆ v : {w : List ι | w.length = h}, LinearMap.range (wordEval A v.val)
  have hs : Submodule.span F (wordEval A '' {v | v.length = h + N}) = ⊤ :=
    (span_evalWords_eq_pow A _).trans (submodule_pow_eq_top_of_le hN hfull (by omega))
  have hle : (⊤ : Submodule F (End F V)) ≤ LinearMap.ker (postcomp V C.mkQ) := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    change C.mkQ.comp (wordEval A w) = 0
    apply LinearMap.range_le_ker_iff.mp
    rw [Submodule.ker_mkQ]
    change w.length = h + N at hw
    have hlen : (w.take h).length = h := by simp [hw]
    refine le_trans ?_ (le_iSup (fun v : {w : List ι | w.length = h} ↦
      LinearMap.range (wordEval A v.val)) ⟨w.take h, hlen⟩)
    have he : wordEval A w = (wordEval A (w.take h)).comp (wordEval A (w.drop h)) := by
      simpa only [wordEval, List.map_append, List.prod_append, End.mul_eq_comp] using
        congrArg (wordEval A) (List.take_append_drop h w).symm
    exact he.symm ▸ LinearMap.range_comp_le_range _ _
  have he : C.mkQ.comp 1 = 0 := hle (Submodule.mem_top (x := 1))
  apply top_unique
  intro z _
  change z ∈ C
  rw [← Submodule.ker_mkQ C, LinearMap.mem_ker]
  exact LinearMap.congr_fun he z

variable [WellFoundedLT ι]

private theorem exists_head_of_ne_zero (hN : 0 < N)
    (hfull : Submodule.span F (Set.range A) ^ N = ⊤) (h : ℕ) (hx : x ≠ 0) :
    ∃ w : PersistentHead A h, (earlierColumns A w.val).mkQ x ≠ 0 ∧
      (earlierColumns A w.val).mkQ x ∈ LinearMap.range (headMap A w.val) := by
  let D := {w : List ι | w.length = h ∧
    x ∈ earlierColumns A w ⊔ LinearMap.range (wordEval A w)}
  have hne : D.Nonempty := exists_column_cut {w | w.length = h} (fun _ hw ↦ hw) hx
    (by rw [iSup_range_wordEval_eq_top hN hfull]; exact Submodule.mem_top)
  obtain ⟨w, ⟨hw, hm⟩, hmin⟩ :=
    (List.Shortlex.wf (r := (· < · : ι → ι → Prop)) wellFounded_lt).has_min D hne
  have hn : x ∉ earlierColumns A w := by
    intro he
    obtain ⟨v, hv, hv'⟩ := exists_column_cut (A := A) {v | v.length = w.length ∧ v < w}
      (fun _ hh ↦ hh.1) hx he
    exact hmin v ⟨hv.1.trans hw, hv'⟩ (List.Shortlex.of_lex hv.1 hv.2)
  have hp : IsPersistentPrefix A w := fun hle ↦ hn ((sup_le le_rfl hle) hm)
  refine ⟨⟨w, hw, hp⟩, fun hz ↦ hn ((Submodule.Quotient.mk_eq_zero _).mp hz), ?_⟩
  obtain ⟨u, hu, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hm
  exact ⟨v, by simp only [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hu,
    zero_add]; rfl⟩

variable [Module.Finite F V]

omit [WellFoundedLT ι] in
private theorem rank_lt_of_head_step {w v : List ι}
    (hN : 0 < N) (hfull : Submodule.span F (Set.range A) ^ N = ⊤) (hs : HeadStep A w v)
    {i : ι} (hi : ∀ b, i ≤ b) (hz : A i x = 0) (hA : ∀ j, A j x ∈ LinearMap.range (A i))
    (hx : (earlierColumns A v).mkQ x ≠ 0)
    (hm : (earlierColumns A v).mkQ x ∈ LinearMap.range (headMap A v)) :
    finrank F (LinearMap.range (headMap A w)) < finrank F (LinearMap.range (headMap A v)) := by
  obtain ⟨a, b, T, hT, hl, he, hr⟩ := hs.exists_factor
  have ht : T ((earlierColumns A v).mkQ x) = 0 := by
    rw [← LinearMap.comp_apply, hT, LinearMap.comp_apply]
    rcases (hi b).lt_or_eq with h | rfl
    · have hb : (earlierColumns A w).mkQ.comp (A i) = 0 := by
        apply LinearMap.ker_eq_top.mp
        apply top_unique
        rw [← iSup_range_wordEval_eq_top hN hfull v.length]
        exact iSup_le fun u ↦ LinearMap.range_le_ker_iff.mpr (hl i h u u.property)
      obtain ⟨y, hy⟩ := hA b
      rw [← hy]
      exact LinearMap.congr_fun hb y
    · rw [hz, map_zero]
  have hlt : LinearMap.ker (headMap A v) < LinearMap.ker (T.comp (headMap A v)) := by
    obtain ⟨y, hy⟩ := hm
    refine lt_of_le_of_ne (LinearMap.ker_le_ker_comp _ _) fun hker ↦ hx ?_
    have hmem : y ∈ LinearMap.ker (T.comp (headMap A v)) := by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, hy, ht]
    rwa [← hker, LinearMap.mem_ker, hy] at hmem
  rw [← hr, he]
  have h₁ := (headMap A v).finrank_range_add_finrank_ker
  have h₂ := (T.comp (headMap A v)).finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_lt_finrank_of_lt hlt
  omega

omit [WellFoundedLT ι] in
private theorem replicate_le_of_first {i : ι} (hi : ∀ b, i ≤ b)
    (u : List ι) : List.replicate u.length i ≤ u := by
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [List.length_cons, List.replicate_succ]
    rcases (hi b).lt_or_eq with h | rfl
    · exact le_of_lt (List.Lex.rel h)
    · rcases ih.lt_or_eq with hl | he
      · exact le_of_lt (List.Lex.cons hl)
      · rw [he]

/-- A singular first letter with no vanishing power forces a fixed head and at
least one other head. -/
private theorem wordSpan_eq_top_of_first_not_nilpotent (hn : 2 ≤ finrank F V)
    (hN : 0 < N) (hfull : Submodule.span F (Set.range A) ^ N = ⊤) {i : ι}
    (hi : ∀ b, i ≤ b) (hs : ¬IsUnit (A i)) (hnil : ¬IsNilpotent (A i))
    {k : ℕ} (hk : finrank F V ^ 2 - finrank F V + 1 ≤ k) :
    Submodule.span F (Set.range A) ^ k = ⊤ := by
  obtain ⟨h, _, hh, f, hstep⟩ := exists_head_transitions (by omega) hN hfull
  refine pow_eq_top_of_head_transitions hn hN hfull hh f
    (fun w ↦ (hstep w).rowTransition) (Or.inr ⟨?_, hk⟩)
  intro hreach
  let w := List.replicate h i
  have hbot : earlierColumns A w = ⊥ := by
    apply bot_unique
    refine iSup_le fun c ↦ False.elim (not_lt_of_ge ?_ c.property.2)
    have he := replicate_le_of_first hi c.val
    rwa [c.property.1.trans (show w.length = h from List.length_replicate)] at he
  have hp (l : ℕ) : wordEval A (List.replicate l i) ≠ 0 := by
    rw [wordEval, List.map_replicate, List.prod_replicate]
    exact fun he ↦ hnil ⟨l, he⟩
  have hw : IsPersistentPrefix A w :=
    fun he ↦ hp h (LinearMap.range_eq_bot.mp (bot_unique (he.trans hbot.le)))
  let y : PersistentHead A h := ⟨w, List.length_replicate, hw⟩
  obtain ⟨a, b, hb, hkill, hr⟩ := hstep y
  let P := (earlierColumns A w).mkQ
  have hinj : Function.Injective P := LinearMap.ker_eq_bot.mp
    ((Submodule.ker_mkQ _).trans hbot)
  have heqa : i = a := by
    rcases (hi a).lt_or_eq with hl | he
    · have he : P.comp (wordEval A (List.replicate (h + 1) i)) = 0 := by
        rw [List.replicate_succ']
        exact hkill _ (by simp [y, w]) (List.append_left_lt (List.Lex.rel hl))
      apply False.elim
      apply hp (h + 1)
      ext z
      exact hinj ((LinearMap.congr_fun he z).trans (map_zero P).symm)
    · exact he
  subst a
  have hfixed : f y = y := by
    change List.replicate h i ++ [i] = b :: (f y).val at hb
    rw [← List.replicate_succ', List.replicate_succ] at hb
    exact Subtype.ext (List.cons.inj hb).2.symm
  have hunique : ∀ z, y = z := by
    intro z
    obtain ⟨j, hj⟩ := hreach y z
    exact (Function.iterate_fixed hfixed _).symm.trans hj
  have hc : Nat.card (PersistentHead A h) = 1 :=
    Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun x z ↦ (hunique x).symm.trans (hunique z)⟩, ⟨y⟩⟩
  have hy : y.val = [] := List.eq_nil_of_length_eq_zero
    (y.property.1.trans (by omega : h = 0))
  apply hs
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot_iff_range_eq_top,
    LinearMap.range_eq_top]
  intro z
  have hm : P z ∈ LinearMap.range (headMap A y.val) := by
    refine ⟨z, ?_⟩
    change P (wordEval A y.val z) = P z
    rw [hy]
    rfl
  obtain ⟨u, hu⟩ := hr.ge hm
  change P (wordEval A (y.val ++ [i]) u) = P z at hu
  rw [hy] at hu
  exact ⟨u, hinj hu⟩

/-- A nonzero kernel vector of the first letter whose images lie in the range of
that letter forces the `n² - n + 1` bound. -/
theorem wordSpan_eq_top_of_first_kernel (hn : 2 ≤ finrank F V) (hN : 0 < N)
    (hfull : Submodule.span F (Set.range A) ^ N = ⊤) {i : ι}
    (hi : ∀ b, i ≤ b) (hx : x ≠ 0) (hz : A i x = 0) (hA : ∀ j, A j x ∈ LinearMap.range (A i))
    {k : ℕ} (hk : finrank F V ^ 2 - finrank F V + 1 ≤ k) :
    Submodule.span F (Set.range A) ^ k = ⊤ := by
  classical
  obtain ⟨h, _, hh, f, hstep⟩ := exists_head_transitions (by omega) hN hfull
  refine pow_eq_top_of_head_transitions hn hN hfull hh f
    (fun w ↦ (hstep w).rowTransition) (Or.inr ⟨?_, hk⟩)
  intro hreach
  have hf : Function.Surjective f := by
    intro v
    obtain ⟨i, hi⟩ := hreach v v
    exact ⟨f^[i] v, (Function.iterate_succ_apply' f i v).symm.trans hi⟩
  let := Fintype.ofFinite (PersistentHead A h)
  let d (w : PersistentHead A h) := finrank F (LinearMap.range (headMap A w.val))
  obtain ⟨v, hv, hv'⟩ := exists_head_of_ne_zero hN hfull h hx
  obtain ⟨w, rfl⟩ := hf v
  have hlt : ∑ z, d z < ∑ z, d (f z) := Finset.sum_lt_sum
    (fun z _ ↦ (hstep z).rowTransition.finrank_le)
    ⟨w, Finset.mem_univ _, rank_lt_of_head_step hN hfull (hstep w) hi hz hA hv hv'⟩
  exact hlt.ne (Equiv.sum_comp (Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf)) d).symm

end Heads

variable [Module.Finite F V] {N k : ℕ}

/-- The `n² - n + 1` threshold holds if a singular linear combination of the generators
either has no vanishing power, or kills a nonzero vector whose images under all
generators belong to its range. -/
theorem endSubmodule_pow_eq_top_of_singular_letter (S : Submodule F (End F V))
    (hn : 2 ≤ finrank F V) (hN : 0 < N) (hfull : S ^ N = ⊤)
    {B : End F V} (hB : B ∈ S) (hsing : ¬IsUnit B)
    (htest : ¬IsNilpotent B ∨ ∃ x : V, x ≠ 0 ∧ B x = 0 ∧ ∀ C ∈ S, C x ∈ LinearMap.range B)
    (hk : finrank F V ^ 2 - finrank F V + 1 ≤ k) : S ^ k = ⊤ := by
  let b := finBasis F S
  let A : Fin (finrank F S + 1) → End F V := Fin.cons B (S.subtype ∘ b)
  have hs : Submodule.span F (Set.range A) = S := by
    unfold A
    rw [Fin.range_cons, Submodule.span_insert, Set.range_comp, ← Submodule.map_span,
      b.span_eq, Submodule.map_top, Submodule.range_subtype]
    exact sup_eq_right.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hB))
  have h0 : A 0 = B := Fin.cons_zero ..
  rw [← hs]
  rcases htest with hnil | ⟨x, hx, hz, hS⟩
  · exact wordSpan_eq_top_of_first_not_nilpotent (A := A) hn hN (by rwa [hs]) Fin.zero_le
      (by rwa [h0]) (by rwa [h0]) hk
  · refine wordSpan_eq_top_of_first_kernel (A := A) hn hN (by rwa [hs]) Fin.zero_le hx
      (by rwa [h0]) ?_ hk
    intro j
    rw [h0]
    exact hS _ (hs ▸ Submodule.subset_span (Set.mem_range_self j) : A j ∈ S)

/-- Over an infinite field a space consisting entirely of singular operators has
full span at every length at least `n² - n + 1` once it does at any positive length. -/
theorem endSubmodule_pow_eq_top_of_singular [Infinite F] (S : Submodule F (End F V))
    (hn : 2 ≤ finrank F V) (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hsing : ∀ B ∈ S, ¬IsUnit B)
    (hk : finrank F V ^ 2 - finrank F V + 1 ≤ k) : S ^ k = ⊤ := by
  let r (B : S) := finrank F (LinearMap.range B.val)
  have hb : BddAbove (Set.range r) := by
    refine ⟨finrank F V, ?_⟩
    rintro _ ⟨B, rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨B, hB⟩ := Nat.sSup_mem (Set.range_nonempty r) hb
  obtain ⟨x, hx, hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt (LinearMap.isUnit_iff_ker_eq_bot B.val).mpr (hsing B B.property))
  refine endSubmodule_pow_eq_top_of_singular_letter S hn hN hfull B.property
    (hsing B B.property) (Or.inr ⟨x, hnz, hx, ?_⟩) hk
  intro C hC
  refine LinearMap.mapsTo_ker_range_of_maximal_rank B.val C ?_ hx
  intro t
  change _ ≤ r B
  rw [hB]
  exact le_csSup hb ⟨⟨C - t • B.val, S.sub_mem hC (S.smul_mem t B.property)⟩, rfl⟩

end Wielandt
