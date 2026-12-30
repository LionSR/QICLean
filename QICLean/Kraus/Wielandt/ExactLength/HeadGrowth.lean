/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.Heads
public import QICLean.Kraus.Wielandt.Shitov.SuffixGrowth
public import Mathlib.LinearAlgebra.Quotient.Defs
import QICLean.Algebra.Combinatorics.SuccessorGrowth
import QICLean.Algebra.Module.ImageDimension
import QICLean.Kraus.Wielandt.Shitov.HeadQuotients
import QICLean.Kraus.Wielandt.Shitov.HeadPermutation
import QICLean.Kraus.Wielandt.Shitov.PrefixSpans
import Mathlib.Algebra.Order.Algebra
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# A dimension budget for deterministic heads

At a deterministic position `h` each persistent head `w` has just one
persistent extension `wa = iz`. Quotient out the column spaces of words
preceding `w`. In this quotient multiplication by `i` factors through the
analogous quotient for `z`, and appending `a` preserves the right ideal.

The corresponding dimensions therefore satisfy the finite successor
growth bound. A head contributing `d` new column directions costs at most
`D d - 1` steps. The column increments sum to at most `D`, and at the
first deterministic position there are at least `h + 1` heads. This pays
for the initial `h` letters and gives the threshold `D² - 1`.

This uses the lexicographic heads from Shitov's quadratic proof, without
a bound on the terminal suffix or a shortening of periodic words.
-/

@[expose] public section

namespace Wielandt

open Module WordLanguage

variable {F V ι : Type*} [Field F] [LinearOrder ι]
  [AddCommGroup V] [Module F V] [Module.Finite F V]

variable {A : ι → End F V} {h N : ℕ} [WellFoundedLT ι]

private theorem exists_head_successor (hN : 0 < N)
    (hfull : Submodule.span F (Set.range A) ^ N = ⊤)
    (hh : h < finrank F V)
    (hs : Steady {x | IsBasicWord (F := F) A x} h (N + finrank F V))
    {w : List ι} (hwlen : w.length = h) (hw : IsPersistentPrefix A w) :
    ∃ z : {v : List ι // v.length = h ∧ IsPersistentPrefix A v}, ∃ a : ι,
      ∃ T : (V ⧸ earlierColumns A z.val) →ₗ[F] (V ⧸ earlierColumns A w),
        T.comp (headMap A z.val) = (headMap A w).comp (A a) ∧
        LinearMap.range (postcomp V ((headMap A w).comp (A a))) =
          LinearMap.range (postcomp V (headMap A w)) ∧
        (∃ i, w ++ [a] = i :: z.val) ∧
        (∀ j < a, (headMap A w).comp (A j) = 0) ∧
        ∀ t, w = List.replicate h t → IsPersistentPrefix A (List.replicate (h + 1) t) →
          z.val = w ∧ a = t := by
  obtain ⟨a, ha⟩ := hw.exists_persistent_snoc hN hfull
  let u := w ++ [a]
  let e := N + finrank F V - (h + 1)
  let P := (earlierColumns A w).mkQ
  have hu : u.length = h + 1 := by simp [u, hwlen]
  have hq : u.length + e = N + finrank F V := by dsimp [e]; omega
  have hwu : w <+: u := ⟨[a], rfl⟩
  have he : Submodule.span F (Set.range A) ^ e = ⊤ :=
    submodule_pow_eq_top_of_le hN hfull (by dsimp [e]; omega)
  have hprefix : ∀ v ∈ wordsAt {x | IsBasicWord (F := F) A x} (u.length + e),
      v.take w.length = w → v.take u.length = u := by
    obtain ⟨t, ht, hb⟩ := ha.exists_basic_append he
    have ht' : u ++ t ∈ wordsAt {x | IsBasicWord (F := F) A x} (N + finrank F V) :=
      ⟨by rw [List.length_append, ht, hq], hb⟩
    rw [hq, hwlen, hu]
    intro v hv hvw
    have htcut : (u ++ t).take h = w := by
      rw [List.take_append_of_le_length (by omega), ← hwlen]
      exact List.take_append_length
    rw [(steady_iff.mp hs) v hv _ ht' (hvw.trans htcut.symm), ← hu,
      List.take_append_length]
  obtain ⟨i, z, hiz⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by
    intro hu'; simp [hu'] at hu)
  have hz : z.length = h := by simpa [hiz] using hu
  have hz' : IsPersistentPrefix A z := by
    have hp : IsPersistentPrefix A u := ha
    rw [hiz] at hp
    exact (factorClosed_persistentPrefixes hN hfull).drop hp 1
  have hkill : ∀ v, v.length = w.length → v < w → P.comp (wordEval A v) = 0 :=
    fun _ hlen hlt ↦ earlierColumns_mkQ_comp_eval_eq_zero hlen hlt
  have hker : earlierColumns A z ≤ LinearMap.ker (P.comp (A i)) := by
    apply iSup_le
    rintro ⟨v, hvlen, hv⟩
    rw [LinearMap.range_le_ker_iff]
    have hlt : i :: v < u := by rw [hiz]; exact List.append_left_lt (l₁ := [i]) hv
    exact comp_eval_eq_zero_of_lt_common_prefix P hwu he hkill hprefix
      (by simp [hvlen, hz, hu]) hlt
  let T := (earlierColumns A z).liftQ (P.comp (A i)) hker
  refine ⟨⟨z, hz, hz'⟩, a, T, ?_, ?_, ⟨i, hiz⟩, ?_, ?_⟩
  · change T.comp ((earlierColumns A z).mkQ.comp (wordEval A z)) = _
    rw [← LinearMap.comp_assoc, Submodule.liftQ_mkQ]
    change P.comp (wordEval A (i :: z)) = _
    rw [← hiz, show u = w ++ [a] from rfl, postcomp_eval_append]
    simp [wordEval, P, headMap]
  · refine le_antisymm (range_postcomp_comp_le _ _) ?_
    have hspan := postcomp_map_eq_range_of_common_prefix P hwu
      (submodule_pow_eq_top_of_le hN hfull (by dsimp [e]; omega)) hkill hprefix
    have hr := hspan.symm.le.trans LinearMap.map_le_range
    rw [show u = w ++ [a] from rfl, postcomp_eval_append] at hr
    simpa [wordEval, headMap, P] using hr
  · intro j hj
    have hlt : w ++ [j] < u := List.append_left_lt
      (List.cons_lt_cons_iff.mpr (.inl hj))
    have hz := comp_eval_eq_zero_of_lt_common_prefix P hwu he hkill hprefix
      (show (w ++ [j]).length = u.length by simp [u]) hlt
    rw [postcomp_eval_append] at hz
    simpa only [wordEval, List.map_singleton, List.prod_singleton, P, headMap] using hz
  · intro t hw ht
    obtain ⟨v, hv, hb⟩ := ht.exists_basic_append he
    have htw : List.replicate (h + 1) t = w ++ [t] := by rw [hw, List.replicate_succ']
    rw [htw] at hb
    have hlen : (w ++ [t]).length = u.length := by simp [u]
    have hp := hprefix (w ++ [t] ++ v)
      ⟨by rw [List.length_append, hlen, hv], hb⟩
      (by rw [List.append_assoc, List.take_append_length])
    rw [← hlen, List.take_append_length] at hp
    have ht' : t = a := by simpa [u] using hp
    rw [← htw, List.replicate_succ, ← hw, hiz] at hp
    exact ⟨(List.cons.inj hp).2.symm, ht'.symm⟩

private theorem span_of_deterministic_heads (A : ι → End F V) {k : ℕ}
    (hD : 2 ≤ finrank F V) (hN : 0 < N)
    (hfull : Submodule.span F (Set.range A) ^ N = ⊤)
    (hh : h < finrank F V)
    (hs : Steady {x | IsBasicWord (F := F) A x} h (N + finrank F V))
    (hk : finrank F V ^ 2 + h ≤ k +
        Nat.card {w : List ι // w.length = h ∧ IsPersistentPrefix A w} ∨
      (((∃ a, IsPersistentPrefix A (List.replicate (h + 1) a)) ∧
        1 < Nat.card {w : List ι // w.length = h ∧ IsPersistentPrefix A w}) ∨
        (Infinite F ∧ ∀ X ∈ Submodule.span F (Set.range A), ¬IsUnit X)) ∧
        finrank F V ^ 2 + h + 1 ≤ k + (finrank F V - 1) +
          Nat.card {w : List ι // w.length = h ∧ IsPersistentPrefix A w}) :
    Submodule.span F (Set.range A) ^ k = ⊤ := by
  classical
  let D := finrank F V
  let S := Submodule.span F (Set.range A)
  let H := {w : List ι // w.length = h ∧ IsPersistentPrefix A w}
  have hf := (finite_wordsAt_basicWords A (N + D)).image (List.take h)
  change (heads {x | IsBasicWord (F := F) A x} (N + D) h).Finite at hf
  rw [heads_basicWords_eq (by dsimp [D]; omega)
    (submodule_pow_eq_top_of_le hN hfull (by dsimp [D]; omega))] at hf
  let : Fintype H := hf.fintype
  let d (w : H) := finrank F (LinearMap.range (headMap A w.val))
  let b (w : H) := finrank F (LinearMap.range (postcomp V (headMap A w.val)))
  let g (w : H) (n : ℕ) := finrank F (suffixSpace S (headMap A w.val) n)
  let c (w : H) := D * d w - 1
  have hcost (w : H) : D ≤ D * d w := by
    have hd : 1 ≤ d w := Submodule.one_le_finrank_iff.mpr
      (mt LinearMap.range_eq_bot.mp (IsPersistentPrefix.headMap_ne_zero w.prop.2))
    exact Nat.le_mul_of_pos_right D hd
  have hc (w : H) : 0 < c w ∧ b w ≤ g w 0 + c w := by
    have h₀ : 1 ≤ g w 0 :=
      one_le_finrank_suffixSpace_zero S (IsPersistentPrefix.headMap_ne_zero w.prop.2)
    have h₁ : b w ≤ D * d w := finrank_range_postcomp_le _
    have := hD.trans (hcost w)
    dsimp only [c]
    omega
  have hle (w : H) (n : ℕ) : g w n ≤ b w :=
    Submodule.finrank_mono (show suffixSpace S (headMap A w.val) n ≤
      LinearMap.range _ from LinearMap.map_le_range)
  have hsat : ∃ m, ∀ n ≥ m, ∀ w : H, g w n = b w := by
    refine ⟨N, fun n hn w ↦ ?_⟩
    have he : suffixSpace S (headMap A w.val) n =
        LinearMap.range (postcomp V (headMap A w.val)) := by
      unfold suffixSpace S
      rw [submodule_pow_eq_top_of_le hN hfull hn, Submodule.map_top]
    exact congrArg (fun U : Submodule F (V →ₗ[F] (V ⧸ earlierColumns A w.val)) ↦ finrank F U) he
  let f : H → H := fun w ↦ (exists_head_successor hN hfull hh hs w.prop.1 w.prop.2).choose
  have hstep (w : H) (n : ℕ) :
      b w + g (f w) n ≤ b (f w) + g w (n + 1) ∧
      (b w + g (f w) n = b (f w) + g w (n + 1) →
        ∀ m ≥ n, g w (m + 1) ≤ g (f w) m) := by
    obtain ⟨a, T, hT, hR, _⟩ :=
      (exists_head_successor hN hfull hh hs w.prop.1 w.prop.2).choose_spec
    have ha : A a ∈ S := Submodule.subset_span (Set.mem_range_self a)
    exact suffixSpace_growth ha hT hR n
  have hcosteq : ∑ w : H, c w + Nat.card H = D * ∑ j : H, d j := by
    calc
      _ = ∑ w : H, (c w + 1) := by simp [Finset.sum_add_distrib, Nat.card_eq_fintype_card]
      _ = ∑ w : H, D * d w := Finset.sum_congr rfl fun w _ ↦
        Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) (hD.trans (hcost w)))
      _ = D * ∑ j : H, d j := Finset.mul_sum _ _ _ |>.symm
  have htot : ∑ w : H, c w + Nat.card H ≤ D ^ 2 := by
    rw [hcosteq, sq]
    exact Nat.mul_le_mul_left _ (sum_finrank_headMap_le A h (Finset.univ : Finset H))
  have hcard : Nat.card H ≤ D := card_persistentPrefixes_le A _
  have hbig : 2 * D ≤ D ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hD
  have hhk : h ≤ k := by
    change D ^ 2 + h ≤ k + Nat.card H ∨ _ ∧
      D ^ 2 + h + 1 ≤ k + (D - 1) + Nat.card H at hk
    omega
  have hst (w : H) : g w (k - h) = b w := by
    by_cases hsum : ∑ w : H, c w ≤ k - h
    · exact Finset.growth_along_successor Finset.univ f b c g (fun _ _ ↦ Finset.mem_univ _)
        hc hle hsat (fun w n ↦ (hstep w n).1) (fun w n ↦ (hstep w n).2) (k - h) hsum w
        (Finset.mem_univ _)
    rcases hk with hk | ⟨hhyp, hbound⟩
    · change D ^ 2 + h ≤ k + Nat.card H at hk
      omega
    change D ^ 2 + h + 1 ≤ k + (D - 1) + Nat.card H at hbound
    refine Finset.growth_along_successor_of_fixed_or_missing f b c g ?_ hc hle hsat
      (fun w n ↦ (hstep w n).1) (fun w n ↦ (hstep w n).2) (k - h) ?_ w
    · intro hf
      rcases hhyp with ⟨⟨a, ha⟩, hcard'⟩ | ⟨hF, hno⟩
      · have hp : IsPersistentPrefix A (List.replicate h a) := by
          rw [List.replicate_succ] at ha
          exact (factorClosed_persistentPrefixes hN hfull).drop ha 1
        let p : H := ⟨List.replicate h a, List.length_replicate, hp⟩
        refine ⟨Fintype.one_lt_card_iff_nontrivial.mp ?_, p, ?_⟩
        · rw [← Nat.card_eq_fintype_card]; exact hcard'
        · obtain ⟨_, _, _, _, -, -, hfix⟩ :=
            (exists_head_successor hN hfull hh hs p.prop.1 p.prop.2).choose_spec
          exact Subtype.ext (hfix a rfl ha).1
      · have hd : ∑ j : H, d j = D := by
          have hle' : ∑ j : H, d j ≤ D := sum_finrank_headMap_le A h _
          by_contra hne
          have hmul := Nat.mul_le_mul_left D (show (∑ j : H, d j) + 1 ≤ D by omega)
          rw [mul_add, mul_one, ← sq] at hmul
          omega
        let R (j : H) := (exists_head_successor hN hfull hh hs j.prop.1 j.prop.2).choose_spec
        let a (j : H) := (R j).choose
        have hfact (j : H) := (R j).choose_spec.choose_spec
        obtain ⟨X, hX, hu⟩ := exists_isUnit_of_head_permutation A
          (fun j : H ↦ j.val) (fun j ↦ j.prop.1) Subtype.val_injective
          (Finite.injective_iff_surjective.mpr hf) (a := a) (fun j ↦ (hfact j).2.2.1)
          (fun j ↦ headMap A j.val) (fun j ↦ (hfact j).2.2.2.1)
          (fun j x ↦ by
            obtain ⟨p, hp⟩ := (hfact j).2.1.ge (LinearMap.mem_range_self _ (1 : End F V))
            exact ⟨p x, LinearMap.congr_fun hp x⟩)
          (fun j ↦ ⟨_, (hfact j).1⟩) hd
        exact (hno X hX hu).elim
    · intro x
      have hx : D - 1 ≤ c x := Nat.sub_le_sub_right (hcost x) _
      omega
  apply pow_eq_top_of_spanning_head_quotients (h := h) hN hfull
  intro w hwlen hw
  have hdim := hst ⟨w, hwlen, hw⟩
  have heq : suffixSpace S (headMap A w) (k - h) =
      LinearMap.range (postcomp V (headMap A w)) :=
    Submodule.eq_of_le_of_finrank_le LinearMap.map_le_range hdim.ge
  change LinearMap.range (postcomp V (headMap A w)) ≤ _
  rw [← heq]
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨(wordEval A w) * p, ?_, by ext; rfl⟩
  have hmem := Submodule.mul_mem_mul (wordEval_mem_pow A w) hp
  rwa [← pow_add, hwlen, Nat.add_sub_of_le (by omega)] at hmem

/-- Once the first `h` letters of long basic words determine the next
letter, their `p` persistent heads give the bound `D² + h - p`. -/
theorem wordSpan_eq_top_of_head_count (A : ι → End F V) {k : ℕ}
    (hD : 2 ≤ finrank F V) (hN : 0 < N)
    (hfull : Submodule.span F (Set.range A) ^ N = ⊤)
    (hh : h < finrank F V)
    (hs : Steady {x | IsBasicWord (F := F) A x} h (N + finrank F V))
    (hk : finrank F V ^ 2 + h ≤ k +
      Nat.card {w : List ι // w.length = h ∧ IsPersistentPrefix A w}) :
    Submodule.span F (Set.range A) ^ k = ⊤ := by
  exact span_of_deterministic_heads A hD hN hfull hh hs (.inl hk)

/-- At any deterministic position the count saves a further `D - 2` steps if
a constant head is fixed and there are other heads, or if all combinations
are singular over an infinite field. This also accounts for surplus heads
beyond the first `h + 1`. -/
theorem wordSpan_eq_top_of_head_count_of_fixed_or_singular (A : ι → End F V) {k : ℕ}
    (hD : 2 ≤ finrank F V) (hN : 0 < N)
    (hfull : Submodule.span F (Set.range A) ^ N = ⊤)
    (hh : h < finrank F V)
    (hs : Steady {x | IsBasicWord (F := F) A x} h (N + finrank F V))
    (ht : ((∃ a, IsPersistentPrefix A (List.replicate (h + 1) a)) ∧
        1 < Nat.card (PersistentHead A h)) ∨
      (Infinite F ∧ ∀ X ∈ Submodule.span F (Set.range A), ¬IsUnit X))
    (hk : finrank F V ^ 2 + h + 1 ≤ k + (finrank F V - 1) +
      Nat.card (PersistentHead A h)) :
    Submodule.span F (Set.range A) ^ k = ⊤ :=
  span_of_deterministic_heads A hD hN hfull hh hs (.inr ⟨ht, hk⟩)

end Wielandt
