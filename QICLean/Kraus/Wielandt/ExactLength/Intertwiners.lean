/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.Restriction
public import QICLean.Kraus.Wielandt.ExactLength.Commutator
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Cyclic inputs and pairs of letters with the same characteristic polynomial

A vector still missing an output at length `n² - n + 1` has to be cyclic for
each invertible letter. For two letters with the same characteristic polynomial,
assigning the value of an intertwiner on that vector determines it freely.
-/

@[expose] public section

namespace Wielandt

open Module LinearMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
  {S : Submodule F (End F V)} {A B : End F V} {N k : ℕ} {x : V}

private theorem charpoly_recurrence (A : End F V) (x : V) :
    (A ^ finrank F V) x =
      -∑ i ∈ Finset.range (finrank F V), A.charpoly.coeff i • (A ^ i) x := by
  have he := A.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
    A.charpoly_monic.coeff_natDegree, one_smul, A.charpoly_natDegree] at he
  have h := LinearMap.congr_fun he x
  rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.zero_apply] at h
  exact eq_neg_of_add_eq_zero_right h

/-- If a nonzero input still misses a direction at the candidate sharp bound,
its first `n` iterates under any invertible letter form a basis. -/
theorem exists_cyclic_basis_of_missing (hA : A ∈ S) (hu : IsUnit A)
    (hN : 0 < N) (hfull : S ^ N = ⊤) (hx : x ≠ 0)
    (hk : finrank F V ^ 2 - finrank F V + 1 ≤ k)
    (hbad : ¬ ∀ y : V, ∃ T ∈ S ^ k, T x = y) :
    ∃ b : Basis (Fin (finrank F V)) F V, ∀ i, b i = (A ^ i.val) x := by
  let : Nontrivial V := ⟨x, 0, hx⟩
  have hn : 0 < finrank F V := finrank_pos
  let f (i : Fin (finrank F V)) := (A ^ i.val) x
  let U := Submodule.span F (Set.range f)
  have hm (i : ℕ) (hi : i < finrank F V) : (A ^ i) x ∈ U :=
    Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hxU : x ∈ U := by simpa using hm 0 hn
  have hi : U ≤ U.comap A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change A ((A ^ i.val) x) ∈ U
    rw [← mul_apply_eq_comp, ← pow_succ']
    rcases lt_or_eq_of_le (show i.val + 1 ≤ finrank F V from i.isLt) with hl | he
    · exact hm _ hl
    · rw [he, charpoly_recurrence]
      exact U.neg_mem (U.sum_mem fun j hj ↦ U.smul_mem _ (hm j (Finset.mem_range.mp hj)))
  have htop : U = ⊤ := by
    by_contra hne
    have ht := lt_finrank_mul_of_missing (U := U) hA hu hN hfull (fun _ h ↦ hi h) hx hxU hbad
    have hh := Nat.mul_le_mul_left (finrank F V) (Submodule.finrank_lt hne)
    rw [Nat.mul_succ, ← pow_two] at hh
    omega
  refine ⟨basisOfTopLeSpanOfCardEqFinrank f htop.ge (Fintype.card_fin _), ?_⟩
  simp [f]

private theorem finrank_range_sylvester_of_charpoly_eq (hc : A.charpoly = B.charpoly)
    (b : Basis (Fin (finrank F V)) F V) (hb : ∀ i, b i = (A ^ i.val) x) (hn : 0 < finrank F V) :
    finrank F (range (mulLeft F B - mulRight F A)) ≤ finrank F V ^ 2 - finrank F V := by
  let L := mulLeft F B - mulRight F A
  have hs : Function.Surjective ((applyₗ (R := F) x).comp (ker L).subtype) := by
    intro y
    let T := b.constr F (fun i ↦ (B ^ i.val) y)
    have ht (i : ℕ) (hi : i < finrank F V) : T ((A ^ i) x) = (B ^ i) y := by
      rw [← hb ⟨i, hi⟩]
      exact b.constr_basis _ _ _
    have he : B * T = T * A := by
      apply b.ext
      intro i
      rw [hb, mul_apply_eq_comp, ht i.val i.isLt, mul_apply_eq_comp,
        ← mul_apply_eq_comp B, ← mul_apply_eq_comp A, ← pow_succ', ← pow_succ']
      rcases lt_or_eq_of_le (show i.val + 1 ≤ finrank F V from i.isLt) with hl | he
      · exact (ht _ hl).symm
      rw [he, charpoly_recurrence, charpoly_recurrence, map_neg, map_sum, hc]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by rw [map_smul, ht j (Finset.mem_range.mp hj)]
    refine ⟨⟨T, sub_eq_zero.mpr he⟩, ?_⟩
    change T x = y
    simpa using ht 0 hn
  have hl := finrank_le_finrank_of_surjective hs
  have hr := L.finrank_range_add_finrank_ker
  rw [finrank_linearMap, ← pow_two] at hr
  change finrank F (range L) ≤ _
  omega

/-- In the presence of a missing direction, two invertible letters with the same
characteristic polynomial give equal left and right translates of some word space. -/
theorem exists_pow_translate_of_charpoly_eq (hA : A ∈ S) (hu : IsUnit A) (hB : B ∈ S)
    (hc : A.charpoly = B.charpoly) (hN : 0 < N) (hfull : S ^ N = ⊤) (hx : x ≠ 0)
    (hk : finrank F V ^ 2 - finrank F V + 1 ≤ k)
    (hbad : ¬ ∀ y : V, ∃ T ∈ S ^ k, T x = y) :
    ∃ j : ℕ, 0 < j ∧ j ≤ k ∧ ∀ X ∈ S ^ j, B * X ∈ (S ^ j).map (mulRight F A) := by
  obtain ⟨b, hb⟩ := exists_cyclic_basis_of_missing hA hu hN hfull hx hk hbad
  let : Nontrivial V := ⟨x, 0, hx⟩
  by_contra he
  have ht : S ^ k = ⊤ := pow_eq_top_of_sylvester hA hu hB
    (fun j hj hj' _ hm ↦ he ⟨j, hj, hj', hm⟩)
    (lt_of_le_of_lt (finrank_range_sylvester_of_charpoly_eq hc b hb finrank_pos) hk)
  apply hbad
  intro y
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one F hx
  exact ⟨φ.smulRight y, by rw [ht]; exact Submodule.mem_top, by simp [hφ]⟩

end Wielandt
