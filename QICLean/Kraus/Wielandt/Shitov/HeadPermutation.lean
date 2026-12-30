/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Kraus.Wielandt.Shitov.WordBasis
public import Mathlib.Algebra.Module.Submodule.Range
import QICLean.Algebra.Module.LeadingMaps
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Permuted heads give an invertible linear combination

The next `h` letters read from a head are themselves a head. When
the transition permutes the heads these words are distinct. Ordered
lexicographically they make the leading row maps triangular. If the
total of the row dimensions is the whole dimension, this forces a unit
in the span over any infinite field.
-/

@[expose] public section

namespace Wielandt

open Module

variable {ι J : Type*}

private def nextLetters (f : J → J) (a : J → ι) : ℕ → J → List ι
  | 0, _ => []
  | n + 1, j => a j :: nextLetters f a n (f j)

private theorem nextLetters_eq_iterate {w : J → List ι} {a : J → ι} {f : J → J}
    {h : ℕ} (hw : ∀ j, (w j).length = h)
    (hs : ∀ j, ∃ i, w j ++ [a j] = i :: w (f j)) (j : J) :
    nextLetters f a h j = w (f^[h] j) := by
  suffices ∀ n j, ∃ u : List ι,
      w j ++ nextLetters f a n j = u ++ w (f^[n] j) ∧ u.length = n by
    obtain ⟨u, he, hl⟩ := this h j
    exact List.append_inj_right he ((hw j).trans hl.symm)
  intro n
  induction n with
  | zero => exact fun j ↦ ⟨[], by simp [nextLetters]⟩
  | succ n ih =>
    intro j
    obtain ⟨i, hi⟩ := hs j
    obtain ⟨u, hu, hl⟩ := ih (f j)
    refine ⟨i :: u, ?_, by simp [hl]⟩
    rw [nextLetters, ← List.singleton_append, ← List.append_assoc, hi,
      List.cons_append, hu, Function.iterate_succ_apply, List.cons_append]

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [LinearOrder ι]
  {W : J → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module F (W j)]
  {P : (j : J) → V →ₗ[F] W j} {A : ι → End F V} {a : J → ι} {f : J → J}

private theorem nextLetters_leading
    (hfirst : ∀ j i, i < a j → (P j).comp (A i) = 0)
    (hfull : ∀ j x, ∃ y, P j (A (a j) y) = P j x)
    (hfactor : ∀ j, ∃ T : W (f j) →ₗ[F] W j, T.comp (P (f j)) = (P j).comp (A (a j)))
    (n : ℕ) (j : J) :
    (∀ x, ∃ y, P j (wordEval A (nextLetters f a n j) y) = P j x) ∧
      ∀ v : List ι, v.length = n → v < nextLetters f a n j →
        ∀ x, P j (wordEval A v x) = 0 := by
  induction n generalizing j with
  | zero =>
    refine ⟨fun x ↦ ⟨x, by simp [nextLetters, wordEval]⟩, ?_⟩
    rintro v hv hlt
    rw [List.length_eq_zero_iff.mp hv, nextLetters] at hlt
    exact hlt.false.elim
  | succ n ih =>
    obtain ⟨T, hT⟩ := hfactor j
    have he (x : V) : P j (A (a j) x) = T (P (f j) x) :=
      (LinearMap.congr_fun hT x).symm
    constructor
    · intro x
      obtain ⟨u, hu⟩ := hfull j x
      obtain ⟨v, hv⟩ := (ih (f j)).1 u
      refine ⟨v, ?_⟩
      change P j (A (a j) (wordEval A (nextLetters f a n (f j)) v)) = P j x
      rw [he, hv, ← he, hu]
    · rintro (_ | ⟨i, v⟩) hv hlt x
      · simp at hv
      change P j (A i (wordEval A v x)) = 0
      rw [nextLetters, List.cons_lt_cons_iff] at hlt
      rcases hlt with hi | ⟨rfl, h⟩
      · exact LinearMap.congr_fun (hfirst j _ hi) _
      · rw [he, (ih (f j)).2 v (by simpa using hv) h, map_zero]

/-- If the head transitions form a permutation, the first visible
letters jointly supply a unit as soon as the row dimensions sum to `dim V`. -/
theorem exists_isUnit_of_head_permutation [Infinite F] [Module.Finite F V] [Fintype J]
    (A : ι → End F V) (w : J → List ι) {h : ℕ}
    (hw : ∀ j, (w j).length = h) (hinj : Function.Injective w)
    (hf : Function.Injective f) (hs : ∀ j, ∃ i, w j ++ [a j] = i :: w (f j))
    (P : (j : J) → V →ₗ[F] W j)
    (hfirst : ∀ j i, i < a j → (P j).comp (A i) = 0)
    (hfull : ∀ j x, ∃ y, P j (A (a j) y) = P j x)
    (hfactor : ∀ j, ∃ T : W (f j) →ₗ[F] W j, T.comp (P (f j)) = (P j).comp (A (a j)))
    (hd : ∑ j, finrank F (LinearMap.range (P j)) = finrank F V) :
    ∃ X ∈ Submodule.span F (Set.range A), IsUnit X := by
  let M (j : J) := (P j).rangeRestrict.comp (A (a j))
  let t (j : J) := nextLetters f a h (f j)
  have ht : Function.Injective t := by
    intro j k he
    unfold t at he
    rw [nextLetters_eq_iterate hw hs, nextLetters_eq_iterate hw hs] at he
    exact hf ((hf.iterate h) (hinj he))
  have htri : Function.Surjective (LinearMap.pi M) := by
    apply LinearMap.surjective_pi_of_triangular _ t ht
    intro j y
    obtain ⟨x, hx⟩ := y.property
    obtain ⟨v, hv⟩ := (nextLetters_leading hfirst hfull hfactor (h + 1) j).1 x
    refine ⟨wordEval A (t j) v, Subtype.ext (hv.trans hx), ?_⟩
    intro k hk
    obtain ⟨T, hT⟩ := hfactor k
    apply Subtype.ext
    have hlen : (t j).length = h := by unfold t; rw [nextLetters_eq_iterate hw hs, hw]
    have hz := (nextLetters_leading hfirst hfull hfactor h (f k)).2 (t j) hlen hk v
    change (P k).comp (A (a k)) (wordEval A (t j) v) = 0
    rw [← hT, LinearMap.comp_apply, hz, map_zero]
  have hd' : finrank F V = finrank F ((j : J) → LinearMap.range (P j)) := by
    rw [finrank_pi_fintype, hd]
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd').mpr htri
  apply LinearMap.exists_isUnit_mem_span_of_first A P a hfirst
  intro x hx
  apply hi
  rw [map_zero]
  exact funext fun j ↦ Subtype.ext (hx j)

end Wielandt
