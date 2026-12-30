/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.Incidence
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Sets
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Maximum weight of disjoint terms

The optimization is over labels so parallel terms need no special
treatment. Empty supports can always be discarded.
-/

@[expose] public section

open Finset

namespace Incidence

variable {V ι : Type*} {T : ι → Finset V} {I : Finset ι} {d : ι → ℝ} {B C : ℝ}

/-- A set of nonempty, pairwise disjoint supports. -/
structure IsMatching (T : ι → Finset V) (I : Finset ι) : Prop where
  /-- Chosen terms have a site. -/
  nonempty : ∀ i ∈ I, (T i).Nonempty
  /-- No site is used twice. -/
  disjoint : Set.Pairwise (↑I) fun i j ↦ Disjoint (T i) (T j)

theorem isMatching_empty (T : ι → Finset V) : IsMatching T ∅ := by
  exact ⟨by simp, by simp⟩

theorem IsMatching.mono {J : Finset ι} (h : IsMatching T I) (hj : J ⊆ I) :
    IsMatching T J :=
  ⟨fun i hi ↦ h.nonempty i (hj hi), fun _ hi _ hk ↦ h.disjoint (hj hi) (hj hk)⟩

theorem IsMatching.card_mul_le [Fintype V] (h : IsMatching T I) {n : ℕ}
    (ht : ∀ i ∈ I, n ≤ (T i).card) : I.card * n ≤ Fintype.card V := by
  classical
  calc
    _ = ∑ _i ∈ I, n := by simp
    _ ≤ ∑ i ∈ I, (T i).card := sum_le_sum ht
    _ = (I.biUnion T).card := (card_biUnion h.disjoint).symm
    _ ≤ _ := card_le_univ _

/-- The full site budget can be assigned to every selected term. -/
theorem packing_of_disjoint [Fintype ι] [DecidableEq V] [DecidableEq ι]
    (hd : Set.Pairwise (↑I) fun i j ↦ Disjoint (T i) (T j)) (hb : 0 ≤ B) :
    Packing T (fun _ ↦ B) (fun i ↦ if i ∈ I then B else 0) := by
  refine ⟨fun i ↦ by by_cases hi : i ∈ I <;> simp [hi, hb], fun x ↦ ?_⟩
  rw [sum_ite_mem, sum_const, nsmul_eq_mul]
  refine mul_le_of_le_one_left hb (Nat.cast_le_one.mpr (card_le_one_iff.mpr ?_))
  intro i j hi hj
  obtain ⟨hi, hi'⟩ := mem_inter.mp hi
  obtain ⟨hj, hj'⟩ := mem_inter.mp hj
  by_contra hij
  exact disjoint_left.mp (hd hi' hj' hij) (mem_filter.mp hi).2 (mem_filter.mp hj).2

/-- Maximum total demand achievable on a matching. -/
noncomputable def matchingValue (T : ι → Finset V) (d : ι → ℝ) : ℝ :=
  sSup {r | ∃ I, IsMatching T I ∧ ∑ i ∈ I, d i = r}

variable [Finite ι]

theorem isGreatest_matchingValue (T : ι → Finset V) (d : ι → ℝ) :
    IsGreatest {r | ∃ I, IsMatching T I ∧ ∑ i ∈ I, d i = r} (matchingValue T d) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨I, hI, h⟩ := exists_max_image (univ.filter (IsMatching T)) (fun J ↦ ∑ i ∈ J, d i)
    ⟨∅, mem_filter.mpr ⟨mem_univ _, isMatching_empty T⟩⟩
  have hi := (mem_filter.mp hI).2
  have hg : IsGreatest {r | ∃ J, IsMatching T J ∧ ∑ i ∈ J, d i = r} (∑ i ∈ I, d i) := by
    refine ⟨⟨I, hi, rfl⟩, ?_⟩
    rintro _ ⟨J, hJ, rfl⟩
    exact h J (mem_filter.mpr ⟨mem_univ _, hJ⟩)
  rw [matchingValue, hg.csSup_eq]
  exact hg

theorem exists_matchingValue (T : ι → Finset V) (d : ι → ℝ) :
    ∃ I, IsMatching T I ∧ ∑ i ∈ I, d i = matchingValue T d :=
  (isGreatest_matchingValue T d).1

theorem IsMatching.sum_le (h : IsMatching T I) (d : ι → ℝ) :
    ∑ i ∈ I, d i ≤ matchingValue T d :=
  (isGreatest_matchingValue T d).2 ⟨I, h, rfl⟩

theorem matchingValue_nonneg (T : ι → Finset V) (d : ι → ℝ) : 0 ≤ matchingValue T d := by
  simpa using (isMatching_empty T).sum_le d

theorem matchingValue_le_iff :
    matchingValue T d ≤ C ↔ ∀ I, IsMatching T I → ∑ i ∈ I, d i ≤ C := by
  obtain ⟨I, hi, he⟩ := exists_matchingValue T d
  exact ⟨fun h _ hj ↦ (hj.sum_le d).trans h, fun h ↦ he.ge.trans (h I hi)⟩

omit [Finite ι] in
/-- Relabel a matching in a larger family while keeping every support. -/
theorem IsMatching.lift {κ : Type*} {J : Finset κ} {S : κ → Finset V}
    (h : IsMatching S J) (ht : ∀ j ∈ J, ∃ i ∈ I, T i = S j) (f : Finset V → ℝ) :
    ∃ K ⊆ I, IsMatching T K ∧ ∑ i ∈ K, f (T i) = ∑ j ∈ J, f (S j) := by
  classical
  choose u hu he using fun j : J ↦ ht j j.property
  have hi : Function.Injective u := by
    intro j k hjk
    by_contra hn
    obtain ⟨x, hx⟩ := h.nonempty _ j.property
    have hx' : x ∈ S k := by rw [← he k, ← hjk, he]; exact hx
    exact disjoint_left.mp (h.disjoint j.property k.property (fun e ↦ hn (Subtype.ext e))) hx hx'
  refine ⟨univ.image u, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact hu j
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    rw [he]
    exact h.nonempty _ j.property
  · intro i hi j hj hij
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    obtain ⟨b, _, rfl⟩ := mem_image.mp hj
    rw [he, he]
    exact h.disjoint a.property b.property fun e ↦ hij (congrArg u (Subtype.ext e))
  rw [sum_image (hi.injOn)]
  simp only [he]
  exact J.sum_attach (fun j ↦ f (S j))

end Incidence
