/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import QICLean.Init.EmptyIndex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Growth along a map of a finite set

Each vertex `i` has an integer `g i n` bounded by `b i`. Assume the deficit
at time `n+1` is at most the deficit at its successor at time `n`. In the
case of equality, suppose all later values are bounded above by those of
the successor one step earlier. If all vertices eventually reach capacity,
we can bound the time to saturation by a sum of local costs.

On a permutation, the total grows strictly until full. If the successor
map misses a vertex, first solve on its image, then take one more step.
-/

@[expose] public section

namespace Finset

variable {ι : Type*}

private theorem growth_on_permutation [DecidableEq ι] (s : Finset ι) (f : ι → ι)
    (b : ι → ℕ) (g : ι → ℕ → ℕ) (hs : s.image f = s)
    (hle : ∀ i n, g i n ≤ b i)
    (hsat : ∃ N, ∀ n ≥ N, ∀ i, g i n = b i)
    (hstep : ∀ i n, b i + g (f i) n ≤ b (f i) + g i (n + 1))
    (hstall : ∀ i n, b i + g (f i) n = b (f i) + g i (n + 1) →
      ∀ m ≥ n, g i (m + 1) ≤ g (f i) m)
    (n : ℕ) (hn : ∑ i ∈ s, b i ≤ (∑ i ∈ s, g i 0) + n) :
    ∀ i ∈ s, g i n = b i := by
  let G (j : ℕ) := ∑ i ∈ s, g i j
  let B := ∑ i ∈ s, b i
  have hsum (a : ι → ℕ) : ∑ i ∈ s, a (f i) = ∑ i ∈ s, a i := by
    rw [← sum_image (card_image_iff.mp (congrArg card hs)), hs]
  have hadd (a c : ι → ℕ) : ∑ i ∈ s, (a i + c (f i)) = ∑ i ∈ s, a i + ∑ i ∈ s, c i := by
    rw [sum_add_distrib, hsum c]
  have hmono (j : ℕ) : G j ≤ G (j + 1) := by
    have ht := sum_le_sum (s := s) (fun i _ ↦ hstep i j)
    rw [hadd b (fun i ↦ g i j), sum_add_distrib, hsum b] at ht
    exact Nat.le_of_add_le_add_left ht
  have hstrict (j : ℕ) (hj : G j < B) : G j < G (j + 1) := by
    refine lt_of_le_of_ne (hmono j) fun heq ↦ ?_
    have hh := (sum_eq_sum_iff_of_le (s := s) (fun i _ ↦ hstep i j)).mp (by
      rw [hadd b (fun i ↦ g i j), sum_add_distrib, hsum b, show
        (∑ i ∈ s, g i j) = ∑ i ∈ s, g i (j + 1) from heq])
    have hbound (m : ℕ) (hm : j ≤ m) : G m ≤ G j := by
      induction m, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih =>
        have ht := sum_le_sum (s := s) (fun i hi ↦ hstall i j (hh i hi) m hm)
        rw [hsum (fun i ↦ g i m)] at ht
        exact ht.trans ih
    obtain ⟨N, hN⟩ := hsat
    have hB : G (j + N) = B := sum_congr rfl fun i _ ↦ hN _ (Nat.le_add_left _ _) i
    exact hj.not_ge (hB ▸ hbound (j + N) (Nat.le_add_right _ _))
  have hinc (m : ℕ) : B ≤ G m ∨ G 0 + m ≤ G m := by
    induction m with
    | zero => exact Or.inr (by simp)
    | succ m ih =>
      rcases le_or_gt B (G m) with h | h
      · exact Or.inl (h.trans (hmono m))
      · exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt (ih.resolve_left h.not_ge) (hstrict m h)))
  have hB : B ≤ G n := (hinc n).elim id (fun h ↦ hn.trans h)
  exact (sum_eq_sum_iff_of_le (fun i _ ↦ hle i n)).mp (le_antisymm
    (sum_le_sum fun i _ ↦ hle i n) hB)

/-- A bound on the time to saturation of a finite successor system.
The positive cost at a vertex need only dominate its initial deficit. -/
theorem growth_along_successor (s : Finset ι) (f : ι → ι)
    (b c : ι → ℕ) (g : ι → ℕ → ℕ)
    (hs : ∀ i ∈ s, f i ∈ s)
    (hc : ∀ i, 0 < c i ∧ b i ≤ g i 0 + c i)
    (hle : ∀ i n, g i n ≤ b i)
    (hsat : ∃ N, ∀ n ≥ N, ∀ i, g i n = b i)
    (hstep : ∀ i n, b i + g (f i) n ≤ b (f i) + g i (n + 1))
    (hstall : ∀ i n, b i + g (f i) n = b (f i) + g i (n + 1) →
      ∀ m ≥ n, g i (m + 1) ≤ g (f i) m)
    (n : ℕ) (hn : ∑ i ∈ s, c i ≤ n) :
    ∀ i ∈ s, g i n = b i := by
  classical
  induction s using Finset.strongInductionOn generalizing n with
  | _ s ih =>
    have hsub : s.image f ⊆ s := image_subset_iff.mpr hs
    rcases eq_or_ssubset_of_subset hsub with heq | hlt
    · apply growth_on_permutation s f b g heq hle hsat hstep hstall
      have hsum := sum_le_sum (s := s) (fun i _ ↦ (hc i).2)
      rw [sum_add_distrib] at hsum
      exact hsum.trans (Nat.add_le_add_left hn _)
    · obtain ⟨a, ha, hmiss⟩ := (ssubset_iff_of_subset hsub).mp hlt
      have hlt' : ∑ i ∈ s.image f, c i < n := by
        have h := sum_le_sum_of_subset (f := c) (show s.image f ⊆ s.erase a from
          fun i hi ↦ mem_erase.mpr ⟨by rintro rfl; contradiction, hsub hi⟩)
        rw [← sum_erase_add s c ha] at hn
        have := (hc a).1
        omega
      cases n with
      | zero => omega
      | succ n =>
        have hrec := ih _ hlt (image_subset_iff.mp (image_mono f hsub)) n
          (Nat.le_of_lt_succ hlt')
        intro i hi
        have := hstep i n
        rw [hrec _ (mem_image_of_mem f hi)] at this
        have := hle i (n + 1)
        omega

private theorem exists_closed_avoiding [Finite ι] (f : ι → ι)
    (hp : Function.Surjective f → Nontrivial ι ∧ ∃ p, f p = p) (i : ι) :
    ∃ s : Finset ι, ∃ a : ι, a ∉ s ∧ f i ∈ s ∧ ∀ j ∈ s, f j ∈ s := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  by_cases h : Function.Surjective f
  · obtain ⟨_, p, hp⟩ := hp h
    have hi := (Finite.injective_iff_surjective).mpr h
    by_cases he : i = p
    · obtain ⟨a, ha⟩ := exists_ne p
      exact ⟨{p}, a, by simp [ha], by simp [he, hp], by simp [hp]⟩
    · have hne (j : ι) (hj : j ≠ p) : f j ≠ p := fun heq ↦ hj (hi (heq.trans hp.symm))
      exact ⟨univ.erase p, p, notMem_erase _ _, by simp [hne i he],
        fun j hj ↦ by simp [hne j (mem_erase.mp hj).1]⟩
  · obtain ⟨a, ha⟩ : ∃ a, ∀ j, f j ≠ a := by simpa [Function.Surjective] using h
    exact ⟨univ.erase a, a, notMem_erase _ _, by simp [ha], fun j _ ↦ by simp [ha]⟩

/-- If the successor map misses a vertex or fixes one in a nontrivial
set, each successor belongs to a proper closed subset. One step then suffices
beyond the sum of the costs with one vertex removed. -/
theorem growth_along_successor_of_fixed_or_missing [Fintype ι] (f : ι → ι)
    (b c : ι → ℕ) (g : ι → ℕ → ℕ)
    (hp : Function.Surjective f → Nontrivial ι ∧ ∃ p, f p = p)
    (hc : ∀ i, 0 < c i ∧ b i ≤ g i 0 + c i)
    (hle : ∀ i n, g i n ≤ b i)
    (hsat : ∃ N, ∀ n ≥ N, ∀ i, g i n = b i)
    (hstep : ∀ i n, b i + g (f i) n ≤ b (f i) + g i (n + 1))
    (hstall : ∀ i n, b i + g (f i) n = b (f i) + g i (n + 1) →
      ∀ m ≥ n, g i (m + 1) ≤ g (f i) m)
    (n : ℕ) (hn : ∀ a, ∑ i, c i + 1 ≤ n + c a) :
    ∀ i, g i n = b i := by
  classical
  intro i
  obtain ⟨s, a, ha, hi, hs⟩ := exists_closed_avoiding f hp i
  have hlt : ∑ j ∈ s, c j < n := by
    have h := sum_le_sum_of_subset (f := c) (show s ⊆ univ.erase a from fun j hj ↦
      mem_erase.mpr ⟨by rintro rfl; contradiction, mem_univ _⟩)
    specialize hn a
    rw [← sum_erase_add univ c (mem_univ a)] at hn
    omega
  cases n with
  | zero => omega
  | succ n =>
    have h := growth_along_successor s f b c g hs hc hle hsat hstep hstall n
      (Nat.le_of_lt_succ hlt) _ hi
    have := hstep i n
    have := hle i (n + 1)
    omega


end Finset
