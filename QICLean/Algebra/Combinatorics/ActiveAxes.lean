/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-!
# Coordinate axes used by a set of small Hamming diameter

Among any three points, the private axes of two distinct points
are disjoint. All of these axes separate the two points. Thus we can
remove a point and lose at most half the diameter in active axes.
The argument works for arbitrary alphabets.
-/

@[expose] public section

namespace Nat

/-- Maximum number of varying coordinates for at most `k` points of
Hamming diameter `r`, with sufficiently many available coordinates. -/
def axisCount (k r : ℕ) : ℕ :=
  if 2 ≤ k then r + (k - 2) * (r / 2) else 0

@[simp] theorem axisCount_zero (r : ℕ) : axisCount 0 r = 0 := by simp [axisCount]
@[simp] theorem axisCount_one (r : ℕ) : axisCount 1 r = 0 := by simp [axisCount]
@[simp] theorem axisCount_add_two (k r : ℕ) :
    axisCount (k + 2) r = r + k * (r / 2) := by simp [axisCount]

theorem axisCount_mono {k l : ℕ} (h : k ≤ l) (r : ℕ) :
    axisCount k r ≤ axisCount l r := by
  unfold axisCount
  split
  · rw [ite_eq_left (by omega : 2 ≤ l)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h _)) _
  exact zero_le _

end Nat

namespace Finset

variable {V I : Type*} [Fintype I] {X : I → Type*} [∀ i, DecidableEq (X i)]
  (f : V → ∀ i, X i) {Z W : Finset V} {r : ℕ}

/-- Coordinates on which two points differ. -/
def differingAxes (x y : V) : Finset I :=
  univ.filter fun i ↦ f x i ≠ f y i

/-- Coordinates that are nonconstant on a finite set. -/
def activeAxes (Z : Finset V) : Finset I :=
  univ.filter fun i ↦ ∃ x ∈ Z, ∃ y ∈ Z, f x i ≠ f y i

@[simp] theorem mem_differingAxes {i : I} {x y : V} :
    i ∈ differingAxes f x y ↔ f x i ≠ f y i := by simp [differingAxes]

@[simp] theorem mem_activeAxes {i : I} :
    i ∈ activeAxes f Z ↔ ∃ x ∈ Z, ∃ y ∈ Z, f x i ≠ f y i := by simp [activeAxes]

theorem activeAxes_mono (h : W ⊆ Z) : activeAxes f W ⊆ activeAxes f Z := by
  intro i hi
  obtain ⟨x, hx, y, hy, he⟩ := (mem_activeAxes f).mp hi
  exact (mem_activeAxes f).mpr ⟨x, h hx, y, h hy, he⟩

theorem eq_on_inactive {i : I} (hi : i ∉ activeAxes f Z)
    {x y : V} (hx : x ∈ Z) (hy : y ∈ Z) : f x i = f y i := by
  by_contra he
  exact hi ((mem_activeAxes f).mpr ⟨x, hx, y, hy, he⟩)

section

variable [DecidableEq V] [DecidableEq I]

private def privateAxes (Z : Finset V) (x : V) :=
  activeAxes f Z \ activeAxes f (Z.erase x)

private theorem mem_private_ne {i : I} {x y : V} (hi : i ∈ privateAxes f Z x)
    (hy : y ∈ Z) (hxy : x ≠ y) : f x i ≠ f y i := by
  obtain ⟨ha, hb⟩ := mem_sdiff.mp hi
  intro he
  have hs (z : V) (hz : z ∈ Z) : f z i = f y i := by
    by_cases h : z = x
    · exact h ▸ he
    exact eq_on_inactive f hb (mem_erase.mpr ⟨h, hz⟩) (mem_erase.mpr ⟨hxy.symm, hy⟩)
  obtain ⟨u, hu, v, hv, huv⟩ := (mem_activeAxes f).mp ha
  exact huv ((hs u hu).trans (hs v hv).symm)

private theorem private_sum_le {x y z : V} (hx : x ∈ Z) (hy : y ∈ Z) (hz : z ∈ Z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (privateAxes f Z x).card + (privateAxes f Z y).card ≤ (differingAxes f x y).card := by
  have hd : Disjoint (privateAxes f Z x) (privateAxes f Z y) := by
    refine disjoint_left.mpr fun i hi hj ↦ mem_private_ne f hi hz hxz ?_
    exact eq_on_inactive f (mem_sdiff.mp hj).2 (mem_erase.mpr ⟨hxy, hx⟩)
      (mem_erase.mpr ⟨hyz.symm, hz⟩)
  rw [← card_union_of_disjoint hd]
  refine card_le_card fun i hi ↦ (mem_differingAxes f).mpr ?_
  rcases mem_union.mp hi with hi | hi
  · exact mem_private_ne f hi hy hxy
  exact (mem_private_ne f hi hx hxy.symm).symm

private theorem exists_small_loss (hn : 2 < Z.card)
    (h : ∀ x ∈ Z, ∀ y ∈ Z, (differingAxes f x y).card ≤ r) :
    ∃ x ∈ Z, (privateAxes f Z x).card ≤ r / 2 := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp hn
  have := (private_sum_le f hx hy hz hxy hxz hyz).trans (h x hx y hy)
  by_cases he : (privateAxes f Z x).card ≤ r / 2
  · exact ⟨x, hx, he⟩
  exact ⟨y, hy, by omega⟩

end

/-- **Sharp dimension of the coordinate subspace.** After the first pair,
each new point costs at most `⌊r/2⌋` axes in a suitable order. -/
theorem card_activeAxes_le (Z : Finset V)
    (h : ∀ x ∈ Z, ∀ y ∈ Z, (differingAxes f x y).card ≤ r) :
    (activeAxes f Z).card ≤ Nat.axisCount Z.card r := by
  classical
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    by_cases hs : Z.card ≤ 1
    · have he : activeAxes f Z = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_
        obtain ⟨x, hx, y, hy, hne⟩ := (mem_activeAxes f).mp hi
        exact hne (congrArg (fun z ↦ f z i) (card_le_one_iff.mp hs hx hy))
      simp [he]
    by_cases ht : Z.card = 2
    · obtain ⟨x, y, _, rfl⟩ := card_eq_two.mp ht
      rw [ht, Nat.axisCount_add_two, Nat.zero_mul, Nat.add_zero]
      refine le_trans (card_le_card ?_) (h x (by simp) y (by simp))
      intro i hi
      obtain ⟨a, ha, b, hb, hne⟩ := (mem_activeAxes f).mp hi
      simp only [mem_insert, mem_singleton] at ha hb
      rw [mem_differingAxes]
      grind
    obtain ⟨x, hx, hsmall⟩ := exists_small_loss f (by omega : 2 < Z.card) h
    have he := ih (Z.erase x) (erase_ssubset hx)
      (fun a ha b hb ↦ h a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
    rw [card_erase_of_mem hx, Nat.axisCount, ite_eq_left (by omega : 2 ≤ Z.card - 1)] at he
    rw [Nat.axisCount, ite_eq_left (by omega : 2 ≤ Z.card),
      show Z.card - 2 = Z.card - 1 - 2 + 1 by omega, Nat.add_mul, one_mul]
    have heq := card_sdiff_add_card_eq_card (activeAxes_mono f (erase_subset x Z))
    unfold privateAxes at hsmall
    omega

end Finset
