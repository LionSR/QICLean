/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Basic
public import QICLean.Init.EmptyIndex
import Mathlib.Data.Finset.Interval

/-!
# Möbius inversion over the copies of two replicas

The copies of the Rényi-2 replica contraction of `m + 1` parties are the points `r ∈ F_2^m`. Every
function `f : F_2^m → F_2` is uniquely a sum `f(r) = Σ_{A ⊆ supp r} f̂(A)`, with the Möbius
coefficients `f̂(A) = Σ_{supp s ⊆ A} f(s)` (over `F_2` the signs disappear). The function `f` is
invariant under the translation by the `a`-th unit vector if and only if `f̂(A) = 0` for every
`A ∋ a`. The number of `r` with `A ⊆ supp r` is `2^{m - |A|}`, odd only for `A` the whole index set.

## Main definitions

* `ReplicaMobius.supp` — the support of `r ∈ F_2^m`.
* `ReplicaMobius.cell` — the indicator of `A ⊆ supp r`.
* `ReplicaMobius.mobius` — the Möbius coefficients `f̂`.

## Main results

* `ReplicaMobius.sum_cell` — `Σ_r [A ⊆ supp r] = [A = univ]` in `F_2`.
* `ReplicaMobius.sum_cell_mul_mobius` — the inversion formula.
* `ReplicaMobius.mobius_eq_zero_of_invariant`, `ReplicaMobius.invariant_of_mobius_eq_zero` —
  translation invariance in terms of the coefficients.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace ReplicaMobius

variable {m : ℕ}

/-- The support of `r ∈ F_2^m`. -/
def supp (r : Fin m → ZMod 2) : Finset (Fin m) := univ.filter fun i ↦ r i ≠ 0

/-- The indicator vector of a set of indices. -/
def ind (T : Finset (Fin m)) : Fin m → ZMod 2 := fun i ↦ if i ∈ T then 1 else 0

theorem zmod_two_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by revert t; decide

@[simp] theorem supp_ind (T : Finset (Fin m)) : supp (ind T) = T := by
  ext i; by_cases h : i ∈ T <;> simp [supp, ind, h]

@[simp] theorem ind_supp (r : Fin m → ZMod 2) : ind (supp r) = r := by
  funext i
  rcases zmod_two_cases (r i) with h | h <;> simp [supp, ind, h]

/-- The functions on the indices with values in `F_2` are the subsets of the indices. -/
def suppEquiv : (Fin m → ZMod 2) ≃ Finset (Fin m) where
  toFun := supp
  invFun := ind
  left_inv := ind_supp
  right_inv := supp_ind

theorem supp_injective : Function.Injective (supp (m := m)) := suppEquiv.injective

theorem mem_supp_add_single (r : Fin m → ZMod 2) (a i : Fin m) :
    i ∈ supp (r + Pi.single a 1) ↔ (i ∈ supp r ↔ i ≠ a) := by
  by_cases hi : i = a
  · subst hi
    rcases zmod_two_cases (r i) with h | h <;>
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
        Pi.single_eq_same, h, ne_eq] <;> decide
  · simp [supp, hi, Pi.single_apply]

/-- The indicator of `A ⊆ supp r`. -/
def cell (A : Finset (Fin m)) (r : Fin m → ZMod 2) : ZMod 2 := if A ⊆ supp r then 1 else 0

/-- The Möbius coefficients `f̂(A) = Σ_{supp s ⊆ A} f(s)`. -/
def mobius (f : (Fin m → ZMod 2) → ZMod 2) (A : Finset (Fin m)) : ZMod 2 :=
  ∑ s, if supp s ⊆ A then f s else 0

theorem cell_mul_cell (A B : Finset (Fin m)) (r : Fin m → ZMod 2) :
    cell A r * cell B r = cell (A ∪ B) r := by
  simp only [cell, Finset.union_subset_iff]
  split_ifs <;> simp_all

/-- The number of sets between `S` and `T`, modulo two. -/
theorem sum_Icc_indicator (S T : Finset (Fin m)) :
    (∑ A : Finset (Fin m), if S ⊆ A ∧ A ⊆ T then (1 : ZMod 2) else 0) =
      if S = T then 1 else 0 := by
  rw [Finset.sum_boole]
  have hset : (univ.filter fun A : Finset (Fin m) ↦ S ⊆ A ∧ A ⊆ T) = Finset.Icc S T := by
    ext A; simp
  rw [hset]
  by_cases hST : S ⊆ T
  · rw [Finset.card_Icc_finset hST]
    by_cases h : S = T
    · subst h; simp
    · have hlt : S.card < T.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hST, h⟩)
      obtain ⟨k, hk⟩ : ∃ k, T.card - S.card = k + 1 := ⟨T.card - S.card - 1, by omega⟩
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, hk, Nat.cast_pow, pow_succ]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, mul_zero]
  · rw [Finset.Icc_eq_empty (fun h ↦ hST h),
      ite_eq_right_iff.mpr fun h ↦ absurd (Finset.subset_of_eq h) hST]
    simp

/-- **The parity count.** The number of `r` with `A ⊆ supp r` is odd only for `A = univ`. -/
theorem sum_cell (A : Finset (Fin m)) :
    ∑ r, cell A r = if A = univ then 1 else 0 := by
  rw [← suppEquiv.symm.sum_comp]
  have := sum_Icc_indicator A (univ : Finset (Fin m))
  simp only [Finset.subset_univ, and_true] at this
  rw [← this]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp [cell, suppEquiv]

/-- **The inversion formula** `f(r) = Σ_A [A ⊆ supp r] f̂(A)`. -/
theorem sum_cell_mul_mobius (f : (Fin m → ZMod 2) → ZMod 2) (r : Fin m → ZMod 2) :
    ∑ A, cell A r * mobius f A = f r := by
  simp only [mobius, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  have h (s : Fin m → ZMod 2) :
      (∑ A, if supp s ⊆ A then cell A r * f s else 0) = if s = r then f s else 0 := by
    have := sum_Icc_indicator (supp s) (supp r)
    rw [← ite_congr (propext supp_injective.eq_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    rw [show (if supp s = supp r then f s else 0) = (if supp s = supp r then 1 else 0) * f s by
      split_ifs <;> simp, ← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp only [cell]
    split_ifs <;> simp_all
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The Möbius coefficients of a sum `Σ_A [A ⊆ supp r] c(A)` are the `c(A)`. -/
theorem mobius_sum_cell_mul (c : Finset (Fin m) → ZMod 2) (B : Finset (Fin m)) :
    mobius (fun r ↦ ∑ A, cell A r * c A) B = c B := by
  have h (s : Fin m → ZMod 2) : (if supp s ⊆ B then ∑ A, cell A s * c A else 0) =
      ∑ A, (if A ⊆ supp s ∧ supp s ⊆ B then (1 : ZMod 2) else 0) * c A := by
    split_ifs with hs
    · refine Finset.sum_congr rfl fun A _ ↦ ?_
      simp [cell, hs]
    · simp [hs]
  simp only [mobius, h]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  have h2 (A : Finset (Fin m)) :
      (∑ s : Fin m → ZMod 2, if A ⊆ supp s ∧ supp s ⊆ B then (1 : ZMod 2) else 0) =
        if A = B then 1 else 0 := by
    rw [← sum_Icc_indicator A B, ← suppEquiv.sum_comp]
    rfl
  simp only [h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The sum over all copies is the top Möbius coefficient. -/
theorem sum_eq_mobius_univ (f : (Fin m → ZMod 2) → ZMod 2) : ∑ r, f r = mobius f univ := by
  simp [mobius]

/-- Translation by a unit vector `e_a` with `a ∉ A` does not change `A ⊆ supp r`. -/
theorem cell_add_single {A : Finset (Fin m)} {a : Fin m} (ha : a ∉ A) (r : Fin m → ZMod 2) :
    cell A (r + Pi.single a 1) = cell A r := by
  have : A ⊆ supp (r + Pi.single a 1) ↔ A ⊆ supp r := by
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
    · have := (mem_supp_add_single r a i).mp (h hi)
      exact this.mpr (fun e ↦ ha (e ▸ hi))
    · exact (mem_supp_add_single r a i).mpr ⟨fun _ e ↦ ha (e ▸ hi), fun _ ↦ h hi⟩
  simp only [cell, this]

/-- Translation by `e_a` with `a ∈ A` does not change `supp r ⊆ A`. -/
theorem supp_add_single_subset_iff {A : Finset (Fin m)} {a : Fin m} (ha : a ∈ A)
    {r : Fin m → ZMod 2} : supp (r + Pi.single a 1) ⊆ A ↔ supp r ⊆ A := by
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · by_cases hia : i = a
    · exact hia ▸ ha
    · exact h ((mem_supp_add_single r a i).mpr ⟨fun _ ↦ hia, fun _ ↦ hi⟩)
  · by_cases hia : i = a
    · exact hia ▸ ha
    · exact h (((mem_supp_add_single r a i).mp hi).mpr hia)

/-- **Invariant functions have vanishing coefficients** on the sets containing the direction of the
translation. -/
theorem mobius_eq_zero_of_invariant {f : (Fin m → ZMod 2) → ZMod 2} {a : Fin m}
    (hf : ∀ r, f (r + Pi.single a 1) = f r) {A : Finset (Fin m)} (ha : a ∈ A) :
    mobius f A = 0 := by
  unfold mobius
  refine Finset.sum_involution (fun r _ ↦ r + Pi.single a 1) (fun r _ ↦ ?_) (fun r _ _ ↦ ?_)
    (fun r _ ↦ Finset.mem_univ _) (fun r _ ↦ ?_)
  · have hs := supp_add_single_subset_iff (r := r) ha
    simp only [hs, hf]
    split_ifs <;> exact CharTwo.add_self_eq_zero _
  · intro h
    have := congrFun h a
    simp at this
  · simp [add_assoc, ← Pi.single_add, show (1 + 1 : ZMod 2) = 0 from rfl]

/-- **Vanishing coefficients give an invariant function.** -/
theorem invariant_of_mobius_eq_zero {f : (Fin m → ZMod 2) → ZMod 2} {a : Fin m}
    (hf : ∀ A, a ∈ A → mobius f A = 0) (r : Fin m → ZMod 2) :
    f (r + Pi.single a 1) = f r := by
  rw [← sum_cell_mul_mobius f r, ← sum_cell_mul_mobius f (r + Pi.single a 1)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases ha : a ∈ A
  · simp [hf A ha]
  · rw [cell_add_single ha]

/-- A function with vanishing coefficients vanishes. -/
theorem eq_zero_of_mobius_eq_zero {f : (Fin m → ZMod 2) → ZMod 2} (hf : ∀ A, mobius f A = 0)
    (r : Fin m → ZMod 2) : f r = 0 := by
  rw [← sum_cell_mul_mobius f r]; simp [hf]

theorem mobius_add (f g : (Fin m → ZMod 2) → ZMod 2) (A : Finset (Fin m)) :
    mobius (f + g) A = mobius f A + mobius g A := by
  simp only [mobius, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp

theorem mobius_smul (c : ZMod 2) (f : (Fin m → ZMod 2) → ZMod 2) (A : Finset (Fin m)) :
    mobius (fun r ↦ c * f r) A = c * mobius f A := by
  simp only [mobius, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp

theorem mobius_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin m → ZMod 2) → ZMod 2)
    (A : Finset (Fin m)) : mobius (fun r ↦ ∑ i ∈ s, f i r) A = ∑ i ∈ s, mobius (f i) A := by
  simp only [mobius]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs <;> simp

end ReplicaMobius
