/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.Delannoy
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Ring

/-!
# Exact lattice ball and sphere counts

Partition an integer ball by the first coordinate. The slices at `0`
and `1` are smaller balls in one less dimension. The rest is in
bijection with a ball of radius one less, by moving the first coordinate
one unit towards zero. These three pieces give the Delannoy recurrence.
-/

@[expose] public section

open Finset

namespace IntegerLattice

variable {d r : ℕ}

/-- Number of unit coordinate steps needed for a displacement. -/
def length (x : Fin d → ℤ) : ℕ := ∑ i, (x i).natAbs

/-- The closed ℓ¹ ball in the integer lattice. -/
def ball (d r : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ ↦ Icc (-(r : ℤ)) r).filter fun x ↦ length x ≤ r

/-- The ℓ¹ sphere in the integer lattice. -/
def sphere (d r : ℕ) : Finset (Fin d → ℤ) :=
  (ball d r).filter fun x ↦ length x = r

@[simp] theorem mem_ball {x : Fin d → ℤ} : x ∈ ball d r ↔ length x ≤ r := by
  refine mem_filter.trans ⟨And.right, fun h ↦ ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, h⟩⟩
  have hi : (x i).natAbs ≤ r :=
    (single_le_sum (f := fun k ↦ (x k).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans h
  rw [mem_Icc]
  omega

@[simp] theorem mem_sphere {x : Fin d → ℤ} : x ∈ sphere d r ↔ length x = r := by
  rw [sphere, mem_filter, mem_ball]
  exact ⟨And.right, fun h ↦ ⟨h.le, h⟩⟩

@[simp] theorem length_zero (d : ℕ) : length (0 : Fin d → ℤ) = 0 := by simp [length]

theorem length_add_le (x y : Fin d → ℤ) : length (x + y) ≤ length x + length y := by
  rw [length, length, length, ← sum_add_distrib]
  exact sum_le_sum fun _ _ ↦ Int.natAbs_add_le _ _

theorem length_cons (z : ℤ) (x : Fin d → ℤ) :
    length (Fin.cons z x : Fin (d + 1) → ℤ) = z.natAbs + length x := by
  rw [length, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, length]

private def shift (z : ℤ) : ℤ := if z ≤ 0 then z - 1 else z + 1

private def pack : ((Fin (d + 1) → ℤ) ⊕ (Fin d → ℤ)) ⊕ (Fin d → ℤ) → Fin (d + 1) → ℤ
  | .inl (.inl x) => Fin.cons (shift (x 0)) (Fin.tail x)
  | .inl (.inr x) => Fin.cons 1 x
  | .inr x => Fin.cons 0 x

private theorem pack_injective (d : ℕ) : Function.Injective (pack (d := d)) := by
  rintro ((x | x) | x) ((y | y) | y) h <;>
    simp only [pack, Fin.cons_inj, Sum.inl.injEq, Sum.inr.injEq, shift] at h ⊢
  · obtain ⟨he, ht⟩ := h
    have hz : x 0 = y 0 := by split_ifs at he <;> omega
    rw [← Fin.cons_self_tail x, hz, ht, Fin.cons_self_tail]
  all_goals first | exact h.2 | split_ifs at h <;> omega | omega

private theorem card_succ_succ (d r : ℕ) :
    (ball (d + 1) (r + 1)).card =
      (ball (d + 1) r).card + (ball d r).card + (ball d (r + 1)).card := by
  rw [← card_disjSum, ← card_disjSum]
  symm
  refine card_bij (fun x _ ↦ pack x) ?_ (fun _ _ _ _ h ↦ pack_injective d h) ?_
  · rintro ((x | x) | x) h <;>
      simp only [inl_mem_disjSum, inr_mem_disjSum, mem_ball, pack, length_cons] at h ⊢
    · have hl : length x = (x 0).natAbs + length (Fin.tail x) := Fin.sum_univ_succ _
      unfold shift
      split_ifs <;> omega
    · simpa [add_comm] using Nat.succ_le_succ h
    · simpa using h
  intro y hy
  have he : length y = (y 0).natAbs + length (Fin.tail y) := Fin.sum_univ_succ _
  rw [mem_ball, he] at hy
  by_cases h0 : y 0 = 0
  · refine ⟨.inr (Fin.tail y), ?_, ?_⟩
    · rw [inr_mem_disjSum, mem_ball]; omega
    · rw [pack, ← h0, Fin.cons_self_tail]
  by_cases h1 : y 0 = 1
  · refine ⟨.inl (.inr (Fin.tail y)), ?_, ?_⟩
    · rw [inl_mem_disjSum, inr_mem_disjSum, mem_ball]; omega
    · rw [pack, ← h1, Fin.cons_self_tail]
  let z := if y 0 < 0 then y 0 + 1 else y 0 - 1
  refine ⟨.inl (.inl (Fin.cons z (Fin.tail y))), ?_, ?_⟩
  · rw [inl_mem_disjSum, inl_mem_disjSum, mem_ball, length_cons]
    unfold z
    split_ifs <;> omega
  · have hz : shift z = y 0 := by unfold shift z; split_ifs <;> omega
    rw [pack, Fin.cons_zero, Fin.tail_cons, hz, Fin.cons_self_tail]

/-- Exact lattice volume. -/
theorem card_ball (d r : ℕ) : (ball d r).card = Nat.delannoy d r := by
  induction d generalizing r with
  | zero =>
    rw [Nat.delannoy_zero_left, card_eq_one]
    refine ⟨0, ?_⟩
    ext x
    rw [Subsingleton.elim x 0]
    simp
  | succ d ih =>
    induction r with
    | zero =>
      rw [Nat.delannoy_zero_right, card_eq_one]
      refine ⟨0, ?_⟩
      ext x
      simp only [mem_ball, nonpos_iff_eq_zero, length, sum_eq_zero_iff, mem_univ,
        forall_const, Int.natAbs_eq_zero, mem_singleton]
      exact ⟨fun h ↦ funext h, fun h k ↦ congrFun h k⟩
    | succ r ihr => rw [card_succ_succ, ihr, ih, ih, Nat.delannoy_succ_succ]

/-- The exact count is bounded by the enclosing cube count. -/
theorem delannoy_le_pow (d r : ℕ) : Nat.delannoy d r ≤ (2 * r + 1) ^ d := by
  rw [← card_ball]
  refine (card_le_card (filter_subset _ _)).trans_eq ?_
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  congr 1
  omega

@[simp] theorem card_sphere_zero (d : ℕ) : (sphere d 0).card = 1 := by
  have h : sphere d 0 = ball d 0 := by ext; simp
  rw [h, card_ball, Nat.delannoy_zero_right]

/-- Exact positive-radius sphere count. One lower dimension suffices. -/
theorem card_sphere_succ (d r : ℕ) :
    (sphere (d + 1) (r + 1)).card = Nat.delannoy d r + Nat.delannoy d (r + 1) := by
  have he : ball (d + 1) (r + 1) = ball (d + 1) r ∪ sphere (d + 1) (r + 1) := by
    ext
    rw [mem_union, mem_ball, mem_ball, mem_sphere]
    omega
  have hd : Disjoint (ball (d + 1) r) (sphere (d + 1) (r + 1)) := by
    simp only [disjoint_left, mem_ball, mem_sphere]
    intros
    omega
  have hc := congrArg Finset.card he
  rw [card_union_of_disjoint hd, card_ball, card_ball, Nat.delannoy_succ_succ] at hc
  omega

/-- The first sphere consists of the signed unit vectors. -/
theorem card_sphere_one (d : ℕ) : (sphere d 1).card = 2 * d := by
  cases d with
  | zero =>
    have h : sphere 0 1 = ∅ := by ext; simp [length]
    simp [h]
  | succ d =>
    rw [card_sphere_succ, Nat.delannoy_zero_right, Nat.delannoy_comm, Nat.delannoy_one]
    omega

theorem card_sphere_recurrence (d r : ℕ) :
    (sphere (d + 2) (r + 1)).card = (sphere (d + 2) r).card +
      (sphere (d + 1) r).card + (sphere (d + 1) (r + 1)).card := by
  cases r with
  | zero => rw [card_sphere_one, card_sphere_zero, card_sphere_zero, card_sphere_one]; omega
  | succ r =>
    rw [card_sphere_succ, card_sphere_succ, card_sphere_succ, card_sphere_succ,
      Nat.delannoy_succ_succ d (r + 1), Nat.delannoy_succ_succ d r]
    omega

private theorem sphere_mono (d : ℕ) : Monotone fun r ↦ (sphere (d + 1) r).card := by
  apply monotone_nat_of_le_succ
  intro r
  cases r with
  | zero => rw [card_sphere_one, card_sphere_zero]; omega
  | succ r =>
    rw [card_sphere_succ, card_sphere_succ]
    exact Nat.add_le_add (Nat.delannoy_mono d (Nat.le_succ _))
      (Nat.delannoy_mono d (Nat.le_succ _))

private theorem sphere_convex (d : ℕ) ⦃a b : ℕ⦄ (hab : a ≤ b) :
    (sphere (d + 2) (a + 1)).card + (sphere (d + 2) b).card ≤
      (sphere (d + 2) a).card + (sphere (d + 2) (b + 1)).card := by
  rw [card_sphere_recurrence, card_sphere_recurrence d b]
  have h := sphere_mono d hab
  have h' := sphere_mono d (Nat.add_le_add_right hab 1)
  dsimp only at h h'
  omega

/-- **Sphere dilation.** Passing from balls to shells saves one
full power of radius, without losing the constant at any scale. -/
theorem card_sphere_mul_le (d : ℕ) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    (sphere (d + 1) (m * r)).card ≤ m ^ d * (sphere (d + 1) r).card := by
  induction d generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r =>
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hm r.succ_pos).ne'
      rw [hs, card_sphere_succ, card_sphere_succ]
      simp
  | succ d ih =>
    cases d with
    | zero =>
      have h (k : ℕ) : (sphere 2 (k + 1)).card = 4 * (k + 1) := by
        rw [card_sphere_succ, Nat.delannoy_one, Nat.delannoy_one]; ring
      cases r with
      | zero => simpa using (show 1 ≤ m by omega)
      | succ r =>
        obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hm r.succ_pos).ne'
        change m * (r + 1) = s + 1 at hs
        rw [hs, h, h, ← hs]
        exact le_of_eq (by ring)
    | succ d =>
      exact Nat.trapezoid_mul_le (f := fun r ↦ (sphere (d + 2) r).card)
        (g := fun r ↦ (sphere (d + 3) r).card)
        (sphere_convex d) (card_sphere_recurrence (d + 1)) hm ih r

/-- **Sharp uniform sphere bound.** The dimension factor is linear.
Equality at radius one shows that `2 d` cannot be decreased. -/
theorem card_sphere_le (d : ℕ) {r : ℕ} (hr : 0 < r) :
    (sphere d r).card ≤ 2 * d * r ^ (d - 1) := by
  cases d with
  | zero =>
    have h : sphere 0 r = ∅ := by ext; simp [length, hr.ne]
    simp [h]
  | succ d =>
    simpa only [mul_one, card_sphere_one, Nat.succ_sub_one, mul_comm (r ^ d)] using
      card_sphere_mul_le d hr 1

/-- A single estimate including the origin and dimension zero. -/
theorem card_sphere_le_add_one (d r : ℕ) :
    (sphere d r).card ≤ max 1 (2 * d) * (r + 1) ^ (d - 1) := by
  rcases Nat.eq_zero_or_pos r with h | h
  · simp [h]
  exact (card_sphere_le d h).trans
    (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_left (Nat.le_succ _) _))

end IntegerLattice
