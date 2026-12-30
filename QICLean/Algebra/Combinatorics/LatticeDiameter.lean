/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.IntegerLattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-!
# Size of a lattice set of bounded diameter

Two complementary bounds for a finite set of ℓ¹-diameter at most `r`
in dimension `d`. Remove the first point of each coordinate fibre to
obtain Pascal's recurrence and `choose (d+r) d`. For fixed range and
large dimension, project onto the coordinate box spanned by a diametral
pair. The residual displacement has length at most `⌊r/2⌋`. This gives
growth of the optimal polynomial degree `⌊r/2⌋` in the dimension.
-/

@[expose] public section

open Finset

namespace IntegerLattice

variable {d r : ℕ}

theorem length_sub_comm (x y : Fin d → ℤ) : length (x - y) = length (y - x) := by
  simp only [length, Pi.sub_apply]
  exact sum_congr rfl fun _ _ ↦ by omega

@[simp] theorem length_sub_eq_zero {x y : Fin d → ℤ} : length (x - y) = 0 ↔ x = y := by
  simp only [length, Pi.sub_apply, sum_eq_zero_iff, mem_univ, forall_const,
    Int.natAbs_eq_zero, sub_eq_zero]
  exact ⟨funext, fun h i ↦ congrFun h i⟩

private theorem split_length (x y : Fin (d + 1) → ℤ) :
    length (x - y) = (x 0 - y 0).natAbs + length (Fin.tail x - Fin.tail y) := by
  rw [length, Fin.sum_univ_succ]
  rfl

private def first (Z : Finset (Fin (d + 1) → ℤ)) (x : Fin (d + 1) → ℤ) : Prop :=
  ∀ y ∈ Z, Fin.tail y = Fin.tail x → x 0 ≤ y 0

private theorem dist_le_of_not_first (Z : Finset (Fin (d + 1) → ℤ))
    (h : ∀ x ∈ Z, ∀ y ∈ Z, length (x - y) ≤ r + 1)
    {x y : Fin (d + 1) → ℤ} (hx : x ∈ Z) (hy : y ∈ Z)
    (hx' : ¬first Z x) (hy' : ¬first Z y) : length (x - y) ≤ r := by
  wlog hle : x 0 ≤ y 0 generalizing x y
  · rw [length_sub_comm]
    exact this hy hx hy' hx' (le_of_not_ge hle)
  unfold first at hx'
  push Not at hx'
  obtain ⟨z, hz, he, hlt⟩ := hx'
  have hd := h z hz y hy
  rw [split_length, he] at hd
  rw [split_length]
  omega

/-- **Pascal bound for diameter.** Along each coordinate fibre
the bottom point projects injectively to one less dimension. After
removing these points the diameter decreases by at least one. -/
theorem card_le_choose_of_diam (Z : Finset (Fin d → ℤ))
    (h : ∀ x ∈ Z, ∀ y ∈ Z, length (x - y) ≤ r) :
    Z.card ≤ (d + r).choose d := by
  classical
  induction d generalizing r with
  | zero =>
    rw [Nat.choose_zero_right]
    exact card_le_one.mpr fun _ _ _ _ ↦ Subsingleton.elim _ _
  | succ d ih =>
    induction r generalizing Z with
    | zero =>
      simp only [Nat.add_zero, Nat.choose_self]
      exact card_le_one.mpr fun x hx y hy ↦
        length_sub_eq_zero.mp (Nat.eq_zero_of_le_zero (h x hx y hy))
    | succ r ihr =>
      have hi : Set.InjOn Fin.tail (↑(Z.filter (first Z)) : Set (Fin (d + 1) → ℤ)) := by
        intro x hx y hy he
        obtain ⟨hx, hx'⟩ := mem_filter.mp hx
        obtain ⟨hy, hy'⟩ := mem_filter.mp hy
        have h0 := le_antisymm (hx' y hy he.symm) (hy' x hx he)
        rw [← Fin.cons_self_tail x, h0, he, Fin.cons_self_tail]
      rw [show d + 1 + (r + 1) = d + (r + 1) + 1 by omega, Nat.choose_succ_succ',
        ← card_filter_add_card_filter_not (s := Z) (first Z)]
      refine Nat.add_le_add ?_ ?_
      · rw [← card_image_of_injOn hi]
        refine ih _ ?_
        intro x hx y hy
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
        have hd := h _ (mem_filter.mp hu).1 _ (mem_filter.mp hv).1
        rw [split_length] at hd
        exact le_trans (Nat.le_add_left _ _) hd
      rw [show d + (r + 1) = d + 1 + r by omega]
      refine ihr _ fun x hx y hy ↦ ?_
      obtain ⟨hx, hx'⟩ := mem_filter.mp hx
      obtain ⟨hy, hy'⟩ := mem_filter.mp hy
      exact dist_le_of_not_first Z h hx hy hx' hy'

private def clip (p q x : Fin d → ℤ) (i : Fin d) :=
  min (max (p i) (q i)) (max (min (p i) (q i)) (x i))

private def segmentBox (p q : Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Icc (min (p i) (q i)) (max (p i) (q i))

private theorem clip_mem (p q x : Fin d → ℤ) : clip p q x ∈ segmentBox p q := by
  refine Fintype.mem_piFinset.mpr fun i ↦ mem_Icc.mpr ?_
  unfold clip
  omega

private theorem card_segmentBox_le (p q : Fin d → ℤ) :
    (segmentBox p q).card ≤ 2 ^ length (p - q) := by
  rw [segmentBox, Fintype.card_piFinset, length, ← prod_pow_eq_pow_sum]
  refine prod_le_prod fun i _ ↦ ?_
  rw [Int.card_Icc, Pi.sub_apply]
  have := Nat.lt_two_pow_self (n := (p i - q i).natAbs)
  omega

private theorem clip_distance (p q x : Fin d → ℤ) :
    2 * length (x - clip p q x) + length (p - q) = length (p - x) + length (x - q) := by
  simp only [length, Pi.sub_apply, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold clip
  omega

/-- **Half-diameter bound.** The dependence on dimension at fixed
range is polynomial of degree `⌊r/2⌋`. A ball of radius `⌊r/2⌋` itself
has diameter at most `r`, so the degree cannot be reduced. -/
theorem card_le_half_ball_of_diam (Z : Finset (Fin d → ℤ))
    (h : ∀ x ∈ Z, ∀ y ∈ Z, length (x - y) ≤ r) :
    Z.card ≤ 2 ^ r * Nat.delannoy d (r / 2) := by
  rcases Z.eq_empty_or_nonempty with rfl | hn
  · simp
  obtain ⟨⟨p, q⟩, hpq, hmax⟩ := (Z ×ˢ Z).exists_max_image
    (fun t ↦ length (t.1 - t.2)) (hn.product hn)
  obtain ⟨hp, hq⟩ := mem_product.mp hpq
  have hpq := h p hp q hq
  have hres (x : Fin d → ℤ) (hx : x ∈ Z) : length (x - clip p q x) ≤ r / 2 := by
    have h₁ : length (p - x) ≤ length (p - q) :=
      hmax (p, x) (mem_product.mpr ⟨hp, hx⟩)
    have h₂ : length (x - q) ≤ length (p - q) :=
      hmax (x, q) (mem_product.mpr ⟨hx, hq⟩)
    have := clip_distance p q x
    omega
  refine le_trans (b := (segmentBox p q ×ˢ ball d (r / 2)).card) ?_ ?_
  · refine card_le_card_of_injOn (fun x ↦ (clip p q x, x - clip p q x))
      (fun x hx ↦ mem_product.mpr ⟨clip_mem p q x, mem_ball.mpr (hres x hx)⟩) ?_
    intro x _ y _ he
    have hs := congrArg (fun z : (Fin d → ℤ) × (Fin d → ℤ) ↦ z.2 + z.1) he
    simpa using hs
  rw [card_product, card_ball]
  exact Nat.mul_le_mul_right _ ((card_segmentBox_le p q).trans
    (Nat.pow_le_pow_right (by decide) hpq))

/-- A uniform diameter bound for sparse and dense dimensions. -/
def diameterBound (d r : ℕ) : ℕ :=
  min ((d + r).choose d) (2 ^ r * Nat.delannoy d (r / 2))

theorem card_le_diameterBound (Z : Finset (Fin d → ℤ))
    (h : ∀ x ∈ Z, ∀ y ∈ Z, length (x - y) ≤ r) : Z.card ≤ diameterBound d r :=
  le_min (card_le_choose_of_diam Z h) (card_le_half_ball_of_diam Z h)

theorem half_ball_le_diameterBound (d r : ℕ) : Nat.delannoy d (r / 2) ≤ diameterBound d r := by
  rw [← card_ball]
  refine card_le_diameterBound _ fun x hx y hy ↦ ?_
  have hn : length (-y) = length y := by simp [length]
  rw [sub_eq_add_neg]
  refine (length_add_le x (-y)).trans ?_
  rw [hn]
  rw [mem_ball] at hx hy
  omega


theorem one_le_diameterBound (d r : ℕ) : 1 ≤ diameterBound d r :=
  le_trans (by rw [Nat.delannoy_zero_right])
    ((Nat.delannoy_mono d (Nat.zero_le _)).trans (half_ball_le_diameterBound d r))

@[simp] theorem diameterBound_zero (d : ℕ) : diameterBound d 0 = 1 := by
  simp [diameterBound]

@[simp] theorem diameterBound_one (d : ℕ) : diameterBound (d + 1) 1 = 2 := by
  rw [diameterBound, Nat.choose_succ_self_right]
  simp

@[simp] theorem diameterBound_one_dim (r : ℕ) : diameterBound 1 r = r + 1 := by
  rw [diameterBound, Nat.choose_one_right, add_comm 1, min_eq_left]
  have h := Nat.delannoy_mono 1 (Nat.zero_le (r / 2))
  rw [Nat.delannoy_zero_right] at h
  exact (Nat.lt_two_pow_self (n := r)).trans_le (Nat.le_mul_of_pos_right _ h)

private theorem choose_bounds (d r : ℕ) :
    d * r + 1 ≤ (d + r).choose d ∧ (d + r).choose d ≤ Nat.delannoy d r := by
  induction d generalizing r with
  | zero => simp
  | succ d ih =>
    induction r with
    | zero => simp
    | succ r ihr =>
      have ⟨h₁, h₂⟩ := ih (r + 1)
      rw [show d + 1 + (r + 1) = d + (r + 1) + 1 by omega, Nat.choose_succ_succ',
        Nat.delannoy_succ_succ]
      rw [show d + 1 + r = d + (r + 1) by omega] at ihr
      rw [Nat.succ_mul] at ihr ⊢
      omega

theorem diameterBound_le_delannoy (d r : ℕ) : diameterBound d r ≤ Nat.delannoy d r :=
  (min_le_left _ _).trans (choose_bounds d r).2

theorem mul_add_one_le_diameterBound (d : ℕ) (hr : 2 ≤ r) :
    d * r + 1 ≤ diameterBound d r := by
  refine le_min (choose_bounds d r).1 ?_
  have hd := Nat.delannoy_mono d (show 1 ≤ r / 2 by omega)
  rw [Nat.delannoy_comm d 1, Nat.delannoy_one] at hd
  have he : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
  refine le_trans ?_ (Nat.mul_le_mul he hd)
  rw [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm r 2, Nat.mul_assoc 2,
    Nat.mul_comm r d, Nat.mul_one, Nat.one_mul]
  omega

/-- An explicit polynomial bound in the ambient dimension for every fixed range. -/
theorem diameterBound_le_pow_half (hd : 0 < d) (r : ℕ) :
    diameterBound d r ≤ 2 ^ r * (d ^ (r / 2) * (2 * (r / 2) + 1)) := by
  refine (min_le_right _ _).trans (Nat.mul_le_mul_left _ ?_)
  have h := Nat.delannoy_mul_le (r / 2) hd 1
  rw [Nat.mul_one, Nat.delannoy_comm (r / 2) d, Nat.delannoy_comm _ 1, Nat.delannoy_one] at h
  exact h


end IntegerLattice
