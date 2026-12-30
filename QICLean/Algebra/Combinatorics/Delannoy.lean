/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Delannoy numbers and dilation of integer balls

The Delannoy number `D(d,r)` counts the integer points of the closed
ℓ¹ ball of radius `r` in dimension `d`. A discrete trapezoid estimate
gives `D(d,mr) ≤ m^d D(d,r)` for every positive integer `m`. The proof
keeps the exact volume at the base scale, including small radii.
-/

@[expose] public section

open Finset

namespace Nat

/-- Delannoy numbers count paths with east, north and northeast steps. -/
def delannoy : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | d + 1, r + 1 => delannoy (d + 1) r + delannoy d r + delannoy d (r + 1)
termination_by d r => d + r

@[simp] theorem delannoy_zero_left (r : ℕ) : delannoy 0 r = 1 := by rw [delannoy]

@[simp] theorem delannoy_zero_right (d : ℕ) : delannoy d 0 = 1 := by
  cases d <;> rw [delannoy]

theorem delannoy_succ_succ (d r : ℕ) :
    delannoy (d + 1) (r + 1) = delannoy (d + 1) r + delannoy d r + delannoy d (r + 1) := by
  rw [delannoy]

theorem delannoy_comm (d r : ℕ) : delannoy d r = delannoy r d := by
  induction d generalizing r with
  | zero => simp
  | succ d ih =>
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [delannoy_succ_succ, delannoy_succ_succ r, ihr, ih r, ih (r + 1)]
      omega

/-- Volume of an interval of radius `r`. -/
theorem delannoy_one (r : ℕ) : delannoy 1 r = 2 * r + 1 := by
  induction r with
  | zero => simp
  | succ r ih => rw [delannoy_succ_succ, delannoy_zero_left, delannoy_zero_left, ih]; ring

/-- Exact diamond count. -/
theorem delannoy_two (r : ℕ) : delannoy 2 r = 1 + 2 * r * (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih => rw [delannoy_succ_succ, delannoy_one, delannoy_one, ih]; ring

/-- Exact octahedron count, with leading coefficient `4/3`. -/
theorem three_mul_delannoy_three (r : ℕ) :
    3 * delannoy 3 r = 4 * r ^ 3 + 6 * r ^ 2 + 8 * r + 3 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [delannoy_succ_succ, delannoy_two, delannoy_two, mul_add, mul_add, ih]
    ring

private def volumeSum (d r : ℕ) : ℕ :=
  ∑ i ∈ range (d + 1), d.choose i * r.choose i * 2 ^ i

private theorem volumeSum_succ (d r : ℕ) :
    volumeSum (d + 1) r = volumeSum d r +
      ∑ i ∈ range (d + 1), d.choose i * r.choose (i + 1) * 2 ^ (i + 1) := by
  unfold volumeSum
  rw [sum_range_succ', sum_range_succ' (fun i ↦ d.choose i * r.choose i * 2 ^ i)]
  simp only [choose_succ_succ', add_mul, sum_add_distrib, choose_zero_right]
  rw [sum_range_succ (fun i ↦ d.choose (i + 1) * r.choose (i + 1) * 2 ^ (i + 1))]
  simp only [choose_eq_zero_of_lt d.lt_succ_self, zero_mul]
  ring

/-- Binomial formula. In particular `D(d,r)` is a degree-`d` polynomial
in the radius with leading coefficient `2^d / d!`. -/
theorem delannoy_eq_sum (d r : ℕ) :
    delannoy d r = ∑ i ∈ range (d + 1), d.choose i * r.choose i * 2 ^ i := by
  change _ = volumeSum d r
  induction d generalizing r with
  | zero => simp [volumeSum]
  | succ d ih =>
    induction r with
    | zero =>
      rw [delannoy_zero_right, volumeSum_succ, ← ih]
      simp
    | succ r ihr =>
      rw [delannoy_succ_succ, ihr, ih r, ih (r + 1), volumeSum_succ, volumeSum_succ]
      have hs : ∑ i ∈ range (d + 1), d.choose i * (r + 1).choose (i + 1) * 2 ^ (i + 1) =
          2 * volumeSum d r + ∑ i ∈ range (d + 1), d.choose i * r.choose (i + 1) * 2 ^ (i + 1) := by
        rw [volumeSum, Finset.mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [choose_succ_succ', pow_succ]
        ring
      rw [hs]
      ring

theorem delannoy_mono (d : ℕ) : Monotone (delannoy d) := by
  apply monotone_nat_of_le_succ
  intro r
  cases d with
  | zero => simp
  | succ d => rw [delannoy_succ_succ]; omega

/-- The increase upon adding one shell is nondecreasing. -/
theorem delannoy_convex (d : ℕ) ⦃a b : ℕ⦄ (hab : a ≤ b) :
    delannoy d (a + 1) + delannoy d b ≤ delannoy d a + delannoy d (b + 1) := by
  cases d with
  | zero => simp
  | succ d =>
    rw [delannoy_succ_succ d a, delannoy_succ_succ d b]
    have h := delannoy_mono d hab
    have h' := delannoy_mono d (Nat.add_le_add_right hab 1)
    omega

section Dilation

variable {f g : ℕ → ℕ}
  (hc : ∀ ⦃a b⦄, a ≤ b → f (a + 1) + f b ≤ f a + f (b + 1))
  (hs : ∀ a, g (a + 1) = g a + f a + f (a + 1))

include hc in
private theorem convex_shift {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    f (a + k) + f b ≤ f a + f (b + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hc (Nat.add_le_add_right hab k)
    rw [← Nat.add_assoc, ← Nat.add_assoc b]
    omega

include hc hs in
/-- The trapezoid rule overestimates a sum of a discretely convex
sequence. Here `g` records the cumulative sums of adjacent pairs. -/
theorem trapezoid_le_endpoints (a m : ℕ) :
    g (a + m) ≤ g a + m * (f a + f (a + m)) := by
  have he (k : ℕ) : g (a + k) = g a + ∑ i ∈ range k, (f (a + i) + f (a + i + 1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, hs, ih, sum_range_succ]
      omega
  rw [he, sum_add_distrib, ← sum_range_reflect (fun i ↦ f (a + i + 1)) m, ← sum_add_distrib]
  refine Nat.add_le_add_left (le_trans
    (sum_le_sum (g := fun _ ↦ f a + f (a + m)) ?_) (by simp)) _
  intro i hi
  have h := mem_range.mp hi
  have h' := convex_shift hc (Nat.le_add_right a (m - i)) i
  rw [show a + (m - i) + i = a + m by omega] at h'
  rwa [show a + (m - 1 - i) + 1 = a + (m - i) by omega]

include hc hs in
/-- Taking cumulative sums of adjacent pairs raises the dilation
exponent by one, with the same leading constant. -/
theorem trapezoid_mul_le {d m : ℕ} (hm : 0 < m)
    (hf : ∀ r, f (m * r) ≤ m ^ d * f r) (r : ℕ) :
    g (m * r) ≤ m ^ (d + 1) * g r := by
  induction r with
  | zero => rw [Nat.mul_zero]; exact Nat.le_mul_of_pos_left _ (pow_pos hm _)
  | succ r ihr =>
    rw [Nat.mul_succ, hs r]
    refine (trapezoid_le_endpoints hc hs _ _).trans ?_
    rw [← Nat.mul_succ]
    exact (Nat.add_le_add ihr (Nat.mul_le_mul_left m
      (Nat.add_le_add (hf r) (hf (r + 1))))).trans_eq (by ring)

end Dilation

/-- **Dilation with the sharp exponent and no prefactor loss.** -/
theorem delannoy_mul_le (d : ℕ) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    delannoy d (m * r) ≤ m ^ d * delannoy d r := by
  induction d generalizing r with
  | zero => simp
  | succ d ih => exact trapezoid_mul_le (delannoy_convex d) (delannoy_succ_succ d) hm ih r

end Nat
