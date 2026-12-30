/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.RectangularTorus
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Distance enumerators on finite tori

The enumerator of a cycle has a two-step recurrence, including
lengths one and two. Factorization gives the anisotropic enumerator
on a rectangular torus in all dimensions and over any commutative
semiring.
-/

@[expose] public section

open Finset

namespace ManyBody

variable {R : Type*} [CommSemiring R] {d : ℕ}

/-- Distance polynomial of a cycle of length `n`, zero for length zero. -/
def cycleSum (n : ℕ) (q : R) : R := ∑ i ∈ range n, q ^ min i (n - i)

@[simp] theorem cycleSum_zero (q : R) : cycleSum 0 q = 0 := by simp [cycleSum]

@[simp] theorem cycleSum_one (q : R) : cycleSum 1 q = 1 := by simp [cycleSum]

theorem cycleSum_add_two (n : ℕ) (q : R) :
    cycleSum (n + 2) q = (1 + q) + q * cycleSum n q := by
  rw [cycleSum, sum_range_succ, sum_range_succ', cycleSum, mul_sum]
  have h (i : ℕ) (hi : i ∈ range n) :
      q ^ min (i + 1) (n + 2 - (i + 1)) = q * q ^ min i (n - i) := by
    rw [mem_range] at hi
    rw [show min (i + 1) (n + 2 - (i + 1)) = min i (n - i) + 1 by omega, pow_succ']
  rw [sum_congr rfl h, show min (n + 1) (n + 2 - (n + 1)) = 1 by omega]
  simp only [zero_min, pow_zero, pow_one]
  ac_rfl

/-- On an even cycle the antipode is counted just once. -/
theorem cycleSum_even (k : ℕ) (q : R) :
    cycleSum (2 * k) q = (1 + q) * ∑ i ∈ range k, q ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, cycleSum_add_two, ih, sum_range_succ', pow_zero,
      show (∑ i ∈ range k, q ^ (i + 1)) = q * ∑ i ∈ range k, q ^ i by
        simp only [pow_succ', mul_sum]]
    ring

theorem cycleSum_odd (k : ℕ) (q : R) :
    cycleSum (2 * k + 1) q = (1 + q) * ∑ i ∈ range k, q ^ i + q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, cycleSum_add_two, ih,
      sum_range_succ', pow_zero, show (∑ i ∈ range k, q ^ (i + 1)) =
        q * ∑ i ∈ range k, q ^ i by simp only [pow_succ', mul_sum], pow_succ]
    ring

theorem cycleSum_zmod {n : ℕ} [NeZero n] (x : ZMod n) (q : R) :
    ∑ y : ZMod n, q ^ (y - x).valMinAbs.natAbs = cycleSum n q := by
  refine (Equiv.sum_comp (Equiv.subRight x) (fun z ↦ q ^ z.valMinAbs.natAbs)).trans ?_
  rw [cycleSum, ← Fin.sum_univ_eq_sum_range]
  let e : ZMod n ≃ Fin n := ⟨fun i ↦ ⟨i.val, i.val_lt⟩, fun j ↦ j.val,
    ZMod.natCast_zmod_val, fun j ↦ Fin.ext (ZMod.val_natCast_of_lt j.isLt)⟩
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  rw [ZMod.valMinAbs_natAbs_eq_min]
  rfl

namespace rectangularTorusGraph

variable {L : Fin d → ℕ} [∀ i, NeZero (L i)]

/-- Exact spatial mass, with a different geometric rate on every axis. -/
theorem sum_prod_eq (x : ∀ i, ZMod (L i)) (q : Fin d → R) :
    (∑ y : ∀ i, ZMod (L i), ∏ i, (q i) ^ (y i - x i).valMinAbs.natAbs) =
      ∏ i, cycleSum (L i) (q i) := by
  rw [← Fintype.prod_sum (fun i (y : ZMod (L i)) ↦ (q i) ^ (y - x i).valMinAbs.natAbs)]
  exact prod_congr rfl fun i _ ↦ cycleSum_zmod (x i) (q i)

theorem sum_pow_edist (x : ∀ i, ZMod (L i)) (q : R) :
    (∑ y, q ^ ((rectangularTorusGraph L).edist x y).toNat) = ∏ i, cycleSum (L i) q := by
  rw [← sum_prod_eq x (fun _ ↦ q)]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [edist, ENat.toNat_natCast, prod_pow_eq_pow_sum]

end rectangularTorusGraph

end ManyBody
