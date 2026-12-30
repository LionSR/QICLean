/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Detecting cycles from a low-degree polynomial action

These criteria use the size of the root set and the degree of
a polynomial that vanishes on the moved points. They avoid the
factorization of the original polynomial into irreducibles.
-/

@[expose] public section

open Equiv

namespace Polynomial.RootAction

variable {ι k : Type*} [Field k] {r : ι → k} {π : Perm ι} {p : ℕ}

/-- Iterating a permutation representing Frobenius raises roots to the
corresponding prime power. -/
theorem perm_pow_apply (h : ∀ i, r (π i) = r i ^ p) (n : ℕ) (i : ι) :
    r ((π ^ n) i) = r i ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, h, ih, ← pow_mul, pow_succ]

/-- The Frobenius permutation is nontrivial whenever there are
more distinct roots than elements of the prime field. -/
theorem perm_ne_one [Fintype ι] (hr : Function.Injective r) (hp : 1 < p)
    (hc : p < Fintype.card ι)
    (h : ∀ i, r (π i) = r i ^ p) : π ≠ 1 := by
  rintro rfl
  apply X_pow_sub_X_ne_zero (R := k) hp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hr
  · intro i
    rw [eval_sub, eval_pow, eval_X, ← h, Perm.one_apply, sub_self]
  · rwa [natDegree_X_pow_sub_X hp]

/-- A return of large prime period forces one cycle of the indicated length. -/
theorem isCycle_of_return [Fintype ι] [DecidableEq ι] (hr : Function.Injective r) (hp : 1 < p)
    (hc : p < Fintype.card ι) (h : ∀ i, r (π i) = r i ^ p)
    {q : ℕ} (hq : q.Prime) (hm : Fintype.card ι < 2 * q)
    (hret : ∀ i, r i ^ (p ^ q) = r i) :
    π.IsCycle ∧ π.supportFinset.card = q := by
  have he : π ^ q = 1 := Perm.ext fun i =>
    hr ((perm_pow_apply h q i).trans (hret i))
  have ho : orderOf π = q :=
    (hq.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one he)).resolve_left
      (by simpa using perm_ne_one hr hp hc h)
  have hcy := Perm.isCycle_of_prime_order' (ho.symm ▸ hq : Nat.Prime (orderOf π))
    (by rwa [ho])
  exact ⟨hcy, hcy.orderOf.symm.trans ho⟩

/-- If a nonzero polynomial detects the motion on a set larger than
its degree, the permutation cannot be trivial. -/
theorem ne_one_of_displacement [Fintype ι] (hr : Function.Injective r)
    (f : k[X]) (hf : f ≠ 0)
    (hd : f.natDegree < Fintype.card ι) (he : ∀ i, f.eval (r i) = r (π i) - r i) :
    π ≠ 1 := by
  rintro rfl
  exact hf (eq_zero_of_natDegree_lt_card_of_eval_eq_zero f hr (fun i => by simp [he]) hd)

/-- If the displacement is supported on the roots of a quadratic and
the permutation is nontrivial, it is a transposition. -/
theorem isSwap_of_quadratic [Finite ι] [DecidableEq ι] (hr : Function.Injective r)
    (hn : π ≠ 1)
    (q : k[X]) (hq : q ≠ 0) (hd : q.natDegree ≤ 2)
    (he : ∀ i, q.eval (r i) * (r (π i) - r i) = 0) : π.IsSwap := by
  classical
  let := Fintype.ofFinite ι
  apply Perm.card_supportFinset_eq_two.mp
  refine le_antisymm ?_ (Perm.two_le_card_supportFinset_of_ne_one hn)
  by_contra! hc
  apply hq
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero q
    (hr.comp (Subtype.val_injective (p := fun i => i ∈ π.supportFinset)))
  · intro i
    exact (mul_eq_zero.mp (he i.val)).resolve_right
      (sub_ne_zero.mpr (hr.ne (Perm.mem_supportFinset_iff.mp i.property)))
  · rw [Fintype.card_coe]
    exact hd.trans_lt hc

/-- Without a root in the prime field, Frobenius has no fixed point. -/
theorem fixedPointFree_of_no_prime_root [Fact p.Prime] [CharP k p] (f : (ZMod p)[X])
    (h₀ : ∀ x, f.eval x ≠ 0) (h : ∀ i, r (π i) = r i ^ p)
    (he : ∀ i, (f.map (ZMod.castHom dvd_rfl k)).eval (r i) = 0) :
    ∀ i, π i ≠ i := by
  intro i hi
  have hb := (Subfield.mem_bot_iff_pow_eq_self k p).mpr
    (show r i ^ p = r i by rw [← h, hi])
  rw [← ZMod.fieldRange_castHom_eq_bot p] at hb
  obtain ⟨x, hx⟩ := hb
  apply h₀ x
  apply (ZMod.castHom dvd_rfl k).injective
  rw [← eval_map_apply, hx, he, map_zero]

end Polynomial.RootAction
