/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Counting binary assignments in a replica contraction

One natural number stores the coefficients of a homogeneous binary equation, one bit per
variable. Eliminate a block of columns by splitting it in half, pivoting on the high half first.
The lower equations bypass those pivots. This lets the kernel check ranks of replica matrices
without reducing a quadratic number of individual entry tests.

`count_mul_pow_rank` proves soundness by counting assignments. At a pivot the involution
toggling the pivot bit pairs solutions and nonsolutions of the pivot equation.
-/

@[expose] public section

open Finset

namespace MultiEntropy.BinaryElimination

/-- Pair a binary row with an assignment. -/
def eval {N : ℕ} (a : ℕ) (x : Fin N → ZMod 2) : ZMod 2 :=
  ∑ i : Fin N, if a.testBit i then x i else 0

variable {N : ℕ}

@[simp] theorem eval_zero (x : Fin N → ZMod 2) : eval 0 x = 0 := by simp [eval]

@[simp] theorem eval_bit (i : Fin N) (x : Fin N → ZMod 2) : eval (2 ^ i.val) x = x i := by
  simp [eval, Nat.testBit_two_pow, Fin.val_inj]

theorem eval_xor (a b : ℕ) (x : Fin N → ZMod 2) :
    eval (a ^^^ b) x = eval a x + eval b x := by
  simp only [eval, Nat.testBit_xor, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  cases a.testBit i <;> cases b.testBit i <;> simp [CharTwo.add_self_eq_zero]

/-- The assignments satisfying every listed equation. -/
noncomputable def solutions (N : ℕ) (rows : List ℕ) : Finset (Fin N → ZMod 2) := by
  classical
  exact univ.filter fun x ↦ ∀ a ∈ rows, eval a x = 0

@[simp] theorem mem_solutions (x : Fin N → ZMod 2) (rows : List ℕ) :
    x ∈ solutions N rows ↔ ∀ a ∈ rows, eval a x = 0 := by simp [solutions]

private theorem eval_toggle (i : Fin N) (a : ℕ) (x : Fin N → ZMod 2) :
    eval a (x + Pi.single i 1) = eval a x + if a.testBit i then 1 else 0 := by
  have h : (∑ j : Fin N, if a.testBit j then (Pi.single i 1 : Fin N → ZMod 2) j else 0) =
      if a.testBit i then 1 else 0 := by
    rw [sum_eq_single i] <;> simp_all
  rw [← h, eval, eval, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by simp [ite_add_ite]

private theorem count_cons {i a : ℕ} (hi : i < N) (ha : a.testBit i = true)
    {rows : List ℕ} (h : ∀ b ∈ rows, b < 2 ^ i) :
    (solutions N (a :: rows)).card * 2 = (solutions N rows).card := by
  let t (x : Fin N → ZMod 2) := x + Pi.single (⟨i, hi⟩ : Fin N) 1
  have ht (x : Fin N → ZMod 2) : t (t x) = x := by
    funext j; simp [t, add_assoc, CharTwo.add_self_eq_zero]
  have hs (x : Fin N → ZMod 2) : t x ∈ solutions N rows ↔ x ∈ solutions N rows := by
    simp only [mem_solutions, t, eval_toggle]
    exact forall_congr' fun b ↦ forall_congr' fun hb ↦ by
      simp [Nat.testBit_lt_two_pow (h b hb)]
  have he (x : Fin N → ZMod 2) : eval a (t x) = 0 ↔ ¬eval a x = 0 := by
    unfold t; rw [eval_toggle]
    simp only [ha, ite_true]
    generalize eval a x = v
    revert v
    decide
  have hc : solutions N (a :: rows) = (solutions N rows).filter (fun x ↦ eval a x = 0) := by
    ext x; simp [and_comm]
  rw [hc, mul_two]
  conv_rhs => rw [← card_filter_add_card_filter_not (s := solutions N rows) (fun x ↦ eval a x = 0)]
  congr 1
  exact card_bij' (fun x _ ↦ t x) (fun x _ ↦ t x)
    (fun x hx ↦ by simpa [hs, he] using hx) (fun x hx ↦ by simpa [hs, he] using hx)
    (fun x _ ↦ ht x) (fun x _ ↦ ht x)

/-- Rows meeting the columns at or above bit `m`, and the remaining rows. -/
noncomputable def splitRows (m : ℕ) : List ℕ → List ℕ × List ℕ :=
  List.rec (motive := fun _ ↦ List ℕ × List ℕ) ([], [])
    fun x _ p ↦ bif Nat.beq (Nat.shiftRight x m) 0 then (p.1, x :: p.2) else (x :: p.1, p.2)

private theorem splitRows_spec (m : ℕ) (rows : List ℕ) (a : ℕ) :
    (a ∈ (splitRows m rows).1 ↔ a ∈ rows ∧ 2 ^ m ≤ a) ∧
    (a ∈ (splitRows m rows).2 ↔ a ∈ rows ∧ a < 2 ^ m) := by
  induction rows with
  | nil => simp [splitRows]
  | cons x xs ih =>
    have hs : splitRows m (x :: xs) =
        (bif Nat.beq (x >>> m) 0 then ((splitRows m xs).1, x :: (splitRows m xs).2)
        else (x :: (splitRows m xs).1, (splitRows m xs).2)) := rfl
    rw [hs]
    have hb : Nat.beq (x >>> m) 0 = true ↔ x < 2 ^ m := by
      simp [Nat.beq_eq, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
    simp only [Bool.cond_eq_ite, hb, List.mem_cons]
    split <;> simp only [List.mem_cons, ih.1, ih.2] <;> grind

/-- Remove the leading bit of the other rows in the pivot's block. -/
def cancel (a : ℕ) (xs : List ℕ) : List ℕ := (xs.map (· ^^^ a)).filter (· != 0)

/-- Eliminate `2^d` columns beginning at `l`. Return the pivot count and remaining equations. -/
noncomputable def eliminate (d : ℕ) : ℕ → List ℕ → ℕ × List ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → List ℕ → ℕ × List ℕ)
    (fun l rows ↦
      let p := splitRows l rows
      match p.1 with
      | [] => (0, p.2)
      | x :: xs => (1, cancel x xs ++ p.2))
    (fun k aux l rows ↦
      if rows.isEmpty then (0, []) else
      let m := l + 2 ^ k
      let p := splitRows m rows
      let top := aux m p.1
      let bot := aux l (top.2 ++ p.2)
      (top.1 + bot.1, bot.2)) d


private def Spec (N l : ℕ) (rows : List ℕ) (out : ℕ × List ℕ) : Prop :=
  (∀ a ∈ out.2, a < 2 ^ N ∧ a < 2 ^ l) ∧
  ∀ extra : List ℕ, (∀ a ∈ extra, a < 2 ^ l) →
    (solutions N (rows ++ extra)).card * 2 ^ out.1 =
      (solutions N (out.2 ++ extra)).card

private theorem split_solutions (l N : ℕ) (rows extra : List ℕ) :
    solutions N (rows ++ extra) =
      solutions N ((splitRows l rows).1 ++ ((splitRows l rows).2 ++ extra)) := by
  ext x
  simp only [mem_solutions, List.mem_append, (splitRows_spec l rows _).1,
    (splitRows_spec l rows _).2]
  grind

private theorem cancel_solutions (N a : ℕ) (xs ys : List ℕ) :
    solutions N (a :: (xs ++ ys)) = solutions N (a :: (cancel a xs ++ ys)) := by
  ext x
  simp only [mem_solutions, List.forall_mem_cons, List.forall_mem_append]
  by_cases ha : eval a x = 0
  · simp only [ha, true_and, cancel, List.mem_filter, List.mem_map, bne_iff_ne, ne_eq, and_imp,
      forall_exists_index, forall_apply_eq_imp_iff₂, and_congr_left_iff]
    intro _
    constructor
    · exact fun h b hb _ ↦ by rw [eval_xor, ha, h b hb, zero_add]
    · intro h b hb
      have hx : eval (b ^^^ a) x = 0 := by
        by_cases e : b ^^^ a = 0
        · rw [e, eval_zero]
        exact h b hb e
      simpa [eval_xor, ha] using hx
  · simp [ha]

private theorem xor_bound {l a b : ℕ} (ha : 2 ^ l ≤ a ∧ a < 2 ^ (l + 1))
    (hb : 2 ^ l ≤ b ∧ b < 2 ^ (l + 1)) : a ^^^ b < 2 ^ l := by
  have hd {x : ℕ} (hx : 2 ^ l ≤ x ∧ x < 2 ^ (l + 1)) : x / 2 ^ l = 1 :=
    Nat.div_eq_of_lt_le (by simpa using hx.1) (by rw [pow_succ'] at hx; exact hx.2)
  exact Nat.lt_of_div_eq_zero (Nat.two_pow_pos _)
    (by rw [Nat.xor_div_two_pow, hd ha, hd hb, Nat.xor_self])

private theorem spec_zero {l : ℕ} {rows : List ℕ}
    (h : ∀ a ∈ rows, a < 2 ^ N ∧ a < 2 ^ (l + 1)) : Spec N l rows (eliminate 0 l rows) := by
  have low (a : ℕ) (ha : a ∈ (splitRows l rows).2) : a < 2 ^ N ∧ a < 2 ^ l := by
    obtain ⟨ha, hl⟩ := (splitRows_spec l rows a).2.mp ha
    exact ⟨(h a ha).1, hl⟩
  have high (a : ℕ) (ha : a ∈ (splitRows l rows).1) :
      a < 2 ^ N ∧ 2 ^ l ≤ a ∧ a < 2 ^ (l + 1) := by
    obtain ⟨ha, hl⟩ := (splitRows_spec l rows a).1.mp ha
    exact ⟨(h a ha).1, hl, (h a ha).2⟩
  change Spec N l rows (match (splitRows l rows).1 with
    | [] => (0, (splitRows l rows).2)
    | x :: xs => (1, cancel x xs ++ (splitRows l rows).2))
  cases e : (splitRows l rows).1 with
  | nil =>
    refine ⟨low, fun extra _ ↦ ?_⟩
    rw [split_solutions l]
    simp [e]
  | cons a xs =>
    rw [e] at high
    obtain ⟨ha, ha'⟩ := high a (by simp)
    have hlt : l < N := by
      by_contra! hle
      exact ha.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) hle).trans ha'.1)
    have hc (b : ℕ) (hb : b ∈ cancel a xs ++ (splitRows l rows).2) :
        b < 2 ^ N ∧ b < 2 ^ l := by
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hb).1
        obtain ⟨hc₁, hc₂⟩ := high c (List.mem_cons_of_mem _ hc)
        exact ⟨Nat.xor_lt_two_pow hc₁ ha, xor_bound hc₂ ha'⟩
      exact low b hb
    refine ⟨hc, fun extra he ↦ ?_⟩
    have ht : a.testBit l = true := by
      have hne : a ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos _) ha'.1).ne'
      simpa [(Nat.log2_eq_iff hne).mpr ha'] using Nat.testBit_log2 hne
    rw [split_solutions l, e, List.cons_append, cancel_solutions, ← List.append_assoc]
    simp only [pow_one]
    exact count_cons hlt ht fun b hb ↦ (List.mem_append.mp hb).elim (fun h ↦ (hc b h).2) (he b)

private theorem spec_eliminate (d l : ℕ) (rows : List ℕ)
    (h : ∀ a ∈ rows, a < 2 ^ N ∧ a < 2 ^ (l + 2 ^ d)) :
    Spec N l rows (eliminate d l rows) := by
  induction d generalizing l rows with
  | zero => exact spec_zero h
  | succ k ih =>
    let m := l + 2 ^ k
    let p := splitRows m rows
    let top := eliminate k m p.1
    let bot := eliminate k l (top.2 ++ p.2)
    have ht : Spec N m p.1 top := by
      refine ih m p.1 fun a ha ↦ ?_
      simpa [m, pow_succ, mul_two, add_assoc] using h a ((splitRows_spec m rows a).1.mp ha).1
    have hl (a : ℕ) (ha : a ∈ p.2) : a < 2 ^ N ∧ a < 2 ^ m := by
      obtain ⟨ha, hm⟩ := (splitRows_spec m rows a).2.mp ha
      exact ⟨(h a ha).1, hm⟩
    have hb : Spec N l (top.2 ++ p.2) bot :=
      ih l _ fun a ha ↦ (List.mem_append.mp ha).elim (ht.1 a) (hl a)
    change Spec N l rows (if rows.isEmpty then (0, []) else (top.1 + bot.1, bot.2))
    split
    · simp_all [Spec]
    refine ⟨hb.1, fun extra he ↦ ?_⟩
    have he' (a : ℕ) (ha : a ∈ p.2 ++ extra) : a < 2 ^ m := by
      rcases List.mem_append.mp ha with ha | ha
      · exact (hl a ha).2
      exact (he a ha).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    rw [split_solutions m]
    change (solutions N (p.1 ++ (p.2 ++ extra))).card * 2 ^ (top.1 + bot.1) = _
    rw [pow_add, ← mul_assoc, ht.2 _ he', ← List.append_assoc, hb.2 extra he]

/-- Binary rank evaluated by kernel reduction. Round the column count up to a power of two. -/
noncomputable def rank (N : ℕ) (rows : List ℕ) : ℕ := (eliminate (N.log2 + 1) 0 rows).1

/-- Each pivot removes one binary degree of freedom. -/
theorem count_mul_pow_rank (rows : List ℕ)
    (h : ∀ a ∈ rows, a < 2 ^ N) :
    (solutions N rows).card * 2 ^ rank N rows = 2 ^ N := by
  let d := N.log2 + 1
  have hd : N ≤ 2 ^ d := Nat.lt_log2_self.le
  have hs := spec_eliminate (N := N) d 0 rows fun a ha ↦
    ⟨h a ha, (h a ha).trans_le (Nat.pow_le_pow_right (by decide) (by simpa using hd))⟩
  have hz : solutions N (eliminate d 0 rows).2 = univ := by
    ext x
    simp only [mem_solutions, mem_univ, iff_true]
    intro a ha
    have := (hs.1 a ha).2
    rw [show a = 0 by simpa using this, eval_zero]
  simpa [rank, hz, Fintype.card_fun, ZMod.card] using hs.2 [] (by simp)

end MultiEntropy.BinaryElimination
