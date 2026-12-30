/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Range

/-!
# A closed exchange circuit with an open restriction

Two interleaved paths take neighbouring sites to the outer end of
a strip. Three swaps through an exterior site exchange the far ends.
Reverse the paths and correct by a near-end swap. Deleting exactly
the two exterior couplings leaves just the correction.
-/

@[expose] public section

open Equiv

namespace ManyBody.Wire

/-- The two paths, the two exterior couplings and one correcting edge. -/
abbrev Edge (n : ℕ) := Fin (2 * n + 3)

variable {n : ℕ}

/-- First endpoint, measured along the wire. -/
def src (e : Edge n) := if e.val < 2 * n + 2 then e.val else 0

/-- Second endpoint. The two bridges have the same exterior endpoint. -/
def dst (e : Edge n) :=
  if e.val < 2 * n then e.val + 2 else if e.val < 2 * n + 2 then 2 * n + 2 else 1

/-- The edges remaining in the restricted circuit. -/
def kept (e : Edge n) : Prop := e.val < 2 * n ∨ e.val = 2 * n + 2

instance (e : Edge n) : Decidable (kept e) := inferInstanceAs (Decidable (_ ∨ _))

/-- Lift a finite list of natural-number addresses into the edge alphabet. -/
def edge (n i : ℕ) : Edge n := ⟨i % (2 * n + 3), Nat.mod_lt _ (by omega)⟩

/-- A closed word. The path operations are undone in reverse order. -/
def word (n : ℕ) : List (Edge n) :=
  let l := List.range (2 * n)
  (l ++ [2 * n, 2 * n + 1, 2 * n] ++ l.reverse ++ [2 * n + 2]).map (edge n)

theorem length_word (n : ℕ) : (word n).length = 4 * n + 4 := by
  simp [word]
  omega

variable {V : Type*} [DecidableEq V] {p : ℕ → V}

/-- The exchange specified by an edge at a given embedding of the wire. -/
def gate (p : ℕ → V) (e : Edge n) : Perm V := swap (p (src e)) (p (dst e))

private theorem conj_swap {x y : V} (f : Perm V) :
    f * swap x y * f⁻¹ = swap (f x) (f y) := by
  rw [mul_swap_eq_swap_mul, mul_inv_cancel_right]

private theorem walk {f : ℕ → Perm V} (k : ℕ) (hk : k ≤ n)
    (hp : ∀ i j, i < j → j ≤ 2 * n + 2 → p i ≠ p j)
    (hf : ∀ i < 2 * n, f i = swap (p i) (p (i + 2))) :
    let l := List.range (2 * k)
    let F := (l.map f).prod
    (l.reverse.map f).prod = F⁻¹ ∧ F (p (2 * k)) = p 0 ∧ F (p (2 * k + 1)) = p 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hinv, h₀, h₁⟩ := ih (by omega)
    have hA : p (2 * k + 2) ≠ p (2 * k + 1) := (hp _ _ (by omega) (by omega)).symm
    have hB : p (2 * k + 2) ≠ p (2 * k + 1 + 2) := hp _ _ (by omega) (by omega)
    have hC : p (2 * k + 1) ≠ p (2 * k) := (hp _ _ (by omega) (by omega)).symm
    have hD : p (2 * k + 1) ≠ p (2 * k + 2) := hA.symm
    simp only [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.range_succ,
      List.reverse_append, List.reverse_singleton, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, hinv,
      hf _ (show 2 * k < 2 * n by omega), hf _ (show 2 * k + 1 < 2 * n by omega),
      swap_inv, Perm.mul_apply]
    exact ⟨trivial, by rw [swap_apply_of_ne_of_ne hA hB, swap_apply_right, h₀],
      by rw [swap_apply_right, swap_apply_of_ne_of_ne hC hD, h₁]⟩

private theorem prod_word (p : ℕ → V)
    (hp : ∀ i j, i < j → j ≤ 2 * n + 2 → p i ≠ p j)
    (f : Edge n → Perm V)
    (hf : ∀ e, kept e → f e = gate p e) :
    let F := ((List.range (2 * n)).map (f ∘ edge n)).prod
    let u := f (edge n (2 * n))
    let v := f (edge n (2 * n + 1))
    ((word n).map f).prod = F * (u * v * u) * F⁻¹ * swap (p 0) (p 1) ∧
      F (p (2 * n)) = p 0 ∧ F (p (2 * n + 1)) = p 1 := by
  have hf' (i) (hi : i < 2 * n) : (f ∘ edge n) i = swap (p i) (p (i + 2)) := by
    have h : (edge n i).val = i := Nat.mod_eq_of_lt (by omega)
    rw [Function.comp_apply, hf _ (Or.inl (by rwa [h]))]
    simp [gate, src, dst, h, hi, show i < 2 * n + 2 by omega]
  have he : f (edge n (2 * n + 2)) = swap (p 0) (p 1) := by
    have h : (edge n (2 * n + 2)).val = 2 * n + 2 := Nat.mod_eq_of_lt (by omega)
    rw [hf _ (Or.inr h)]
    simp [gate, src, dst, h, show ¬ 2 * n + 2 < 2 * n by omega]
  obtain ⟨hinv, h₀, h₁⟩ := walk n le_rfl hp hf'
  refine ⟨?_, h₀, h₁⟩
  simp only [word, List.map_map, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, he, hinv, mul_assoc]

/-- All edges present give the identity, including the correcting swap. -/
theorem prod_gate (p : ℕ → V)
    (hp : ∀ i j, i < j → j ≤ 2 * n + 2 → p i ≠ p j) :
    ((word n).map (gate p)).prod = 1 := by
  obtain ⟨h, h₀, h₁⟩ := prod_word p hp (gate p) (fun _ _ ↦ rfl)
  have hA : gate p (edge n (2 * n)) = swap (p (2 * n + 2)) (p (2 * n)) := by
    rw [swap_comm]
    simp [gate, edge, src, dst, Nat.mod_eq_of_lt (show 2 * n < 2 * n + 3 by omega)]
  have hB : gate p (edge n (2 * n + 1)) = swap (p (2 * n + 1)) (p (2 * n + 2)) := by
    simp [gate, edge, src, dst, Nat.mod_eq_of_lt (show 2 * n + 1 < 2 * n + 3 by omega),
      show ¬ 2 * n + 1 < 2 * n by omega]
  rw [h, hA, hB, swap_mul_swap_mul_swap (hp _ _ (by omega) (by omega))
    (hp _ _ (by omega) (by omega)).symm, conj_swap, h₀, h₁, swap_mul_self]

/-- Deleting the exterior couplings exposes a swap at the near end. -/
theorem prod_kept (p : ℕ → V)
    (hp : ∀ i j, i < j → j ≤ 2 * n + 2 → p i ≠ p j) :
    ((word n).map fun e ↦ if kept e then gate p e else 1).prod = swap (p 0) (p 1) := by
  obtain ⟨h, -, -⟩ := prod_word p hp (fun e ↦ if kept e then gate p e else 1)
    (fun e he ↦ ite_eq_left he)
  have hA : ¬ kept (edge n (2 * n)) := by
    simp [kept, edge, Nat.mod_eq_of_lt (show 2 * n < 2 * n + 3 by omega)]
  have hB : ¬ kept (edge n (2 * n + 1)) := by
    simp [kept, edge, Nat.mod_eq_of_lt (show 2 * n + 1 < 2 * n + 3 by omega)]
  rw [h]
  simp only [ite_eq_right hA, ite_eq_right hB, mul_one, mul_inv_cancel, one_mul]

end ManyBody.Wire
