/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Algebra.DimensionFlow.Scaling
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Paying for closed walks in a multiplicative flow

Products are conserved at each vertex. Splitting into primes turns this
into conservation of the number of wires at each prime separately.
Given a rule for concatenating wires and a rule for closing a walk,
one can account for the entire flow in any commutative monoid. The
labels can record edge costs as well as inputs and outputs left open
by a conditional transmission.
-/

@[expose] public section

open Finset

namespace DimensionFlow

variable {V E M : Type} [DecidableEq V] [CommMonoid M]

namespace Circulation

/-- A finite family of directed prime wires. Only its size, two profiles
of endpoints and product of labels matter. -/
inductive Wires (P : V → V → ℕ+ → M → Prop) :
    ℕ → (V → ℕ+) → (V → ℕ+) → M → Prop
  | nil : Wires P 0 1 1 1
  | cons {n a b u v p x y} (hp : p.val.Prime) (h : P u v p x) (t : Wires P n a b y) :
      Wires P (n + 1) (Pi.mulSingle u p * a) (Pi.mulSingle v p * b) (x * y)

variable {P : V → V → ℕ+ → M → Prop}
  {a b c d : V → ℕ+} {n k : ℕ} {u v : V} {p : ℕ+} {x y : M}

private theorem Wires.append (h : Wires P n a b x) (h' : Wires P k c d y) :
    Wires P (k + n) (a * c) (b * d) (x * y) := by
  induction h with
  | nil => simpa using h'
  | cons hp hh _ ih =>
    simp only [← Nat.add_assoc, mul_assoc]
    exact .cons hp hh ih

private theorem Wires.take (h : Wires P n a b x) (hp : p.val.Prime) (hd : p.val ∣ (a v).val) :
    ∃ (k : ℕ) (w : V) (c d : V → ℕ+) (y z : M),
      n = k + 1 ∧ a = Pi.mulSingle v p * c ∧ b = Pi.mulSingle w p * d ∧
      x = y * z ∧ P v w p y ∧ Wires P k c d z := by
  induction h with
  | nil => exact (hp.not_dvd_one hd).elim
  | @cons n a b i j q x y hq h t ih =>
    rw [Pi.mul_apply, PNat.mul_coe] at hd
    rcases hp.dvd_mul.mp hd with he | he
    · by_cases hv : v = i
      · subst i
        rw [Pi.mulSingle_eq_same] at he
        obtain rfl : p = q := PNat.eq ((Nat.dvd_prime hq).mp he |>.resolve_left hp.ne_one)
        exact ⟨n, j, a, b, x, y, rfl, rfl, rfl, rfl, h, t⟩
      rw [Pi.mulSingle_eq_of_ne hv] at he
      exact (hp.not_dvd_one he).elim
    obtain ⟨k, w, c, d, r, s, rfl, rfl, rfl, rfl, hr, hs⟩ := ih he
    exact ⟨k + 1, w, _, _, r, _, rfl, mul_left_comm _ _ _, mul_left_comm _ _ _,
      mul_left_comm _ _ _, hr, .cons hq h hs⟩

private theorem Wires.close {Q : M → Prop}
    (join : ∀ {u v w : V} {p x y}, p.val.Prime → P u v p x → P v w p y → P u w p (x * y))
    (close : ∀ {v : V} {p x}, p.val.Prime → P v v p x → Q x)
    (h₁ : Q 1) (hm : ∀ {x y}, Q x → Q y → Q (x * y))
    (h : Wires P n a b x) (hab : a = b) : Q x := by
  induction n generalizing a b x with
  | zero =>
    cases h
    exact h₁
  | succ n ih =>
    cases h with
    | @cons _ a b i j p x y hp h t =>
      by_cases he : i = j
      · subst j
        exact hm (close hp h) (ih t (mul_left_cancel hab))
      have hd := congrFun hab j
      rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (Ne.symm he), one_mul, Pi.mul_apply,
        Pi.mulSingle_eq_same] at hd
      obtain ⟨k, w, c, d, r, s, rfl, rfl, rfl, rfl, hr, hs⟩ := t.take hp
        (show p.val ∣ (a j).val by rw [hd, PNat.mul_coe]; exact dvd_mul_right _ _)
      rw [← mul_assoc]
      apply ih (.cons hp (join hp h hr) hs)
      rw [mul_left_comm] at hab
      exact mul_left_cancel hab

/-- A labelled collection can split wires of composite dimension into
parallel wires with prime dimensions. -/
def Family (P : V → V → ℕ+ → M → Prop) (a b : V → ℕ+) (x : M) : Prop :=
  ∃ n, Wires P n a b x

theorem Family.mul (h : Family P a b x) (g : Family P c d y) :
    Family P (a * c) (b * d) (x * y) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, g⟩ := g
  exact ⟨_, h.append g⟩

theorem Family.prod {I : Type} (S : Finset I) {a b : I → V → ℕ+} {x : I → M}
    (h : ∀ i ∈ S, Family P (a i) (b i) (x i)) :
    Family P (∏ i ∈ S, a i) (∏ i ∈ S, b i) (∏ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact ⟨_, .nil⟩
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj ↦ h _ (mem_insert_of_mem hj))

/-- Split one labelled register into prime factors. -/
theorem Family.single (u v : V) (p : ℕ+) (f : ℕ+ → M)
    (h₁ : f 1 = 1) (hm : ∀ x y, f (x * y) = f x * f y)
    (h : ∀ q : ℕ+, q.val.Prime → P u v q (f q)) :
    Family P (Pi.mulSingle u p) (Pi.mulSingle v p) (f p) := by
  obtain ⟨n, hn⟩ := p
  induction n using Nat.recOnMul with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | one =>
    change Family P (Pi.mulSingle u 1) (Pi.mulSingle v 1) (f 1)
    rw [Pi.mulSingle_one, Pi.mulSingle_one, h₁]
    exact ⟨_, .nil⟩
  | prime p hp =>
    refine ⟨1, ?_⟩
    simpa only [mul_one] using Wires.cons (p := ⟨p, hn⟩) hp (h ⟨p, hn⟩ hp) (Wires.nil (P := P))
  | mul a b ha hb =>
    have ha' := Nat.pos_of_mul_pos_right hn
    have hb' := Nat.pos_of_mul_pos_left hn
    let x : ℕ+ := ⟨a, ha'⟩
    let y : ℕ+ := ⟨b, hb'⟩
    change Family P (Pi.mulSingle u (x * y)) (Pi.mulSingle v (x * y)) (f (x * y))
    rw [Pi.mulSingle_mul, Pi.mulSingle_mul, hm]
    exact (ha ha').mul (hb hb')

/-- **Closure by prime cycles.** Any rule for a single closed walk
extends to a multiplicatively balanced family of wires. -/
theorem Family.close {Q : M → Prop}
    (join : ∀ {u v w : V} {p x y}, p.val.Prime → P u v p x → P v w p y → P u w p (x * y))
    (close : ∀ {v : V} {p x}, p.val.Prime → P v v p x → Q x)
    (h₁ : Q 1) (hm : ∀ {x y}, Q x → Q y → Q (x * y))
    (h : Family P a b x) (hab : a = b) : Q x := by
  obtain ⟨_, h⟩ := h
  exact h.close join close h₁ hm hab

end Circulation

open Circulation

/-- Complete the two-terminal network by a single return wire.
Its label can account for the external data. Each edge has a forward
and a backward label. -/
theorem Balanced.circulation [Fintype E] {P : V → V → ℕ+ → M → Prop}
    {H : E → V × V} {p q : E → ℕ+} {s t : V} {m : ℕ+} {f g : E → M} {w : M}
    (h : Balanced H (Pi.mulSingle s m) (Pi.mulSingle t m) p q)
    (hf : ∀ e, Family P (Pi.mulSingle (H e).1 (p e)) (Pi.mulSingle (H e).2 (p e)) (f e))
    (hg : ∀ e, Family P (Pi.mulSingle (H e).2 (q e)) (Pi.mulSingle (H e).1 (q e)) (g e))
    (hw : Family P (Pi.mulSingle t m) (Pi.mulSingle s m) w) :
    Family P (Pi.mulSingle t m * traffic H p q) (Pi.mulSingle t m * traffic H p q)
      (w * ∏ e, f e * g e) := by
  have ha : Family P (traffic H p q) (traffic H q p) (∏ e, f e * g e) := by
    apply Family.prod
    intro e _
    unfold pair
    rw [mul_comm (Pi.mulSingle (H e).1 (q e) : V → ℕ+)]
    exact (hf e).mul (hg e)
  have hh := hw.mul ha
  rw [show Pi.mulSingle s m * traffic H q p = _ from h] at hh
  exact hh

end DimensionFlow
