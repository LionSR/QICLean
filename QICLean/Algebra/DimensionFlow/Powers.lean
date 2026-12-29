/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.DimensionFlow.Cuts
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-!
# Reusing registers within the input

A step of length `L` may require an extra factor `c` but returns the same
*dimensions* after each step. Its contents need not be restored. This costs
no free ancilla if the factor is initially taken from the input and returned
as part of the output. A fixed saving per step pays for these two operations
and a bounded number of remaining copies.
-/

@[expose] public section

open Finset Filter
namespace DimensionFlow

variable {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : E → V × V} {a b c : V → ℕ+} {d : E → ℕ+} {x y z : V}

namespace Route

/-- Run consecutive steps on separate inputs, using the same extra
registers throughout. -/
theorem repeat_with (h : Route G d (a * c) (b * c)) (j : ℕ) :
    Route G (d ^ j) (a ^ j * c) (b ^ j * c) := by
  induction j with
  | zero => simp only [pow_zero, one_mul]; exact idle _
  | succ j ih =>
    have h₁ := h.keep_left (a ^ j)
    rw [← mul_assoc, ← mul_assoc] at h₁
    have h₂ := ih.keep b
    rw [mul_right_comm (a ^ j), mul_right_comm (b ^ j)] at h₂
    simpa only [pow_succ, mul_comm d] using h₁.seq h₂

/-- Pay for setup, cleanup and a remainder out of a saving of at
least one copy per period. -/
theorem routable_of_period {L R i j m k : ℕ} {z : V → ℕ+}
    (hlt : R < L) (hstep : Route G (d ^ R) (a ^ L * c) (b ^ L * c))
    (hi : Route G (d ^ i) (a ^ m) (c * z)) (hj : Route G (d ^ j) (b ^ m) (c * z))
    (hk : Route G (d ^ k) a b) : Routable G d a b := by
  apply eventually_atTop.mpr
  refine ⟨m + L * (i + j + k * L), fun n hn ↦ ?_⟩
  let q := (n - m) / L
  let r := (n - m) % L
  have hL : 0 < L := by omega
  have hq : i + j + k * L ≤ q := (Nat.le_div_iff_mul_le hL).mpr (by
    rw [mul_comm]; omega)
  have hr : r < L := Nat.mod_lt _ hL
  have he : L * q + m + r = n := by
    have hh : r + L * q = n - m := Nat.mod_add_div _ _
    omega
  have hc : i + R * q + j + k * r ≤ n := by
    have h₁ := Nat.mul_le_mul_right q hlt
    rw [Nat.succ_mul] at h₁
    have h₂ := Nat.mul_le_mul_left k hr.le
    omega
  have step := (hstep.repeat_with q).keep z
  rw [← pow_mul, ← pow_mul, ← pow_mul, mul_assoc (a ^ _), mul_assoc (b ^ _)] at step
  have start := hi.keep_left (a ^ (L * q))
  have finish := hj.symm.keep_left (b ^ (L * q))
  have whole := ((start.seq step).seq finish).parallel (hk.pow r)
  rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
    ← pow_add, he] at whole
  exact whole.mono (fun e ↦ by
    simp only [Pi.pow_apply]
    exact pow_le_pow_right one_le hc)

end Route

/-- With a finite but unspecified number of copies, a register of any
given size can travel from the first vertex to the second. -/
def Linked (G : E → V × V) (d : E → ℕ+) (x y : V) : Prop :=
  ∀ r : ℕ+, ∃ n : ℕ, Route G (d ^ n) (Pi.mulSingle x r) (Pi.mulSingle y r)

theorem Linked.refl (G : E → V × V) (d : E → ℕ+) (x : V) : Linked G d x x :=
  fun _ ↦ ⟨0, by rw [pow_zero]; exact Route.idle _⟩

theorem Linked.symm (h : Linked G d x y) : Linked G d y x := by
  intro r
  obtain ⟨n, hn⟩ := h r
  exact ⟨n, hn.symm⟩

theorem Linked.trans (h : Linked G d x y) (h' : Linked G d y z) : Linked G d x z := by
  intro r
  obtain ⟨n, hn⟩ := h r
  obtain ⟨m, hm⟩ := h' r
  exact ⟨n + m, by rw [pow_add]; exact hn.seq hm⟩

theorem Linked.edge (G : E → V × V) {e : E} (h : 1 < d e) :
    Linked G d (G e).1 (G e).2 := by
  intro r
  refine ⟨r, (Route.send G e r).mono ?_⟩
  intro i
  by_cases he : i = e
  · subst i
    rw [Pi.mulSingle_eq_same, Pi.pow_apply]
    exact (Nat.lt_pow_self h (n := (r : ℕ))).le
  rw [Pi.mulSingle_eq_of_ne he]
  exact one_le

variable [Fintype V]

/-- A profile supported on vertices linked to `x` may be assembled at
`x` in a finite number of copies. -/
theorem gather (h : ∀ v, a v ≠ 1 → Linked G d x v) :
    ∃ n : ℕ, Route G (d ^ n) a (Pi.mulSingle x (∏ v, a v)) := by
  have hs (S : Finset V) : ∃ n : ℕ, Route G (d ^ n)
      (∏ v ∈ S, Pi.mulSingle v (a v)) (Pi.mulSingle x (∏ v ∈ S, a v)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp only [pow_zero, prod_empty, Pi.mulSingle_one]; exact Route.idle _⟩
    | @insert v S hv ih =>
      obtain ⟨n, hn⟩ := ih
      have ht : ∃ m : ℕ, Route G (d ^ m) (Pi.mulSingle v (a v)) (Pi.mulSingle x (a v)) := by
        by_cases ha : a v = 1
        · exact ⟨0, by simp only [ha, pow_zero, Pi.mulSingle_one]; exact Route.idle _⟩
        exact (h v ha).symm _
      obtain ⟨m, hm⟩ := ht
      exact ⟨m + n, by rw [prod_insert hv, prod_insert hv, Pi.mulSingle_mul, pow_add]
                       exact hm.parallel hn⟩
  simpa only [univ_prod_mulSingle] using hs univ

/-- Open and close a period with a fixed number of copies. All temporary
registers come from actual inputs, including when the total dimension has
several prime factors. -/
theorem routable_of_buffer {L R m : ℕ}
    (hlt : R < L) (hstep : Route G (d ^ R) (a ^ L * c) (b ^ L * c))
    (ht : ∏ v, a v = ∏ v, b v) (hd : (∏ v, c v) ∣ (∏ v, a v) ^ m)
    (ha : ∀ v, a v ≠ 1 → Linked G d x v) (hb : ∀ v, b v ≠ 1 → Linked G d x v)
    (hc : ∀ v, c v ≠ 1 → Linked G d x v) : Routable G d a b := by
  obtain ⟨z, hz⟩ := hd
  obtain ⟨i, hi⟩ := gather ha
  obtain ⟨j, hj⟩ := gather hb
  obtain ⟨k, hk⟩ := gather hc
  rw [← ht] at hj
  have aux := (hk.keep (Pi.mulSingle x z)).symm
  rw [← Pi.mulSingle_mul, ← hz, Pi.mulSingle_pow] at aux
  apply Route.routable_of_period (m := m) (z := Pi.mulSingle x z) (i := i * m + k)
    (j := j * m + k) (k := i + j) hlt hstep
  · rw [pow_add, pow_mul]
    exact (hi.pow m).seq aux
  · rw [pow_add, pow_mul]
    exact (hj.pow m).seq aux
  · rw [pow_add]
    exact hi.seq hj.symm


variable [Fintype E]

omit [DecidableEq E] in
theorem Feasible.exists_surplus (h : Feasible G d a b) (hn : a ≠ b) :
    ∃ x, b x < a x := by
  by_contra! hle
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  exact (prod_lt_prod (fun v _ ↦ hle v)
    ⟨x, mem_univ x, (hle x).lt_of_ne hx⟩).ne h.total

omit [DecidableEq E] in
theorem Feasible.equal_of_trivial_cut (h : Feasible G d a b) (S : Finset V)
    (hc : cut G d S = 1) : ∏ v ∈ S, a v = ∏ v ∈ S, b v := by
  apply le_antisymm
  · simpa only [hc, mul_one] using h.bound S
  · simpa only [hc, mul_one] using h.symm.bound S

/-- If no tight cut splits the problem into smaller ones, all nontrivial
inputs and outputs lie in a single connected component. A surplus vertex
also gives an incident edge of nontrivial capacity in that component. -/
theorem Feasible.linked_registers (h : Feasible G d a b) (hn : a ≠ b)
    (hs : ∀ S : Finset V, (∏ v ∈ S, a v) = (∏ v ∈ S, b v) * cut G d S →
      cut G d S = 1 ∧ ((∏ v ∈ S, a v) = 1 ∨ (∏ v ∈ Sᶜ, b v) = 1)) :
    ∃ (x : V) (e : E), 1 < d e ∧ 1 < ∏ v, a v ∧
      (∀ v, a v ≠ 1 → Linked G d x v) ∧ (∀ v, b v ≠ 1 → Linked G d x v) ∧
      Linked G d x (G e).1 ∧ Linked G d x (G e).2 := by
  classical
  obtain ⟨x, hx⟩ := h.exists_surplus hn
  have hx' : 1 < a x := lt_of_le_of_lt one_le hx
  have hxcut : 1 < cut G d {x} := by
    by_contra! hle
    have he := h.equal_of_trivial_cut {x} (le_antisymm hle one_le)
    exact hx.ne (by simpa using he.symm)
  obtain ⟨e, he, hxe⟩ := exists_crossing hxcut
  have ht := Linked.edge G he
  have hxe' : Linked G d x (G e).1 ∧ Linked G d x (G e).2 := by
    by_cases h₁ : (G e).1 = x
    · rw [← h₁]
      exact ⟨Linked.refl _ _ _, ht⟩
    have h₂ : (G e).2 = x := by
      by_contra h₂
      exact hxe (by simp [h₁, h₂])
    rw [← h₂]
    exact ⟨ht.symm, Linked.refl _ _ _⟩
  let S := univ.filter (Linked G d x)
  have hS (v : V) : v ∈ S ↔ Linked G d x v := by simp [S]
  have hcut : cut G d S = 1 := by
    by_contra hne
    obtain ⟨i, hi, hn⟩ := exists_crossing (lt_of_le_of_ne one_le (Ne.symm hne))
    rw [hS, hS] at hn
    have hh := Linked.edge G hi
    exact hn ⟨fun g ↦ g.trans hh, fun g ↦ g.trans hh.symm⟩
  have hex : 1 < ∏ v ∈ S, a v :=
    hx'.trans_le (single_le_prod (fun _ _ ↦ one_le) ((hS x).mpr (Linked.refl _ _ _)))
  have hb := (hs S (by rw [hcut, mul_one]; exact h.equal_of_trivial_cut _ hcut)).2.resolve_left
    hex.ne'
  have ha : ∏ v ∈ Sᶜ, a v = 1 := (h.equal_of_trivial_cut _ (by rw [cut_compl, hcut])).trans hb
  have hg (c : V → ℕ+) (heq : ∏ v ∈ Sᶜ, c v = 1) (v : V) (hv : c v ≠ 1) :
      Linked G d x v := by
    apply (hS v).mp
    by_contra hnot
    exact hv (le_antisymm
      ((single_le_prod (fun _ _ ↦ one_le) (mem_compl.mpr hnot)).trans_eq heq) one_le)
  exact ⟨x, e, he, hx'.trans_le (single_le_prod (fun _ _ ↦ one_le) (mem_univ x)),
    hg a ha, hg b hb, hxe'⟩


section Rounding
omit [DecidableEq E]

/-- Round each capacity down to a power of the total input dimension.
This makes every auxiliary dimension divide some power of that total. -/
private def rounded (P : ℕ+) (d : E → ℕ+) (l : ℕ) : E → ℕ+ :=
  fun e ↦ P ^ Nat.log P ((d e : ℕ) ^ l)

omit [Fintype E] in
private theorem rounded_le (P : ℕ+) (d : E → ℕ+) (l : ℕ) : rounded P d l ≤ d ^ l := by
  intro e
  exact Nat.pow_log_le_self _ (pow_ne_zero l (d e).pos.ne')

omit [Fintype V] in
private theorem cost_round (G : E → V × V) {P : ℕ+} (hp : 1 < P) (d : E → ℕ+) (l : ℕ)
    (S : Finset V) :
    cut G d S ^ (l + 2) ≤ cut G (rounded P d l) S * (∏ e, (P * d e ^ 2)) := by
  unfold cut
  rw [← Finset.prod_pow, ← prod_mul_distrib]
  refine prod_le_prod fun e _ ↦ ?_
  split
  · simp
  have hl : d e ^ l ≤ rounded P d l e * P :=
    (Nat.lt_pow_succ_log_self (b := (P : ℕ)) hp ((d e : ℕ) ^ l)).le
  rw [pow_add, ← mul_assoc]
  exact mul_le_mul_left hl _

private theorem eventually_pay {a b : ℕ+} (h : a < b) (C : ℕ+) :
    ∀ᶠ l : ℕ in atTop, C * a ^ (l + 2) ≤ b ^ (l + 2) := by
  filter_upwards [eventually_ge_atTop (27 * (C : ℕ) * (b : ℕ) ^ 3)] with l hl
  have hh := Matrix.Exchange.quadratic_le_pow (a := (a : ℕ)) (b := (b : ℕ))
    (j := l + 2) (C := (C : ℕ)) h (by omega)
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right (C : ℕ)
    (show 0 < (l + 2 + 1) ^ 2 by positivity))).trans hh

/-- Two spare copies and rounding every capacity down to a power of
`P` preserve feasibility for a sufficiently large block if each cut of
nontrivial capacity has strict slack. -/
theorem Feasible.reserve (h : Feasible G d a b) {P : ℕ+} (hp : 1 < P)
    (hs : ∀ S, 1 < cut G d S → (∏ v ∈ S, a v) < (∏ v ∈ S, b v) * cut G d S) :
    ∃ (l : ℕ) (w : E → ℕ+) (u : ℕ), w ≤ d ^ l ∧ (∏ e, w e) = P ^ u ∧
      Feasible G w (a ^ (l + 2)) (b ^ (l + 2)) := by
  let C := ∏ e, P * d e ^ 2
  have he : ∀ᶠ l : ℕ in atTop, ∀ S : Finset V,
      (∏ v ∈ S, a v) ^ (l + 2) ≤ (∏ v ∈ S, b v) ^ (l + 2) * cut G (rounded P d l) S := by
    apply eventually_all.mpr
    intro S
    rcases (one_le : 1 ≤ cut G d S).eq_or_lt with hc | hc
    · filter_upwards with l
      rw [h.equal_of_trivial_cut S hc.symm]
      exact le_mul_of_one_le_right' one_le
    filter_upwards [eventually_pay (hs S hc) C] with l hl
    apply (mul_le_mul_iff_left C).mp
    refine hl.trans ?_
    rw [mul_pow, mul_comm C, mul_assoc]
    exact mul_le_mul_right (cost_round G hp d l S) _
  obtain ⟨l, hl⟩ := he.exists
  refine ⟨l, rounded P d l, ∑ e, Nat.log P ((d e : ℕ) ^ l), rounded_le _ _ _, ?_, ?_⟩
  · exact prod_pow_eq_pow_sum _ _ _
  constructor
  · simpa only [Pi.pow_apply, prod_pow] using congrArg (· ^ (l + 2)) h.total
  · intro S
    simpa only [Pi.pow_apply, prod_pow] using hl S

end Rounding
end DimensionFlow
