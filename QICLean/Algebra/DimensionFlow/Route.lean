/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.OperatorSchmidt.ExchangeBound
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Tactic.GCongr

/-!
# Routing changes of local dimension

The vertices have input dimensions `a v` and output dimensions `b v`.
Each edge `e` admits local dimension exchanges whose product costs multiply
to at most `d e`. Edges are undirected. Their two endpoints can be listed
in either order, and parallel edges need not have identical costs.

A route specifies the dimensions of wires and the available product
decompositions. It does not prescribe a joint permutation or require that
an individual wire reach any particular vertex. This distinction matters
for the record-dependent unitaries of a quantum repeater. A single final
receiver can invert the joint unitary.

Compare the cut in Cui, Ji, Yu and Zeng, arXiv:1602.00401v1, Definition 4.
-/

@[expose] public section

open Finset

/-- Fix one right input letter. Reading out the inverse permutation
factors the left identity through a space of dimension `n * r`. -/
theorem Matrix.Exchange.le_mul {m n r : ℕ} (h : Matrix.Exchange m n r) (hn : 0 < n) :
    m ≤ n * r := by
  obtain ⟨e, A, B, he⟩ := h
  let y : Fin n := ⟨0, hn⟩
  let L : Matrix (Fin m) (Fin n × Fin r) ℂ := Matrix.of fun x ui ↦
    if (e (x, y)).1 = ui.1 then B ui.2 (e (x, y)).2 y else 0
  let R : Matrix (Fin n × Fin r) (Fin m) ℂ := Matrix.of fun ui z ↦ A ui.2 ui.1 z
  have hLR : L * R = 1 := by
    ext x z
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single_of_mem
      (e (x, y)).1 (mem_univ _)]
    · simpa [L, R, Matrix.one_apply, eq_comm, mul_comm] using
        (he z y (e (x, y)).1 (e (x, y)).2).symm
    · intro u _ hu
      simp [L, Ne.symm hu]
  have hr := (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  simpa [hLR] using hr

namespace DimensionFlow

variable {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : E → V × V} {a b c f : V → ℕ+} {d w t : E → ℕ+}

/-- The two local factors participating in an exchange. -/
def pair (p : V × V) (m n : ℕ+) : V → ℕ+ :=
  Pi.mulSingle p.1 m * Pi.mulSingle p.2 n

@[simp] theorem pair_pow (p : V × V) (m n : ℕ+) (k : ℕ) :
    pair p m n ^ k = pair p (m ^ k) (n ^ k) := by
  rw [pair, mul_pow, pair, Pi.mulSingle_pow, Pi.mulSingle_pow]

@[simp] theorem prod_pair (p : V × V) (m n : ℕ+) (S : Finset V) :
    ∏ v ∈ S, pair p m n v = (if p.1 ∈ S then m else 1) * (if p.2 ∈ S then n else 1) := by
  simp [pair, prod_mul_distrib]

/-- A finite plan to exchange local dimensions. Parallel composition
uses separate factors at each vertex. Sequential composition may regroup
all local factors between steps. Both compositions multiply costs. -/
inductive Route (G : E → V × V) : (E → ℕ+) → (V → ℕ+) → (V → ℕ+) → Prop
  | idle (a : V → ℕ+) : Route G 1 a a
  | exchange (e : E) {m n r : ℕ+} (h : Matrix.Exchange m n r) :
      Route G (Pi.mulSingle e r) (pair (G e) m n) (pair (G e) n m)
  | parallel {a b c f : V → ℕ+} {d w : E → ℕ+} :
      Route G d a b → Route G w c f → Route G (d * w) (a * c) (b * f)
  | seq {a b c : V → ℕ+} {d w : E → ℕ+} : Route G d a b → Route G w b c → Route G (d * w) a c
  | mono {a b : V → ℕ+} {d w : E → ℕ+} : Route G d a b → d ≤ w → Route G w a b

namespace Route

theorem symm (h : Route G d a b) : Route G d b a := by
  induction h with
  | idle a => exact idle a
  | exchange e h => exact exchange e h.symm
  | parallel _ _ h h' => exact h.parallel h'
  | seq _ _ h h' => rw [mul_comm]; exact h'.seq h
  | mono _ hd h => exact h.mono hd

theorem keep (h : Route G d a b) (c : V → ℕ+) : Route G d (a * c) (b * c) := by
  simpa using h.parallel (idle c)

theorem keep_left (h : Route G d a b) (c : V → ℕ+) : Route G d (c * a) (c * b) := by
  simpa using (idle c).parallel h

theorem pow (h : Route G d a b) (k : ℕ) : Route G (d ^ k) (a ^ k) (b ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact idle _
  | succ k ih => simp only [pow_succ]; exact ih.parallel h

theorem prod {ι : Type} (s : Finset ι) {A B : ι → V → ℕ+} {D : ι → E → ℕ+}
    (h : ∀ i ∈ s, Route G (D i) (A i) (B i)) :
    Route G (∏ i ∈ s, D i) (∏ i ∈ s, A i) (∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact idle _
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).parallel (ih fun j hj ↦ h j (mem_insert_of_mem hj))

/-- A one-way transmission is an exchange with a one-dimensional factor. -/
theorem send (G : E → V × V) (e : E) (r : ℕ+) :
    Route G (Pi.mulSingle e r) (Pi.mulSingle (G e).1 r) (Pi.mulSingle (G e).2 r) := by
  have h : Matrix.Exchange r 1 r := by simpa using Matrix.Exchange.strip r 1
  simpa [pair] using (exchange (G := G) (m := r) (n := 1) (r := r) e h)

end Route

variable [Fintype E]

section
omit [DecidableEq E]

/-- The product of dimensions across an undirected cut. -/
def cut (G : E → V × V) (d : E → ℕ+) (S : Finset V) : ℕ+ :=
  ∏ e, if (G e).1 ∈ S ↔ (G e).2 ∈ S then 1 else d e

@[simp] theorem cut_one (G : E → V × V) (S : Finset V) : cut G 1 S = 1 := by
  simp [cut]

@[simp] theorem cut_mul (G : E → V × V) (d w : E → ℕ+) (S : Finset V) :
    cut G (d * w) S = cut G d S * cut G w S := by
  unfold cut
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun e _ ↦ ?_
  split <;> simp

@[simp] theorem cut_pow (G : E → V × V) (d : E → ℕ+) (S : Finset V) (j : ℕ) :
    cut G (d ^ j) S = cut G d S ^ j := by
  induction j <;> simp [pow_succ, *]

theorem cut_mono (G : E → V × V) (hd : d ≤ w) (S : Finset V) :
    cut G d S ≤ cut G w S := by
  apply Finset.prod_le_prod
  intro e _
  split
  · exact le_rfl
  exact hd e

end

@[simp] theorem cut_single (G : E → V × V) (e : E) (r : ℕ+) (S : Finset V) :
    cut G (Pi.mulSingle e r) S =
      if (G e).1 ∈ S ↔ (G e).2 ∈ S then 1 else r := by
  unfold cut
  rw [prod_eq_single_of_mem e (mem_univ _), Pi.mulSingle_eq_same]
  intro i _ hi
  simp [hi]

/-- Every route obeys the multiplicative cut inequalities. -/
theorem Route.cut_le (h : Route G d a b) (S : Finset V) :
    ∏ v ∈ S, a v ≤ (∏ v ∈ S, b v) * cut G d S := by
  induction h with
  | idle => simp
  | @exchange e m n r h =>
    have ha : m ≤ n * r := h.le_mul n.pos
    have hb : n ≤ m * r := h.symm.le_mul m.pos
    by_cases hi : (G e).1 ∈ S <;> by_cases hj : (G e).2 ∈ S <;>
      simp only [prod_pair, cut_single, hi, hj, iff_self, not_true_eq_false,
        false_iff, true_iff, ↓reduceIte, one_mul, mul_one] <;>
          first | exact ha | exact hb | simp [mul_comm]
  | parallel _ _ h h' =>
    simp only [Pi.mul_apply, prod_mul_distrib, cut_mul]
    rw [mul_mul_mul_comm]
    exact mul_le_mul' h h'
  | seq _ _ h h' =>
    rw [cut_mul, mul_comm (cut G _ S) (cut G _ S), ← mul_assoc]
    exact h.trans (mul_le_mul_left h' _)
  | mono _ hd h => exact h.trans (mul_le_mul_right (cut_mono G hd S) _)


variable [Fintype V]

section
omit [DecidableEq E]

@[simp] theorem cut_univ (G : E → V × V) (d : E → ℕ+) : cut G d univ = 1 := by
  simp [cut]

@[simp] theorem cut_compl (G : E → V × V) (d : E → ℕ+) (S : Finset V) :
    cut G d Sᶜ = cut G d S := by
  simp [cut, not_iff_not]

/-- The exact cut condition. Both sides carry the same total dimension.
On either side of every cut, the input fits the output times the crossing
capacity. -/
structure Feasible (G : E → V × V) (d : E → ℕ+) (a b : V → ℕ+) : Prop where
  total : ∏ v, a v = ∏ v, b v
  bound (S : Finset V) : ∏ v ∈ S, a v ≤ (∏ v ∈ S, b v) * cut G d S

theorem Feasible.symm (h : Feasible G d a b) : Feasible G d b a := by
  refine ⟨h.total.symm, fun S ↦ ?_⟩
  have hc := h.bound Sᶜ
  rw [cut_compl] at hc
  apply (mul_le_mul_iff_right (∏ v ∈ Sᶜ, b v)).mp
  rw [prod_mul_prod_compl, ← h.total, ← S.prod_mul_prod_compl, mul_right_comm,
    mul_assoc]
  exact mul_le_mul_right hc _

theorem Feasible.pow (h : Feasible G d a b) (j : ℕ) :
    Feasible G (d ^ j) (a ^ j) (b ^ j) := by
  constructor
  · simp only [Pi.pow_apply, prod_pow, h.total]
  · intro S
    simpa only [Pi.pow_apply, prod_pow, cut_pow, mul_pow] using
      pow_le_pow_left (h.bound S) j

end

theorem Route.feasible (h : Route G d a b) : Feasible G d a b := by
  refine ⟨le_antisymm ?_ ?_, h.cut_le⟩
  · simpa using h.cut_le univ
  · simpa using h.symm.cut_le univ

/-- A single feasible positive block forces the original cut conditions. -/
theorem Route.feasible_of_pow {j : ℕ} (hj : 0 < j) (h : Route G (d ^ j) (a ^ j) (b ^ j)) :
    Feasible G d a b := by
  have le {a b : V → ℕ+} (h : Route G (d ^ j) (a ^ j) (b ^ j)) (S : Finset V) :
      ∏ v ∈ S, a v ≤ (∏ v ∈ S, b v) * cut G d S := by
    apply (pow_le_pow_iff_left hj.ne').mp
    simpa only [Pi.pow_apply, prod_pow, cut_pow, mul_pow] using h.cut_le S
  refine ⟨le_antisymm ?_ ?_, le h⟩
  · simpa using le h univ
  · simpa using le h.symm univ

end DimensionFlow
