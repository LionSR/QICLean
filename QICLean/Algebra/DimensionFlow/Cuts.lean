/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.DimensionFlow.Route
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# Separating a network at a tight cut

If the input on one side equals its output times all crossing capacities,
use every crossing edge at full dimension in the outward direction. The two
induced routing problems satisfy all cut inequalities, including conservation
of the total dimension. No part of a crossing link is spent on auxiliary wires.
-/

@[expose] public section

open Finset Filter

namespace DimensionFlow

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : E → V × V} {a b : V → ℕ+} {d : E → ℕ+} {S T : Finset V}

/-- Retain the registers on one side. -/
def part (S : Finset V) (a : V → ℕ+) : V → ℕ+ := fun v ↦ if v ∈ S then a v else 1

/-- Only the edges internal to `S` carry nontrivial capacity. -/
def inside (G : E → V × V) (d : E → ℕ+) (S : Finset V) : E → ℕ+ :=
  fun e ↦ if (G e).1 ∈ S ∧ (G e).2 ∈ S then d e else 1

/-- The capacities used in crossing the cut. -/
def crossing (G : E → V × V) (d : E → ℕ+) (S : Finset V) : E → ℕ+ :=
  fun e ↦ if (G e).1 ∈ S ↔ (G e).2 ∈ S then 1 else d e

/-- The register on the `S` end of every crossing edge. A noncrossing
edge contributes dimension one regardless of the choice of endpoint. -/
def ports (G : E → V × V) (d : E → ℕ+) (S : Finset V) : V → ℕ+ :=
  ∏ e, Pi.mulSingle (if (G e).1 ∈ S then (G e).1 else (G e).2) (crossing G d S e)

omit [Fintype E] in
theorem crossing_partition (G : E → V × V) (d : E → ℕ+) (S : Finset V) :
    inside G d S * crossing G d S * inside G d Sᶜ = d := by
  funext e
  by_cases hx : (G e).1 ∈ S <;> by_cases hy : (G e).2 ∈ S <;>
    simp [inside, crossing, hx, hy]

omit [Fintype V] in
theorem prod_part (S T : Finset V) (a : V → ℕ+) :
    ∏ v ∈ T, part S a v = ∏ v ∈ S ∩ T, a v := by
  simp only [part, prod_ite_mem, inter_comm T S]

omit [Fintype V] in
theorem cut_inter (G : E → V × V) (d : E → ℕ+) (S T : Finset V) :
    cut G d (S ∩ T) = (∏ v ∈ T, ports G d S v) * cut G (inside G d S) T := by
  simp only [cut, ports, Finset.prod_apply]
  rw [Finset.prod_comm (s := T), ← prod_mul_distrib]
  refine prod_congr rfl fun e _ ↦ ?_
  rw [prod_pi_mulSingle']
  by_cases hx : (G e).1 ∈ S <;> by_cases hy : (G e).2 ∈ S <;>
    simp [inside, crossing, hx, hy]

@[simp] theorem prod_ports (G : E → V × V) (d : E → ℕ+) (S : Finset V) :
    ∏ v, ports G d S v = cut G d S := by
  simpa using (cut_inter G d S univ).symm

/-- The output on the sending side includes every outgoing wire.
Tightness gives exactly the new total-dimension identity. -/
theorem Feasible.restrict (h : Feasible G d a b)
    (ht : ∏ v ∈ S, a v = (∏ v ∈ S, b v) * cut G d S) :
    Feasible G (inside G d S) (part S a) (part S b * ports G d S) := by
  constructor
  · simpa only [Pi.mul_apply, prod_mul_distrib, prod_part, inter_univ, prod_ports] using ht
  intro T
  simp only [Pi.mul_apply, prod_mul_distrib, prod_part]
  simpa only [cut_inter G d S T, mul_assoc] using h.bound (S ∩ T)

/-- At a tight cut the reverse problem is tight on the complementary side. -/
theorem Feasible.compl_tight (h : Feasible G d a b)
    (ht : ∏ v ∈ S, a v = (∏ v ∈ S, b v) * cut G d S) :
    ∏ v ∈ Sᶜ, b v = (∏ v ∈ Sᶜ, a v) * cut G d Sᶜ := by
  have he := h.total
  rw [← S.prod_mul_prod_compl, ← S.prod_mul_prod_compl b, ht] at he
  rw [cut_compl, mul_comm (∏ v ∈ Sᶜ, a v)]
  exact mul_left_cancel ((mul_assoc _ _ _).symm.trans he).symm

/-- The number of edges of nontrivial capacity. -/
def edgeCount (d : E → ℕ+) : ℕ := (univ.filter fun e ↦ 1 < d e).card

theorem edgeCount_mono {w : E → ℕ+} (h : d ≤ w) : edgeCount d ≤ edgeCount w := by
  apply card_le_card
  intro e he
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.trans_le (h e)⟩

omit [Fintype V] [Fintype E] in
theorem inside_le (G : E → V × V) (d : E → ℕ+) (S : Finset V) : inside G d S ≤ d := by
  intro e
  unfold inside
  split
  · exact le_rfl
  exact one_le

omit [Fintype V] in
theorem exists_crossing (h : 1 < cut G d S) :
    ∃ e, 1 < d e ∧ ¬ ((G e).1 ∈ S ↔ (G e).2 ∈ S) := by
  by_contra! hn
  apply h.ne'
  refine prod_eq_one fun e _ ↦ ?_
  split
  · rfl
  next he => exact le_antisymm (le_of_not_gt fun hg ↦ he (hn e hg)) one_le

omit [Fintype V] in
theorem edgeCount_inside_lt (h : 1 < cut G d S) :
    edgeCount (inside G d S) < edgeCount d := by
  obtain ⟨e, hd, he⟩ := exists_crossing h
  apply card_lt_card
  constructor
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans_le (inside_le G d S i)⟩
  intro hs
  have hi := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ e, hd⟩))).2
  have hn : ¬ ((G e).1 ∈ S ∧ (G e).2 ∈ S) := fun h ↦ he (iff_of_true h.1 h.2)
  simp [inside, hn] at hi

variable [DecidableEq E]

/-- Use the entire crossing capacity in the outward direction. -/
theorem Route.cross (G : E → V × V) (d : E → ℕ+) (S : Finset V) :
    Route G (crossing G d S) (ports G d S) (ports G d Sᶜ) := by
  unfold ports
  rw [← Finset.univ_prod_mulSingle (crossing G d S)]
  apply Route.prod
  intro e _
  by_cases hx : (G e).1 ∈ S <;> by_cases hy : (G e).2 ∈ S
  · simpa [crossing, hx, hy] using (Route.idle (G := G) (1 : V → ℕ+))
  · simpa [crossing, hx, hy] using send G e (d e)
  · simpa [crossing, hx, hy] using (send G e (d e)).symm
  · simpa [crossing, hx, hy] using (Route.idle (G := G) (1 : V → ℕ+))

/-- Assemble two routes through the full set of crossing links. -/
theorem Route.of_cut {j : ℕ}
    (hl : Route G (inside G d S ^ j) (part S a ^ j) ((part S b * ports G d S) ^ j))
    (hr : Route G (inside G d Sᶜ ^ j) (part Sᶜ b ^ j) ((part Sᶜ a * ports G d Sᶜ) ^ j)) :
    Route G (d ^ j) (a ^ j) (b ^ j) := by
  rw [mul_pow] at hl hr
  have h := (hl.seq (((cross G d S).pow j).keep_left (part S b ^ j))).keep (part Sᶜ a ^ j)
  rw [mul_assoc (part S b ^ j), mul_comm (ports G d Sᶜ ^ j)] at h
  have h' := h.seq (hr.symm.keep_left (part S b ^ j))
  have hp (a : V → ℕ+) : part S a * part Sᶜ a = a := by
    ext v
    by_cases hv : v ∈ S <;> simp [part, hv]
  simpa only [← mul_pow, hp, crossing_partition] using h'

/-- Every sufficiently large block admits a route with no loss of letters. -/
def Routable (G : E → V × V) (d : E → ℕ+) (a b : V → ℕ+) : Prop :=
  ∀ᶠ j : ℕ in atTop, Route G (d ^ j) (a ^ j) (b ^ j)

theorem Routable.of_cut
    (hl : Routable G (inside G d S) (part S a) (part S b * ports G d S))
    (hr : Routable G (inside G d Sᶜ) (part Sᶜ b) (part Sᶜ a * ports G d Sᶜ)) :
    Routable G d a b := by
  filter_upwards [hl, hr] with j h₁ h₂ using Route.of_cut h₁ h₂


section Removal

/-- Deactivate one edge without changing any of the endpoint labels. -/
def remove (d : E → ℕ+) (e : E) := Function.update d e 1

omit [Fintype E] in
theorem remove_le (d : E → ℕ+) (e : E) : remove d e ≤ d := by
  intro i
  by_cases hi : i = e
  · simp [hi, remove]
  simp [remove, hi]

omit [Fintype V] in
theorem cut_remove (G : E → V × V) (d : E → ℕ+) (e : E) (S : Finset V) :
    cut G d S = cut G (remove d e) S *
      (if (G e).1 ∈ S ↔ (G e).2 ∈ S then 1 else d e) := by
  have he : remove d e * Pi.mulSingle e (d e) = d := by
    funext i
    by_cases hi : i = e <;> simp [remove, hi]
  rw [← cut_single, ← cut_mul, he]

omit [Fintype V] [DecidableEq E] in
theorem cut_submodular (G : E → V × V) (d : E → ℕ+) (S T : Finset V) :
    cut G d (S ∪ T) * cut G d (S ∩ T) ≤ cut G d S * cut G d T := by
  simp only [cut, ← prod_mul_distrib]
  refine prod_le_prod fun e _ ↦ ?_
  by_cases hx : (G e).1 ∈ S <;> by_cases hy : (G e).2 ∈ S <;>
    by_cases hu : (G e).1 ∈ T <;> by_cases hv : (G e).2 ∈ T <;>
      simp [hx, hy, hu, hv, one_le]

private theorem largest_ratio (s : Finset (ℕ+ × ℕ+)) (hs : s.Nonempty) :
    ∃ z ∈ s, ∀ w ∈ s, w.1 * z.2 ≤ z.1 * w.2 := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert z s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨z, by simp, by simp⟩
    obtain ⟨w, hw, h⟩ := ih hne
    rcases le_total (z.1 * w.2) (w.1 * z.2) with hz | hz
    · refine ⟨w, mem_insert_of_mem hw, ?_⟩
      simpa only [forall_mem_insert] using And.intro hz h
    refine ⟨z, mem_insert_self _ _, ?_⟩
    rw [forall_mem_insert]
    refine ⟨le_rfl, fun t ht ↦ ?_⟩
    apply (mul_le_mul_iff_right w.2).mp
    calc
      _ = t.1 * w.2 * z.2 := mul_right_comm _ _ _
      _ ≤ w.1 * t.2 * z.2 := mul_le_mul_left (h t ht) _
      _ = w.1 * z.2 * t.2 := mul_right_comm _ _ _
      _ ≤ z.1 * w.2 * t.2 := mul_le_mul_left hz _
      _ = _ := mul_right_comm _ _ _

/-- After deleting the edge, a cut separating its ends in one direction
imposes a lower bound on the dimension ratio. A cut in the opposite
direction imposes an upper bound. These bounds never conflict. -/
private theorem compatible (h : Feasible G d a b) (e : E)
    (hs : (G e).1 ∈ S ∧ (G e).2 ∉ S) (ht : (G e).1 ∉ T ∧ (G e).2 ∈ T) :
    (∏ v ∈ S, a v) * (∏ v ∈ T, a v) ≤
    ((∏ v ∈ S, b v) * cut G (remove d e) S) *
    ((∏ v ∈ T, b v) * cut G (remove d e) T) := by
  have hu := h.bound (S ∪ T)
  have hi := h.bound (S ∩ T)
  rw [cut_remove G d e, ite_eq_left (iff_of_true (mem_union_left _ hs.1)
    (mem_union_right _ ht.2)), mul_one] at hu
  rw [cut_remove G d e, ite_eq_left (iff_of_false
    (fun hx ↦ ht.1 (mem_inter.mp hx).2) (fun hx ↦ hs.2 (mem_inter.mp hx).1)), mul_one] at hi
  have hh := mul_le_mul' hu hi
  rw [prod_union_inter, mul_mul_mul_comm (∏ v ∈ S ∪ T, b v), prod_union_inter] at hh
  rw [mul_mul_mul_comm (∏ v ∈ S, b v)]
  exact hh.trans (mul_le_mul_right (cut_submodular G (remove d e) S T) _)

/-- Eliminate an edge at the price of one reversible exchange. The two
auxiliary registers can be carved from copies of the input whenever all
edge dimensions divide powers of the total input dimension. -/
theorem Feasible.remove_edge (h : Feasible G d a b) (e : E) :
    ∃ p q : ℕ+, p ≤ q * d e ∧ q ≤ p * d e ∧
      p * q ∣ (∏ v, a v) * (∏ v, b v) * (∏ i, d i) ∧
      Feasible G (remove d e) (a * pair (G e) q p) (b * pair (G e) p q) := by
  let x (S : Finset V) := ∏ v ∈ S, a v
  let y (S : Finset V) := (∏ v ∈ S, b v) * cut G (remove d e) S
  let I := univ.filter fun S : Finset V ↦ (G e).1 ∈ S ∧ (G e).2 ∉ S
  let J := insert ((1 : ℕ+), d e) (I.image fun S ↦ (x S, y S))
  obtain ⟨⟨p, q⟩, hmem, hmax⟩ := largest_ratio J (insert_nonempty _ _)
  have hq : q ≤ p * d e := by simpa using hmax (1, d e) (mem_insert_self _ _)
  have hc (S : Finset V) (hs : ¬ ((G e).1 ∈ S ↔ (G e).2 ∈ S)) : x S ≤ y S * d e := by
    have ht := h.bound S
    rw [cut_remove G d e, ite_eq_right hs, ← mul_assoc] at ht
    exact ht
  have hp : p ≤ q * d e ∧ p * q ∣ (∏ v, a v) * (∏ v, b v) * (∏ i, d i) ∧
      ∀ T : Finset V, (G e).1 ∉ T ∧ (G e).2 ∈ T → x T * p ≤ y T * q := by
    rcases mem_insert.mp hmem with hall | hI
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hall
      refine ⟨one_le, ?_, fun T ht ↦ ?_⟩
      · rw [one_mul]
        exact dvd_mul_of_dvd_right (dvd_prod_of_mem d (mem_univ e)) _
      · rw [mul_one]
        exact hc T (fun he ↦ ht.1 (he.mpr ht.2))
    obtain ⟨S, hS, hz⟩ := mem_image.mp hI
    have hs := (mem_filter.mp hS).2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
    refine ⟨hc S (fun he ↦ hs.2 (he.mp hs.1)), ?_, fun T ht ↦ ?_⟩
    · unfold x y
      rw [← mul_assoc]
      refine mul_dvd_mul (mul_dvd_mul (prod_dvd_prod_of_subset _ _ _ S.subset_univ)
        (prod_dvd_prod_of_subset _ _ _ S.subset_univ)) ?_
      apply prod_dvd_prod_of_dvd
      intro i _
      by_cases hi : i = e <;> simp [remove, hi]
      split <;> simp
    · rw [mul_comm (x T), mul_comm (y T)]
      exact compatible h e hs ht
  refine ⟨p, q, hp.1, hq, hp.2.1, ?_⟩
  constructor
  · simp [prod_mul_distrib, h.total, mul_comm p q]
  intro S
  simp only [Pi.mul_apply, prod_mul_distrib, prod_pair]
  rw [mul_right_comm (∏ v ∈ S, b v)]
  by_cases hi : (G e).1 ∈ S <;> by_cases hj : (G e).2 ∈ S
  · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left hi, ite_eq_left hj, mul_comm q p]
    have ht := h.bound S
    rw [cut_remove G d e, ite_eq_left (iff_of_true hi hj), mul_one] at ht
    exact mul_le_mul_left ht _
  · simp only [hi, hj, ↓reduceIte, mul_one]
    rw [mul_comm _ p]
    exact hmax (x S, y S) (mem_insert_of_mem (mem_image_of_mem _
      (mem_filter.mpr ⟨mem_univ _, hi, hj⟩)))
  · simp only [hi, hj, ↓reduceIte, one_mul]
    exact hp.2.2 S ⟨hi, hj⟩
  · simp only [hi, hj, ↓reduceIte, mul_one]
    have ht := h.bound S
    rw [cut_remove G d e, ite_eq_left (iff_of_false hi hj), mul_one] at ht
    exact ht

end Removal

end DimensionFlow
