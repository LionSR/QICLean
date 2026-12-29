/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Unit flows for the exponents of a common multiplier

Use an integral flow with the fewest possible active edges. There is
then no nonempty balanced subcollection of those directed edges. In
particular, two assignments agreeing on all external inputs and obeying
the same local relabellings cannot disagree around an internal cycle.
-/

@[expose] public section

open Finset
namespace DimensionFlow

variable {V E : Type} [DecidableEq V]

/-- Relabelling the endpoints does not affect the undirected network. -/
def Orients (G H : E → V × V) : Prop := ∀ e, H e = G e ∨ H e = (G e).swap

/-- Signed demand at a vertex for one transmission. -/
def demand (p : V × V) (v : V) : ℤ :=
  (if p.1 = v then 1 else 0) - (if p.2 = v then 1 else 0)

/-- The contribution of one undirected edge to a unit cut. -/
def slices (p : V × V) (S : Finset V) : ℤ := if p.1 ∈ S ↔ p.2 ∈ S then 0 else 1

/-- A minimum-support integral unit flow. -/
structure UnitFlow (H : E → V × V) (T : Finset E) (b : V → ℤ) : Prop where
  balance (v : V) : b v = ∑ e ∈ T, demand (H e) v
  minimal (U : Finset E) : U ⊆ T → (∀ v, ∑ e ∈ U, demand (H e) v = 0) → U = ∅

namespace UnitFlow

variable {G H : E → V × V} {T : Finset E} {b : V → ℤ}

theorem demand_sum (p : V × V) (S : Finset V) :
    ∑ v ∈ S, demand p v =
      (if p.1 ∈ S then 1 else 0) - (if p.2 ∈ S then 1 else 0) := by
  simp [demand, sum_sub_distrib]

private theorem submodular (G : E → V × V) (T : Finset E) (S R : Finset V) :
    (∑ e ∈ T, slices (G e) (S ∪ R)) + ∑ e ∈ T, slices (G e) (S ∩ R) ≤
      (∑ e ∈ T, slices (G e) S) + ∑ e ∈ T, slices (G e) R := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  simp only [slices, mem_union, mem_inter]
  split_ifs <;> first | decide | grind

private theorem choose_edge (p : V × V)
    (h : ∀ S : Finset V, ∑ v ∈ S, b v ≤ slices p S + ∑ i ∈ T, slices (G i) S)
    {S : Finset V} (hS : (∑ i ∈ T, slices (G i) S) < ∑ v ∈ S, b v) :
    ∃ q : V × V, (q = p ∨ q = p.swap) ∧
      ∀ R : Finset V, ∑ v ∈ R, (b v - demand q v) ≤ ∑ i ∈ T, slices (G i) R := by
  obtain ⟨q, hq, hs, ht⟩ : ∃ q : V × V, (q = p ∨ q = p.swap) ∧
      q.1 ∈ S ∧ q.2 ∉ S := by
    by_cases hx : p.1 ∈ S
    · refine ⟨p, Or.inl rfl, hx, fun hy ↦ ?_⟩
      exact hS.not_ge (by simpa [slices, hx, hy] using h S)
    refine ⟨p.swap, Or.inr rfl, ?_, hx⟩
    by_contra hy
    exact hS.not_ge (by simpa [slices, hx, show p.2 ∉ S from hy] using h S)
  have hh (R : Finset V) : ∑ v ∈ R, b v ≤ slices q R + ∑ i ∈ T, slices (G i) R := by
    rcases hq with rfl | rfl
    · exact h R
    simpa [slices, iff_comm] using h R
  refine ⟨q, hq, fun R ↦ ?_⟩
  rw [sum_sub_distrib, demand_sum]
  have hR := hh R
  by_cases hx : q.1 ∈ R
  · by_cases hy : q.2 ∈ R <;> simp [slices, hx, hy] at hR ⊢ <;> omega
  by_cases hy : q.2 ∈ R
  · have hu := hh (S ∪ R)
    have hi := hh (S ∩ R)
    rw [show slices q (S ∪ R) = 0 by simp [slices, hs, hy]] at hu
    rw [show slices q (S ∩ R) = 0 by simp [slices, hx, ht]] at hi
    have hm : (∑ v ∈ S ∪ R, b v) + ∑ v ∈ S ∩ R, b v =
        (∑ v ∈ S, b v) + ∑ v ∈ R, b v := sum_union_inter
    have hc := submodular G T S R
    rw [ite_eq_right hx, ite_eq_left hy]
    omega
  simpa [slices, hx, hy] using hR

variable [Fintype V]

private theorem decompose (hb : ∑ v, b v = 0)
    (h : ∀ S : Finset V, ∑ v ∈ S, b v ≤ ∑ e ∈ T, slices (G e) S) :
    ∃ H U, Orients G H ∧ U ⊆ T ∧ ∀ v, b v = ∑ e ∈ U, demand (H e) v := by
  classical
  induction T using Finset.induction_on generalizing b with
  | empty =>
    refine ⟨G, ∅, fun _ ↦ Or.inl rfl, Subset.rfl, fun v ↦ ?_⟩
    have hv := h {v}
    have hc := h {v}ᶜ
    have ht := ({v} : Finset V).sum_add_sum_compl b
    simp only [sum_empty, sum_singleton, hb] at hv hc ht ⊢
    omega
  | @insert e T he ih =>
    by_cases hh : ∀ S : Finset V, ∑ v ∈ S, b v ≤ ∑ i ∈ T, slices (G i) S
    · obtain ⟨H, U, hH, hU, hbal⟩ := ih hb hh
      exact ⟨H, U, hH, hU.trans (subset_insert _ _), hbal⟩
    obtain ⟨S, hS⟩ := not_forall.mp hh
    simp only [sum_insert he] at h
    obtain ⟨q, hq, hcut⟩ := choose_edge (G e) h (lt_of_not_ge hS)
    have hb' : ∑ v, (b v - demand q v) = 0 := by
      rw [sum_sub_distrib, hb, demand_sum]
      simp
    obtain ⟨H, U, hH, hU, hbal⟩ := ih hb' hcut
    refine ⟨Function.update H e q, insert e U, ?_, insert_subset_insert e hU, fun v ↦ ?_⟩
    · intro i
      by_cases hi : i = e
      · simpa [hi] using hq
      simpa [hi] using hH i
    rw [sum_insert (show e ∉ U from fun hi ↦ he (hU hi)), Function.update_self]
    have hval : ∑ i ∈ U, demand (Function.update H e q i) v = ∑ i ∈ U, demand (H i) v := by
      apply sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (show i ≠ e from fun h₁ ↦ he (h₁ ▸ hU hi))]
    rw [hval, ← hbal]
    omega

/-- Integral routing of all the unit demands, without any closed circulation. -/
theorem exists_of_cuts (G : E → V × V) (T : Finset E) (b : V → ℤ) (hb : ∑ v, b v = 0)
    (h : ∀ S : Finset V, ∑ v ∈ S, b v ≤ ∑ e ∈ T, slices (G e) S) :
    ∃ H U, Orients G H ∧ U ⊆ T ∧ UnitFlow H U b := by
  classical
  obtain ⟨H, U, hH, hU, hbal⟩ := decompose hb h
  let F := U.powerset.filter fun R ↦ ∀ v, b v = ∑ e ∈ R, demand (H e) v
  obtain ⟨R, hR, hmin⟩ := F.exists_min_image Finset.card
    ⟨U, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hbal⟩⟩
  obtain ⟨hr, hsum⟩ := mem_filter.mp hR
  replace hr := mem_powerset.mp hr
  refine ⟨H, R, hH, hr.trans hU, hsum, fun W hw hz ↦ ?_⟩
  have hmem : R \ W ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans hr), fun v ↦ ?_⟩
    rw [hsum, ← sum_sdiff hw, hz, add_zero]
  have hm := hmin _ hmem
  rw [card_sdiff_of_subset hw] at hm
  have hs := card_le_card hw
  exact card_eq_zero.mp (by omega)

end UnitFlow

/-- Edges attached to a vertex at a specified end. -/
abbrev Fibre {I : Type} (f : I → V) (v : V) := {i : I // f i = v}

/-- Contributions of a family of edge weights at one end. -/
theorem sum_at {I : Type} [Fintype I] (f : I → V) (v : V) (w : I → ℤ) :
    (∑ i, if f i = v then w i else 0) = ∑ i : Fibre f v, w i.val := by
  rw [← sum_filter]
  exact sum_subtype _ (fun _ ↦ by simp) w

/-- The two endpoint functions of a unit flow, restricted to the
active edges. -/
abbrev tail (H : E → V × V) (T : Finset E) (e : T) := (H e.val).1

/-- The receiving endpoint of an active edge. -/
abbrev head (H : E → V × V) (T : Finset E) (e : T) := (H e.val).2

/-- The difference in the counts of external wires at each vertex. -/
def excess (a b : V → ℕ) (v : V) : ℤ := (a v : ℤ) - b v

/-- At a vertex, pair each input slot with an output slot. -/
abbrev Pairing (H : E → V × V) (T : Finset E) (a b : V → ℕ) :=
  ∀ v, Fin (a v) ⊕ Fibre (head H T) v ≃ Fin (b v) ⊕ Fibre (tail H T) v

variable {H : E → V × V} {T : Finset E} {a b : V → ℕ}

/-- Unit balance gives precisely the equality of slot counts. -/
noncomputable def UnitFlow.pairing (h : UnitFlow H T (excess a b)) : Pairing H T a b := fun v ↦
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have hh := h.balance v
    rw [← sum_attach] at hh
    change excess a b v = ∑ e : T, ((if tail H T e = v then (1 : ℤ) else 0) -
      (if head H T e = v then (1 : ℤ) else 0)) at hh
    rw [sum_sub_distrib, sum_at (tail H T) v (fun _ ↦ 1),
      sum_at (head H T) v (fun _ ↦ 1)] at hh
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, excess] at hh
    omega)

/-- Exchange the roles of inputs and outputs by reversing each edge. -/
theorem UnitFlow.reverse (h : UnitFlow H T (excess a b)) :
    UnitFlow (fun e ↦ (H e).swap) T (excess b a) := by
  have hr (v : V) (U : Finset E) :
      ∑ e ∈ U, demand (H e).swap v = -∑ e ∈ U, demand (H e) v := by
    simp [demand, sum_sub_distrib]
  constructor
  · intro v
    rw [hr, ← h.balance]
    simp [excess]
  intro U hu hU
  exact h.minimal U hu (fun v ↦ neg_eq_zero.mp ((hr v U).symm.trans (hU v)))

variable [Finite V]

/-- A collection of active edges with at least as many entrances as
exits at each vertex must be empty. -/
theorem UnitFlow.empty_of_nonpos {u : V → ℤ} (h : UnitFlow H T u) (U : Finset T)
    (hU : ∀ v, ∑ e ∈ U, demand (H e.val) v ≤ 0) : U = ∅ := by
  classical
  let := Fintype.ofFinite V
  let W := U.map (Function.Embedding.subtype (· ∈ T))
  have hw : W ⊆ T := by
    intro i hi
    obtain ⟨e, _, rfl⟩ := mem_map.mp hi
    exact e.property
  have hz : ∑ v, ∑ e ∈ U, demand (H e.val) v = 0 := by
    rw [sum_comm]
    simp [UnitFlow.demand_sum]
  have he := (sum_eq_zero_iff_of_nonpos (fun v _ ↦ hU v)).mp hz
  have hem : W = ∅ := h.minimal W hw (fun v ↦ by simpa [W] using he v (mem_univ _))
  exact card_eq_zero.mp (by rw [← card_map (f := Function.Embedding.subtype (· ∈ T)),
    show U.map _ = ∅ from hem, card_empty])

end DimensionFlow
