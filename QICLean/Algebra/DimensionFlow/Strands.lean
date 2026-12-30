/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Algebra.DimensionFlow.UnitFlow
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Abel

/-!
# Edge-disjoint paths of the unit flow

The exponent of the common multiplier is routed along edge-disjoint
paths. Each path carries its own two-sector label, which can be copied
to all vertices on that path by forwarding it in order.
-/

@[expose] public section

namespace DimensionFlow

open Finset

variable {V E : Type} [DecidableEq V] [DecidableEq E] {H : E → V × V}

/-- A directed walk without repeated edges, specified together with
the exact set of edges that it uses. -/
inductive Strand (H : E → V × V) : V → V → Finset E → Prop
  | nil (s : V) : Strand H s s ∅
  | step (e : E) {v : V} {T : Finset E} (he : e ∉ T) (h : Strand H (H e).2 v T) :
      Strand H (H e).1 v (insert e T)

variable {s t : V} {S T : Finset E} {k : ℕ}

theorem Strand.demand_sum (h : Strand H s t S) (v : V) :
    ∑ e ∈ S, demand (H e) v = demand (s, t) v := by
  induction h with
  | nil => simp [demand]
  | step e he _ ih =>
    rw [sum_insert he, ih]
    simp only [demand]
    abel

private theorem extract {u : V} (s t : V) (T : Finset E)
    (h : ∀ v, ∑ e ∈ T, demand (H e) v = demand (s, t) v + k * demand (u, t) v)
    : ∃ S ⊆ T, Strand H s t S := by
  induction T using Finset.strongInductionOn generalizing s with
  | _ T ih =>
    by_cases he : s = t
    · subst s
      exact ⟨∅, empty_subset _, .nil _⟩
    have hpos : 0 < ∑ e ∈ T, demand (H e) s := by
      rw [h]
      simp only [demand, ite_true, ite_eq_right (Ne.symm he)]
      split <;> omega
    obtain ⟨e, heT, hepos⟩ : ∃ e ∈ T, 0 < demand (H e) s := by
      by_contra! h
      exact hpos.not_ge (sum_nonpos h)
    have hu : (H e).1 = s := by
      by_contra hne
      simp only [demand, ite_eq_right hne] at hepos
      split at hepos <;> omega
    have h' (v : V) : ∑ i ∈ T.erase e, demand (H i) v =
        demand ((H e).2, t) v + k * demand (u, t) v := by
      rw [sum_erase_eq_sub (f := fun i ↦ demand (H i) v) heT, h]
      simp only [demand, hu]
      abel
    obtain ⟨U, hU, hpath⟩ := ih _ (erase_ssubset heT) _ h'
    rw [← hu]
    exact ⟨insert e U, insert_subset heT (hU.trans (erase_subset _ _)),
      .step e (fun heU ↦ notMem_erase e T (hU heU)) hpath⟩

/-- Numbered paths with no shared edges and no unused edge in the
specified set. -/
structure Strands (H : E → V × V) (s t : V) (T : Finset E) (k : ℕ) where
  path : Fin k → Finset E
  follows (i) : Strand H s t (path i)
  cover : ∀ e, e ∈ T ↔ ∃ i, e ∈ path i
  unique : ∀ {e i j}, e ∈ path i → e ∈ path j → i = j

theorem UnitFlow.strands (h : UnitFlow H T (fun v ↦ k * demand (s, t) v)) :
    Nonempty (Strands H s t T k) := by
  induction k generalizing T with
  | zero =>
    have hT : T = ∅ := h.minimal T (Subset.rfl) fun v ↦ by rw [← h.balance]; simp
    subst T
    exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, fun {_ i} ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨U, hU, hpath⟩ := extract (H := H) (k := k) (u := s) s t T
      (fun v ↦ by rw [← h.balance, Nat.cast_succ, add_mul, one_mul, add_comm])
    have h' : UnitFlow H (T \ U) (fun v ↦ k * demand (s, t) v) := by
      refine ⟨?_, fun W hw ↦ h.minimal W (hw.trans sdiff_subset)⟩
      intro v
      rw [sum_sdiff_eq_sub hU, ← h.balance, hpath.demand_sum, Nat.cast_succ, add_mul, one_mul]
      abel
    obtain ⟨r⟩ := ih h'
    refine ⟨Fin.cons U r.path, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hpath
      | succ j => simpa using r.follows j
    · intro e
      rw [Fin.exists_fin_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← r.cover, mem_sdiff]
      exact ⟨fun h ↦ or_iff_not_imp_left.mpr fun hu ↦ ⟨h, hu⟩, fun h ↦
        h.elim (@hU e) And.left⟩
    intro e i j
    have hj (i : Fin k) (he : e ∈ r.path i) : e ∉ U :=
      (mem_sdiff.mp ((r.cover e).mpr ⟨i, he⟩)).2
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_inj]
    · exact fun _ _ ↦ trivial
    · exact fun hu hi ↦ (hj _ hi hu).elim
    · exact fun hi hu ↦ (hj _ hi hu).elim
    exact fun hi hj' ↦ r.unique hi hj'

theorem UnitFlow.strands_single (h : UnitFlow H T (excess (Pi.single s k) (Pi.single t k))) :
    Nonempty (Strands H s t T k) := by
  apply UnitFlow.strands
  convert h using 1
  funext v
  simp only [excess, demand, Pi.single_apply, eq_comm (a := s), eq_comm (a := t)]
  split_ifs <;> simp

namespace Strands

omit [DecidableEq V]

variable (P : Strands H s t T k)

/-- The unique path responsible for the label on an active edge. -/
noncomputable def owner (e : T) : Fin k := ((P.cover e.val).mp e.property).choose

theorem mem_owner (e : T) : e.val ∈ P.path (P.owner e) :=
  ((P.cover e.val).mp e.property).choose_spec

theorem owner_eq {e : T} {i : Fin k} (he : e.val ∈ P.path i) : P.owner e = i :=
  P.unique (P.mem_owner e) he

theorem subset (i : Fin k) : P.path i ⊆ T :=
  fun e he ↦ (P.cover e).mpr ⟨i, he⟩

end Strands

end DimensionFlow
