/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.DimensionFlow.UnitFlow
public import QICLean.Algebra.DimensionFlow.Feedback
public import Mathlib.Data.Fintype.Pi
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Matching direct summands through a unit flow

A pairing of unit slots acts on wires with any common alphabet. The
same pairing transports the name of a direct summand of that alphabet.
Every assignment to the external inputs induces exactly one assignment
of summands on the internal wires, since discrepancies would form a
nonempty balanced subcollection of active edges.
-/

@[expose] public section

noncomputable section
namespace DimensionFlow

open Finset

variable {V E I : Type} {a b : V → ℕ} {H : E → V × V} {T : Finset E}

/-- A common alphabet at all unit slots, grouped by vertex. -/
abbrev Local (a : V → ℕ) (C : Type) := (v : V) → Fin (a v) → C

/-- Regroup the external and edge slots by the endpoint `f`. -/
def slots (f : I → V) (a : V → ℕ) (C : Type) [PartialOrder C] :
    Local a C × (I → C) ≃o ((v : V) → Fin (a v) ⊕ Fibre f v → C) where
  toFun x v := Sum.elim (x.1 v) (fun i ↦ x.2 i.val)
  invFun y := (fun v j ↦ y v (.inl j), fun i ↦ y (f i) (.inr ⟨i, rfl⟩))
  left_inv _ := rfl
  right_inv y := by
    funext v j
    rcases j with i | ⟨i, rfl⟩ <;> rfl
  map_rel_iff' := by
    intro x y
    constructor
    · exact fun h ↦ ⟨fun v i ↦ h v (.inl i), fun i ↦ h (f i) (.inr ⟨i, rfl⟩)⟩
    rintro ⟨h, k⟩ v (i | i)
    · exact h v i
    exact k i.val

namespace Pairing

variable (r : Pairing H T a b) (C : Type) [PartialOrder C]

/-- Apply the local matchings between slots without moving any letter
between vertices. -/
def matchAt : ((v : V) → Fin (a v) ⊕ Fibre (head H T) v → C) ≃o
    ((v : V) → Fin (b v) ⊕ Fibre (tail H T) v → C) where
  toFun x v j := x v ((r v).symm j)
  invFun y v i := y v (r v i)
  left_inv x := by funext v i; simp
  right_inv y := by funext v j; simp
  map_rel_iff' := by
    intro x y
    exact ⟨fun h v i ↦ by simpa using h v (r v i), fun h v j ↦ h v _⟩

/-- The joint relabelling on all external and active slots. -/
def permute : Local a C × (T → C) ≃o Local b C × (T → C) :=
  (slots (head H T) a C).trans ((r.matchAt C).trans (slots (tail H T) b C).symm)

/-- Reverse all local pairings. -/
def reverse : Pairing (fun e ↦ (H e).swap) T b a := fun v ↦ (r v).symm

theorem permute_reverse : r.reverse.permute C = (r.permute C).symm := rfl

variable {C}

theorem permute_eq {x : Local a C × (T → C)} {y : Local b C × (T → C)} :
    r.permute C x = y ↔ ∀ v i,
      slots (head H T) a C x v i = slots (tail H T) b C y v (r v i) := by
  rw [permute, OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.symm_apply_eq]
  constructor
  · intro h v i
    have hi := congrFun (congrFun h v) (r v i)
    simpa [matchAt] using hi
  intro h
  funext v j
  simpa [matchAt] using h v ((r v).symm j)

/-- Applying a function to each letter commutes with the slot permutation.
In particular, summand labels can be transported separately. -/
theorem permute_map {D : Type} [PartialOrder D] (f : C → D) (x : Local a C × (T → C)) :
    r.permute D (fun v i ↦ f (x.1 v i), f ∘ x.2) =
      (fun v i ↦ f ((r.permute C x).1 v i), f ∘ (r.permute C x).2) := by
  have h := (r.permute_eq (x := x)).mp rfl
  apply r.permute_eq.mpr
  intro v i
  have he := congrArg f (h v i)
  cases i <;> cases hi : r v _ <;> simp only [hi] at he ⊢ <;> exact he

variable [DecidableEq V]

private def mismatch (x y : Bool) : ℤ := if x = y then 0 else 1

private theorem mismatch_le {x : Local a Bool} {y y' : Local b Bool} {z w : T → Bool}
    (h : r.permute Bool (x, z) = (y, z)) (h' : r.permute Bool (x, w) = (y', w)) (v : V) :
    (∑ i : Fibre (tail H T) v, mismatch (z i.val) (w i.val)) ≤
      ∑ i : Fibre (head H T) v, mismatch (z i.val) (w i.val) := by
  have he := Equiv.sum_comp (r v) (fun j ↦ mismatch (slots (tail H T) b Bool (y, z) v j)
    (slots (tail H T) b Bool (y', w) v j))
  simp_rw [← r.permute_eq.mp h v, ← r.permute_eq.mp h' v] at he
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at he
  change (∑ i, mismatch (x v i) (x v i)) + (∑ i : Fibre (head H T) v,
    mismatch (z i.val) (w i.val)) = (∑ i, mismatch (y v i) (y' v i)) +
      ∑ i : Fibre (tail H T) v, mismatch (z i.val) (w i.val) at he
  rw [show (∑ i, mismatch (x v i) (x v i)) = 0 by simp [mismatch], zero_add] at he
  rw [he]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ by unfold mismatch; split <;> decide)

variable [Finite V]

/-- Two internally consistent labellings would yield a balanced set
of disagreement edges. Minimality of the unit flow excludes this. -/
theorem fixed_unique (hu : UnitFlow H T (excess a b)) (x : Local a Bool)
    {z w : T → Bool} (hz : (r.permute Bool (x, z)).2 = z)
    (hw : (r.permute Bool (x, w)).2 = w) : z = w := by
  let U := univ.filter fun i ↦ z i ≠ w i
  have hU : U = ∅ := by
    apply hu.empty_of_nonpos
    intro v
    have he (i : T) :
        (if z i ≠ w i then demand (H i.val) v else 0) =
          (if tail H T i = v then mismatch (z i) (w i) else 0) -
          (if head H T i = v then mismatch (z i) (w i) else 0) := by
      by_cases hi : z i = w i <;> simp [mismatch, hi, demand, head, tail]
    unfold U
    rw [sum_filter]
    simp_rw [he]
    rw [sum_sub_distrib, sum_at (tail H T) v (fun i ↦ mismatch (z i) (w i)),
      sum_at (head H T) v (fun i ↦ mismatch (z i) (w i))]
    exact sub_nonpos.mpr (r.mismatch_le (x := x)
      (Prod.ext rfl hz) (Prod.ext rfl hw) v)
  funext i
  by_contra hi
  have hm : i ∈ U := mem_filter.mpr ⟨mem_univ i, hi⟩
  simp [hU] at hm

omit [Finite V] [DecidableEq V] in
/-- Existence uses monotone iteration from the all-false assignment.
No choice of orientations around an undirected cycle is needed. -/
theorem exists_fixed (x : Local a Bool) : ∃ z, (r.permute Bool (x, z)).2 = z := by
  classical
  obtain ⟨z, hz, _⟩ := Feedback.least_fixed (fun z ↦ (r.permute Bool (x, z)).2)
    (fun u v h ↦ ((r.permute Bool).monotone (show (x, u) ≤ (x, v) from ⟨le_rfl, h⟩)).2) ⊥ bot_le
      (fun _ _ ↦ bot_le)
  exact ⟨z, hz⟩

end Pairing

variable {A B Z C : Type} [PartialOrder A] [PartialOrder B] [PartialOrder Z] [PartialOrder C]

/-- Read the external and internal summand names, ignoring all extra
ordered registers. -/
def tags (σ : C → Bool) (x : (A × Local a C) × (Z × (T → C))) :
    Local a Bool × (T → Bool) :=
  (fun v i ↦ σ (x.1.2 v i), σ ∘ x.2.2)

/-- An order isomorphism obeys the slot pairing at the level of summands.
The maps inside a summand may change both the letters and the other registers. -/
def Tracks (r : Pairing H T a b) (σ : C → Bool)
    (e : (A × Local a C) × (Z × (T → C)) ≃o (B × Local b C) × (Z × (T → C))) : Prop :=
  ∀ x, r.permute Bool (tags σ x) = tags σ (e x)

namespace Tracks

variable {r : Pairing H T a b} {σ : C → Bool}
  {e : (A × Local a C) × (Z × (T → C)) ≃o (B × Local b C) × (Z × (T → C))}

theorem reverse (he : Tracks r σ e) : Tracks r.reverse σ e.symm := by
  intro y
  rw [Pairing.permute_reverse, OrderIso.symm_apply_eq, he _, OrderIso.apply_symm_apply]

variable [Finite V] [DecidableEq V] [OrderBot Z]

/-- Solve the finite feedback problem first on the summands. The least
letter in each selected summand and the least element of the extra
registers give a common starting point for the full fixed point problem. -/
theorem anchored (he : Tracks r σ e) (hu : UnitFlow H T (excess a b))
    (low : Bool → C) (ht : ∀ i, σ (low i) = i) (hl : ∀ c, low (σ c) ≤ c) :
    Feedback.Anchored e := by
  intro x
  let u : Local a Bool := fun v j ↦ σ (x.2 v j)
  obtain ⟨s, hs⟩ := r.exists_fixed u
  let z : Z × (T → C) := (⊥, low ∘ s)
  have small (w : Z × (T → C)) (h : σ ∘ w.2 = s) : z ≤ w := by
    refine ⟨bot_le, fun i ↦ ?_⟩
    change low (s i) ≤ w.2 i
    rw [← h]
    exact hl _
  have action (w : Z × (T → C)) :
      (r.permute Bool (u, σ ∘ w.2)).2 = σ ∘ (e (x, w)).2.2 :=
    congrArg Prod.snd (he (x, w))
  refine ⟨z, small _ ?_, fun w hw ↦ small _ ?_⟩
  · rw [← action]
    have hz : σ ∘ z.2 = s := funext fun i ↦ ht _
    rwa [hz]
  refine r.fixed_unique hu u ?_ hs
  rw [action, hw]

/-- A unit flow with reversible local maps preserving the matching of
summands induces a permutation after closing the internal wires. -/
theorem permutation [Finite A] [Finite B] [Finite Z] [Finite C]
    (he : Tracks r σ e) (hu : UnitFlow H T (excess a b))
    (low : Bool → C) (ht : ∀ i, σ (low i) = i) (hl : ∀ c, low (σ c) ≤ c) :
    ∃ f : A × Local a C ≃ B × Local b C, ∀ x y, (∃ z, e (x, z) = (y, z)) ↔ f x = y := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite C
  exact Feedback.permutation e (he.anchored hu low ht hl)
    (he.reverse.anchored hu.reverse low ht hl)

end Tracks

end DimensionFlow
