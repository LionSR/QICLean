/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.AxesCount
public import QICLean.ManyBody.Sites.GraphBall
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# All admissible supports through one site

The size of this finite family is the exact uniform upper bound on
the number of distinct incident interaction terms with the given
range and arity. It makes no assumption on lattice geometry.
-/

@[expose] public section

open Finset

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {x : V} {Z : Finset V} {r k : ℕ}

/-- All supports of diameter at most `r` and size at most `k` through `x`. -/
noncomputable def supportFamily (G : SimpleGraph V) (x : V) (r k : ℕ) : Finset (Finset V) :=
  ((graphBall G x r).incidentSubsets x k).filter fun Z ↦
    ∀ a ∈ Z, ∀ b ∈ Z, G.edist a b ≤ r

theorem mem_supportFamily :
    Z ∈ supportFamily G x r k ↔ x ∈ Z ∧ Z.card ≤ k ∧ ∀ a ∈ Z, ∀ b ∈ Z, G.edist a b ≤ r := by
  rw [supportFamily, mem_filter, mem_incidentSubsets]
  exact ⟨fun h ↦ ⟨h.1.2.1, h.1.2.2, h.2⟩,
    fun ⟨hx, hk, hr⟩ ↦ ⟨⟨fun b hb ↦ mem_graphBall.mpr (hr x hx b hb), hx, hk⟩, hr⟩⟩

/-- Enlarging either range or arity enlarges the family. -/
theorem supportFamily_mono {r' k' : ℕ} (hr : r ≤ r') (hk : k ≤ k') :
    supportFamily G x r k ⊆ supportFamily G x r' k' := by
  intro Z hZ
  obtain ⟨hx, hl, hd⟩ := mem_supportFamily.mp hZ
  exact mem_supportFamily.mpr ⟨hx, hl.trans hk,
    fun a ha b hb ↦ (hd a ha b hb).trans (Nat.cast_le.mpr hr)⟩

/-- Ball count, sharp for arity two on every graph. -/
theorem card_supportFamily_le_incidentCount (G : SimpleGraph V) (x : V) (r k : ℕ) :
    (supportFamily G x r k).card ≤ (graphBall G x r).card.incidentCount k := by
  rw [← card_incidentSubsets (mem_graphBall.mpr (by simp : G.edist x x ≤ r))]
  exact card_le_card (filter_subset _ _)

/-- Singletons and pairs through `x` are parametrised by the ball itself. -/
theorem card_supportFamily_two (G : SimpleGraph V) (x : V) (r : ℕ) :
    (supportFamily G x r 2).card = (graphBall G x r).card := by
  have hx : x ∈ graphBall G x r := mem_graphBall.mpr (by simp)
  refine le_antisymm ((card_supportFamily_le_incidentCount G x r 2).trans_eq
    (Nat.incidentCount_two (card_pos.mpr ⟨_, hx⟩))) ?_
  refine card_le_card_of_injOn (fun y ↦ {x, y}) ?_ ?_
  · intro y hy
    refine mem_supportFamily.mpr ⟨by simp, card_le_two, ?_⟩
    have hxy := mem_graphBall.mp hy
    have hyx := (G.edist_comm (u := y) (v := x)).trans_le hxy
    simp [hxy, hyx]
  · intro a _ b _ he
    change ({x, a} : Finset V) = {x, b} at he
    have ha : a ∈ ({x, b} : Finset V) := he ▸ (by simp : a ∈ ({x, a} : Finset V))
    have hb : b ∈ ({x, a} : Finset V) := he.symm ▸ (by simp : b ∈ ({x, b} : Finset V))
    simp only [mem_insert, mem_singleton] at ha hb
    grind

/-- A ball of half the range is a clique for the diameter condition. -/
theorem incidentCount_le_card_supportFamily (G : SimpleGraph V) (x : V) (r k : ℕ) :
    (graphBall G x (r / 2)).card.incidentCount k ≤ (supportFamily G x r k).card := by
  rw [← card_incidentSubsets (mem_graphBall.mpr (by simp : G.edist x x ≤ (r / 2 : ℕ)))]
  refine card_le_card fun Z hZ ↦ ?_
  obtain ⟨hs, hx, hk⟩ := mem_incidentSubsets.mp hZ
  refine mem_supportFamily.mpr ⟨hx, hk, fun a ha b hb ↦ ?_⟩
  exact (edist_le_two_mul_of_mem_graphBall (hs ha) (hs hb)).trans
    (by exact_mod_cast (Nat.mul_div_le r 2))

end ManyBody
