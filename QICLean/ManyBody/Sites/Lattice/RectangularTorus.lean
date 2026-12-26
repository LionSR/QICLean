/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.TorusBox
public import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Rectangular discrete tori

Use nearest-neighbor steps along one axis at a time. A period of one
collapses the corresponding direction. Connectivity and the polynomial
growth constants are uniform over all positive periods.
-/

@[expose] public section

open Finset SimpleGraph

namespace ManyBody

variable {d : ℕ}

/-- The nearest-neighbor graph of a rectangular product of discrete circles. -/
def rectangularTorusGraph (L : Fin d → ℕ) : SimpleGraph (∀ i, ZMod (L i)) :=
  circulantGraph (Set.range fun j ↦ Pi.single j 1)

namespace rectangularTorusGraph

variable {L : Fin d → ℕ}

private theorem reachable_axis (x : ∀ i, ZMod (L i)) (j : Fin d) (n : ℕ) :
    (rectangularTorusGraph L).Reachable x (x + n • Pi.single j 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc]
    refine ih.trans ?_
    generalize x + n • Pi.single j 1 = y
    by_cases h : y = y + Pi.single j 1
    · rw [← h]
    · apply Adj.reachable
      rw [rectangularTorusGraph, circulantGraph_adj]
      exact ⟨h, Or.inr ⟨j, by rw [add_sub_cancel_left]⟩⟩

/-- Each edge moves every circular coordinate by at most one. -/
theorem adj_isNear (j : Fin d) {x y : ∀ i, ZMod (L i)}
    (hxy : (rectangularTorusGraph L).Adj x y) : IsNear 1 (y j - x j) := by
  have hunit (i : Fin d) :
      IsNear 1 ((Pi.single i 1 : ∀ i, ZMod (L i)) j) := by
    rcases eq_or_ne i j with rfl | hi
    · simpa using (isNear_one (L := L i))
    · simp [Pi.single_eq_of_ne hi.symm, IsNear]
  rw [rectangularTorusGraph, circulantGraph_adj] at hxy
  obtain ⟨-, ⟨i, hi⟩ | ⟨i, hi⟩⟩ := hxy
  · rw [← isNear_neg, neg_sub, ← Pi.sub_apply, ← hi]
    exact hunit i
  · rw [← Pi.sub_apply, ← hi]
    exact hunit i

variable [∀ i, NeZero (L i)]

/-- Axis steps generate all translations of the torus. -/
theorem connected (L : Fin d → ℕ) [∀ i, NeZero (L i)] :
    (rectangularTorusGraph L).Connected := by
  refine ⟨fun x y ↦ ?_⟩
  let a := fun j ↦ (y j - x j).val
  have hr (s : Finset (Fin d)) :
      (rectangularTorusGraph L).Reachable x (x + ∑ j ∈ s, a j • Pi.single j 1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [sum_insert hj, add_comm (a j • Pi.single j 1), ← add_assoc]
      exact ih.trans (reachable_axis _ _ _)
  have he : (∑ j, a j • Pi.single j 1 : ∀ i, ZMod (L i)) = y - x := by
    funext j
    change Pi.evalAddMonoidHom (fun i ↦ ZMod (L i)) j
      (∑ i, a i • Pi.single i 1) = _
    rw [map_sum, sum_eq_single j]
    · change (a j • (Pi.single j 1 : ∀ i, ZMod (L i))) j = y j - x j
      rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one]
      exact ZMod.natCast_zmod_val _
    · intro i _ hij
      simp [Pi.evalAddMonoidHom, Pi.single_eq_of_ne hij.symm]
    · simp
  simpa only [he, add_sub_cancel] using hr univ

/-- The number of points in a graph ball is at most the size of the
corresponding cube in the covering lattice. -/
theorem card_graphBall_le (x : ∀ i, ZMod (L i)) (r : ℕ) :
    (graphBall (rectangularTorusGraph L) x r).card ≤ (2 * r + 1) ^ d := by
  calc
    _ ≤ (Fintype.piFinset fun j ↦
        univ.filter fun b : ZMod (L j) ↦ IsNear r (b - x j)).card := by
      refine card_le_card fun y hy ↦ ?_
      rw [mem_graphBall] at hy
      simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
      intro j
      have h := SimpleGraph.natAbs_valMinAbs_sub_le_edist (Nat.zero_lt_one)
        (fun z : ∀ i, ZMod (L i) ↦ z j) (fun _ _ h ↦ adj_isNear j h) x y
      simp only [Nat.cast_one, one_mul] at h
      exact Nat.cast_le.mp (h.trans hy)
    _ ≤ ∏ _j : Fin d, (2 * r + 1) := by
      rw [Fintype.card_piFinset]
      exact prod_le_prod fun j _ ↦ card_isNear_le r (x j)
    _ = _ := by simp

/-- Uniform polynomial sphere growth in any fixed dimension. -/
theorem card_sphere_le (x : ∀ i, ZMod (L i)) (r : ℕ) :
    ((univ.filter fun y ↦ (rectangularTorusGraph L).edist x y = r).card : ℝ) ≤
      2 ^ d * ((r : ℝ) + 1) ^ d := by
  have h : (univ.filter fun y ↦ (rectangularTorusGraph L).edist x y = r).card ≤
      (2 * r + 1) ^ d := (card_le_card fun y hy ↦
        mem_graphBall.mpr (mem_filter.mp hy).2.le).trans (card_graphBall_le x r)
  rw [← mul_pow]
  exact_mod_cast h.trans (Nat.pow_le_pow_left (by omega : 2 * r + 1 ≤ 2 * (r + 1)) d)

end rectangularTorusGraph

end ManyBody
