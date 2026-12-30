/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.IntegerLattice
public import QICLean.ManyBody.Sites.GraphBall
public import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Tactic.Abel

/-!
# Lifting abelian Cayley graphs to the integer lattice

A graph with `d` signed jumps in an abelian group is controlled by the
ordinary integer lattice in dimension `d`. The image of its ℓ¹ ball is
exactly the graph ball, and each point of a graph sphere has a preimage
on the corresponding lattice sphere. No independence or generation
hypothesis on the jumps is needed.
-/

@[expose] public section

open Finset IntegerLattice

namespace SimpleGraph

variable {A : Type*} [AddCommGroup A] {d : ℕ} (g : Fin d → A)

/-- Apply an integer displacement along the jumps `g`. -/
def jumpSum (z : Fin d → ℤ) : A := ∑ i, z i • g i

theorem jumpSum_add (z w : Fin d → ℤ) : jumpSum g (z + w) = jumpSum g z + jumpSum g w := by
  simp [jumpSum, add_smul, sum_add_distrib]

theorem jumpSum_single (i : Fin d) (s : ℤ) : jumpSum g (Pi.single i s) = s • g i := by
  rw [jumpSum, sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]
  · simp

private theorem edist_add_jump_le (x : A) (i : Fin d) (k : ℕ) :
    (circulantGraph (Set.range g)).edist x (x + k • g i) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ← add_assoc, Nat.cast_succ]
    refine ((circulantGraph (Set.range g)).edist_triangle (v := x + k • g i)).trans
      (add_le_add ih ?_)
    rw [edist_le_one_iff_adj_or_eq, circulantGraph_adj]
    by_cases he : x + k • g i = x + k • g i + g i
    · exact Or.inr he
    exact Or.inl ⟨he, Or.inr ⟨i, by rw [add_sub_cancel_left]⟩⟩

private theorem edist_add_zsmul_jump_le (x : A) (i : Fin d) (k : ℤ) :
    (circulantGraph (Set.range g)).edist x (x + k • g i) ≤ k.natAbs := by
  rcases Int.natAbs_eq k with hk | hk
  · rw [hk, natCast_zsmul, Int.natAbs_natCast]
    exact edist_add_jump_le g x i _
  rw [hk, neg_smul, natCast_zsmul, Int.natAbs_neg, Int.natAbs_natCast, edist_comm]
  simpa using edist_add_jump_le g (x + -(k.natAbs • g i)) i k.natAbs

/-- Each prescribed integer displacement is realized with at most
the sum of its absolute coordinates many edges. -/
theorem edist_add_jumpSum_le (x : A) (z : Fin d → ℤ) :
    (circulantGraph (Set.range g)).edist x (x + jumpSum g z) ≤ length z := by
  suffices h : ∀ s : Finset (Fin d),
      (circulantGraph (Set.range g)).edist x (x + ∑ i ∈ s, z i • g i) ≤
        ↑(∑ i ∈ s, (z i).natAbs) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, add_comm (z i • g i), ← add_assoc, sum_insert hi,
      add_comm (z i).natAbs, Nat.cast_add]
    exact (circulantGraph (Set.range g)).edist_triangle.trans
      (add_le_add ih (edist_add_zsmul_jump_le g _ i _))

private theorem length_jump (i : Fin d) (s : ℤ) :
    length (Pi.single i s : Fin d → ℤ) = s.natAbs := by
  rw [length, sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]; simp
  · simp

private theorem exists_jump_of_adj {x y : A} (h : (circulantGraph (Set.range g)).Adj x y) :
    ∃ z : Fin d → ℤ, length z = 1 ∧ y = x + jumpSum g z := by
  rw [circulantGraph_adj] at h
  rcases h.2 with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨Pi.single i (-1), by rw [length_jump]; decide, by
      rw [jumpSum_single, neg_one_smul, hi]; abel⟩
  exact ⟨Pi.single i 1, by rw [length_jump]; decide, by rw [jumpSum_single, one_smul, hi]; abel⟩

/-- Every walk lifts to a displacement no longer than that walk. -/
theorem exists_jumpSum_of_walk {x y : A} (p : (circulantGraph (Set.range g)).Walk x y) :
    ∃ z : Fin d → ℤ, length z ≤ p.length ∧ y = x + jumpSum g z := by
  induction p with
  | nil => exact ⟨0, by simp, by simp [jumpSum]⟩
  | @cons x y u h p ih =>
    obtain ⟨v, hv, rfl⟩ := exists_jump_of_adj g h
    obtain ⟨w, hw, rfl⟩ := ih
    refine ⟨v + w, (length_add_le _ _).trans ?_, ?_⟩
    · rw [Walk.length_cons, hv, add_comm]; exact Nat.add_le_add_right hw 1
    · rw [jumpSum_add, add_assoc]

/-- The word metric of an abelian group is the quotient ℓ¹ metric. -/
theorem exists_jumpSum_of_edist_ne_top {x y : A}
    (h : (circulantGraph (Set.range g)).edist x y ≠ ⊤) :
    ∃ z : Fin d → ℤ, (↑(length z) : ℕ∞) = (circulantGraph (Set.range g)).edist x y ∧
      y = x + jumpSum g z := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top h
  obtain ⟨z, hz, he⟩ := exists_jumpSum_of_walk g p
  exact ⟨z, le_antisymm ((Nat.cast_le.mpr hz).trans_eq hp) (he.symm ▸
    edist_add_jumpSum_le g x z), he⟩

/-- All sites up to radius `r`, as a finite set even on an infinite graph. -/
theorem mem_image_jumpSum_iff [DecidableEq A] {x y : A} {r : ℕ} :
    y ∈ (IntegerLattice.ball d r).image (fun z ↦ x + jumpSum g z) ↔
      (circulantGraph (Set.range g)).edist x y ≤ r := by
  constructor
  · rintro hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    exact (edist_add_jumpSum_le g x z).trans (Nat.cast_le.mpr (IntegerLattice.mem_ball.mp hz))
  intro hy
  obtain ⟨z, hz, he⟩ := exists_jumpSum_of_edist_ne_top g
    (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hy)
  exact mem_image.mpr ⟨z, IntegerLattice.mem_ball.mpr (Nat.cast_le.mp (hz.le.trans hy)), he.symm⟩

/-- The ball count can only decrease under relations among the jumps. -/
theorem card_graphBall_circulant_le [Fintype A] (x : A) (r : ℕ) :
    (ManyBody.graphBall (circulantGraph (Set.range g)) x r).card ≤ Nat.delannoy d r := by
  classical
  rw [← card_ball]
  refine le_trans ?_ (card_image_le (f := fun z ↦ x + jumpSum g z))
  exact card_le_card fun _ hy ↦ (mem_image_jumpSum_iff g).mpr (ManyBody.mem_graphBall.mp hy)

/-- Even with relations, each point of a sphere has an integer
representative of exactly the same length. -/
theorem card_sphere_circulant_le [Fintype A] (x : A) (r : ℕ) :
    (univ.filter fun y ↦ (circulantGraph (Set.range g)).edist x y = r).card ≤
      (IntegerLattice.sphere d r).card := by
  classical
  refine le_trans ?_ (card_image_le (f := fun z ↦ x + jumpSum g z))
  refine card_le_card fun y hy ↦ ?_
  have h := (mem_filter.mp hy).2
  obtain ⟨z, hz, he⟩ := exists_jumpSum_of_edist_ne_top g
    (h ▸ ENat.natCast_ne_top r : (circulantGraph (Set.range g)).edist x y ≠ ⊤)
  exact mem_image.mpr ⟨z, IntegerLattice.mem_sphere.mpr (Nat.cast_injective (hz.trans h)), he.symm⟩

end SimpleGraph
