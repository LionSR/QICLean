/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.IntegerBoxGraph
public import QICLean.ManyBody.Sites.Lattice.ExteriorSum

/-!
# Exact shells away from an open boundary
-/

@[expose] public section

open Finset

namespace ManyBody.integerBoxGraph

variable {d : ℕ} {a b : Fin d → ℤ}

/-- An interior centre sees the full lattice ball, including the last shell. -/
theorem card_graphBall_eq_delannoy (x : integerBox a b) {r : ℕ}
    (hx : ∀ i, a i ≤ x.val i - r ∧ x.val i + r ≤ b i) :
    (graphBall (integerBoxGraph a b) x r).card = Nat.delannoy d r := by
  refine le_antisymm (card_graphBall_le_delannoy x r) ?_
  rw [← IntegerLattice.card_ball]
  let f := fun y : integerBox a b ↦ x.val - y.val
  apply le_trans _ (card_image_le (f := f))
  apply card_le_card
  intro z hz
  have hz' := IntegerLattice.mem_ball.mp hz
  have hzbox : x.val - z ∈ integerBox a b := by
    refine mem_integerBox.mpr fun i ↦ ?_
    have hi : (z i).natAbs ≤ r := le_trans
      (single_le_sum (f := fun j ↦ (z j).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)) hz'
    have := hx i
    simp only [Pi.sub_apply]
    omega
  refine mem_image.mpr ⟨⟨x.val - z, hzbox⟩, mem_graphBall.mpr ?_, sub_sub_cancel _ _⟩
  rw [edist, Nat.cast_le]
  change IntegerLattice.length (x.val - (x.val - z)) ≤ r
  rwa [sub_sub_cancel]

/-- For any requested number of shells, a finite cube realizes every one of them. -/
theorem exists_full_ball (d R : ℕ) :
    ∃ (a b : Fin d → ℤ) (x : integerBox a b), ∀ r ≤ R,
      (graphBall (integerBoxGraph a b) x r).card = Nat.delannoy d r := by
  refine ⟨fun _ ↦ -(R : ℤ), fun _ ↦ (R : ℤ), ⟨0, mem_integerBox.mpr ?_⟩,
    fun r hr ↦ card_graphBall_eq_delannoy _ ?_⟩
  all_goals intro i; simp only [Pi.zero_apply]; omega

end ManyBody.integerBoxGraph
