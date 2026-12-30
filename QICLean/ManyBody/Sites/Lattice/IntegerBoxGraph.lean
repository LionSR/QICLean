/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.IntegerBox
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import QICLean.ManyBody.Sites.GraphBall

/-!
# Nearest-neighbor graphs of integer boxes

The intrinsic graph distance of a finite box agrees with its ambient
ℓ¹ distance. The graph therefore satisfies the polynomial sphere bound
used for uniform locality, independently of the side lengths.
-/

@[expose] public section

open Finset SimpleGraph

namespace ManyBody

variable {D : ℕ}

/-- The nearest-neighbor graph of a finite integer box with open boundary. -/
def integerBoxGraph (a b : Fin D → ℤ) : SimpleGraph (integerBox a b) where
  Adj x y := l1Dist x.val y.val = 1
  symm := ⟨fun x y h ↦ (l1Dist_comm y.val x.val).trans h⟩
  loopless := ⟨fun x ↦ by simp⟩

namespace integerBoxGraph

variable {a b : Fin D → ℤ}

private theorem edist_le_l1Dist (x y : integerBox a b) :
    (integerBoxGraph a b).edist x y ≤ l1Dist x.val y.val := by
  by_cases h : x = y
  · simp [h]
  -- Use the last edge of a geodesic, cutting off just its destination.
  let A := univ.erase y
  obtain ⟨w, hw, he⟩ := exists_mem_boxBoundary_geodesic
    (A := A) (x := x) (y := y) (by simp [A, h]) (by simp [A])
  obtain ⟨_, z, hz, hwz⟩ := mem_boxBoundary.mp hw
  have hzy : z = y := by simpa [A] using hz
  subst z
  rw [hwz] at he
  have hadj : (integerBoxGraph a b).Adj w y := hwz
  refine SimpleGraph.edist_triangle.trans (add_le_add (edist_le_l1Dist x w)
    (edist_eq_one_iff_adj.mpr hadj).le |>.trans ?_)
  rw [← he, Nat.cast_add, Nat.cast_one]
termination_by l1Dist x.val y.val
decreasing_by omega

private theorem l1Dist_le_length {x y : integerBox a b}
    (w : (integerBoxGraph a b).Walk x y) : l1Dist x.val y.val ≤ w.length := by
  induction w with
  | nil => simp
  | @cons u v z h p ih =>
    have he : l1Dist u.val v.val = 1 := h
    simpa [he, add_comm] using (l1Dist_triangle u.val v.val z.val).trans
      (add_le_add le_rfl ih)

/-- Graph and ambient distances agree throughout the box. -/
@[simp] theorem edist (x y : integerBox a b) :
    (integerBoxGraph a b).edist x y = l1Dist x.val y.val := by
  refine le_antisymm (edist_le_l1Dist x y) (le_iInf fun w ↦ ?_)
  exact Nat.cast_le.mpr (l1Dist_le_length w)

/-- Every nonempty box is connected. -/
theorem connected (hne : (integerBox a b).Nonempty) : (integerBoxGraph a b).Connected := by
  obtain ⟨x, hx⟩ := hne
  have : Nonempty ↥(integerBox a b) := ⟨⟨x, hx⟩⟩
  refine ⟨fun u v ↦ reachable_of_edist_ne_top ?_⟩
  simp

/-- The Delannoy number is the full lattice ball volume. -/
theorem card_graphBall_le_delannoy (x : integerBox a b) (r : ℕ) :
    (graphBall (integerBoxGraph a b) x r).card ≤ Nat.delannoy D r := by
  refine le_trans (card_le_card fun y hy ↦ ?_) (card_l1Ball_le_delannoy x r)
  exact mem_filter.mpr ⟨mem_univ _, by simpa only [mem_graphBall, edist, Nat.cast_le] using hy⟩

/-- A box sphere embeds in the exact integer sphere. -/
theorem card_sphere_le_lattice (x : integerBox a b) (r : ℕ) :
    (univ.filter fun y ↦ (integerBoxGraph a b).edist x y = r).card ≤
      (IntegerLattice.sphere D r).card := by
  refine card_le_card_of_injOn (fun y ↦ x.val - y.val) ?_
    (fun _ _ _ _ h ↦ Subtype.ext (sub_right_injective h))
  intro y hy
  apply IntegerLattice.mem_sphere.mpr
  exact (show l1Dist x.val y.val = r by simpa only [edist, Nat.cast_inj] using (mem_filter.mp hy).2)

/-- Linear dependence on dimension and one fewer power of the radius. -/
theorem card_sphere_le_sharp (x : integerBox a b) (r : ℕ) :
    ((univ.filter fun y ↦ (integerBoxGraph a b).edist x y = r).card : ℝ) ≤
      max 1 (2 * (D : ℝ)) * ((r : ℝ) + 1) ^ (D - 1) := by
  exact_mod_cast (card_sphere_le_lattice x r).trans (IntegerLattice.card_sphere_le_add_one D r)

/-- Uniform polynomial growth with coefficient and exponent depending only on dimension. -/
theorem card_sphere_le (x : integerBox a b) (d : ℕ) :
    ((univ.filter fun y ↦ (integerBoxGraph a b).edist x y = d).card : ℝ) ≤
      2 ^ D * ((d : ℝ) + 1) ^ D := by
  have h := (card_sphere_le_lattice x d).trans
    (card_le_card (show IntegerLattice.sphere D d ⊆ IntegerLattice.ball D d from filter_subset _ _))
  rw [IntegerLattice.card_ball] at h
  rw [← mul_pow]
  exact_mod_cast h.trans ((IntegerLattice.delannoy_le_pow D d).trans
    (Nat.pow_le_pow_left (by omega : 2 * d + 1 ≤ 2 * (d + 1)) D))

end integerBoxGraph

end ManyBody
