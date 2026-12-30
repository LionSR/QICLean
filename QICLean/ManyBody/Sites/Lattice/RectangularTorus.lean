/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.TorusBox
public import QICLean.ManyBody.Sites.Lattice.CirculantGrowth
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

private theorem axis_jumpSum (z : Fin d → ℤ) (j : Fin d) :
    jumpSum (fun i : Fin d ↦ (Pi.single i 1 : ∀ i, ZMod (L i))) z j = z j := by
  change Pi.evalAddMonoidHom (fun i ↦ ZMod (L i)) j (∑ i, z i • Pi.single i 1) = _
  rw [map_sum, sum_eq_single j]
  · change (z j • (Pi.single j 1 : ∀ i, ZMod (L i))) j = _
    rw [Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul, mul_one]
  · intro i _ hij
    simp [Pi.evalAddMonoidHom, Pi.single_eq_of_ne hij.symm]
  · simp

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

/-- **Exact distance on the product of cycles.** The coordinates
can be minimized independently, including periods one and two. -/
theorem edist (x y : ∀ i, ZMod (L i)) :
    (rectangularTorusGraph L).edist x y =
      ↑(∑ i, (y i - x i).valMinAbs.natAbs) := by
  let g := fun i : Fin d ↦ (Pi.single i 1 : ∀ i, ZMod (L i))
  let z := fun i ↦ (y i - x i).valMinAbs
  have he : x + jumpSum g z = y := by
    ext i
    rw [Pi.add_apply, axis_jumpSum, ZMod.coe_valMinAbs, add_sub_cancel]
  have hu := edist_add_jumpSum_le g x z
  rw [he] at hu
  refine le_antisymm hu ?_
  obtain ⟨w, hw, hy⟩ := exists_jumpSum_of_edist_ne_top g
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hu)
  refine le_trans ?_ hw.le
  apply Nat.cast_le.mpr
  refine sum_le_sum fun i _ ↦ ZMod.natAbs_min_of_le_div_two (L i) _ _ ?_
    (ZMod.natAbs_valMinAbs_le _)
  rw [ZMod.coe_valMinAbs, hy, Pi.add_apply, axis_jumpSum, add_sub_cancel_left]

/-- Axis steps generate all translations of the torus. -/
theorem connected (L : Fin d → ℕ) [∀ i, NeZero (L i)] :
    (rectangularTorusGraph L).Connected := by
  refine ⟨fun x y ↦ reachable_of_edist_ne_top ?_⟩
  rw [edist]
  exact ENat.natCast_ne_top _

/-- The exact infinite lattice count bounds every rectangular torus. -/
theorem card_graphBall_le_delannoy (x : ∀ i, ZMod (L i)) (r : ℕ) :
    (graphBall (rectangularTorusGraph L) x r).card ≤ Nat.delannoy d r :=
  card_graphBall_circulant_le (fun i ↦ Pi.single i 1) x r

/-- With no wraparound the Delannoy bound is attained. -/
theorem card_graphBall_eq_delannoy (x : ∀ i, ZMod (L i)) {r : ℕ}
    (h : ∀ i, 2 * r < L i) :
    (graphBall (rectangularTorusGraph L) x r).card = Nat.delannoy d r := by
  let f (z : Fin d → ℤ) := fun i ↦ x i + (z i : ZMod (L i))
  have hinv (z : Fin d → ℤ) (hz : z ∈ IntegerLattice.ball d r) (i : Fin d) :
      (f z i - x i).valMinAbs = z i := by
    have hi : (z i).natAbs ≤ r :=
      (single_le_sum (f := fun j ↦ (z j).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ i)).trans (IntegerLattice.mem_ball.mp hz)
    rw [ZMod.valMinAbs_spec, show f z i - x i = (z i : ZMod (L i)) by
      unfold f; rw [add_sub_cancel_left], Set.mem_Ioc]
    have := h i
    exact ⟨rfl, by omega, by omega⟩
  refine le_antisymm (card_graphBall_le_delannoy x r) ?_
  rw [← IntegerLattice.card_ball]
  refine card_le_card_of_injOn f (fun z hz ↦ ?_) (fun u hu v hv he ↦ funext fun i ↦ ?_)
  · rw [Finset.mem_coe, mem_graphBall, edist, Nat.cast_le]
    simp only [hinv z hz]
    exact IntegerLattice.mem_ball.mp hz
  · rw [← hinv u hu i, he, hinv v hv i]

/-- The enclosing cube gives the simpler bound `(2 r + 1)^d`. -/
theorem card_graphBall_le (x : ∀ i, ZMod (L i)) (r : ℕ) :
    (graphBall (rectangularTorusGraph L) x r).card ≤ (2 * r + 1) ^ d :=
  (card_graphBall_le_delannoy x r).trans (IntegerLattice.delannoy_le_pow d r)

/-- The sphere count is bounded by that of the covering lattice. -/
theorem card_sphere_le_lattice (x : ∀ i, ZMod (L i)) (r : ℕ) :
    (univ.filter fun y ↦ (rectangularTorusGraph L).edist x y = r).card ≤
      (IntegerLattice.sphere d r).card :=
  card_sphere_circulant_le (fun i ↦ Pi.single i 1) x r

/-- One fewer power of radius, with a dimension-linear prefactor. -/
theorem card_sphere_le_sharp (x : ∀ i, ZMod (L i)) (r : ℕ) :
    ((univ.filter fun y ↦ (rectangularTorusGraph L).edist x y = r).card : ℝ) ≤
      max 1 (2 * (d : ℝ)) * ((r : ℝ) + 1) ^ (d - 1) := by
  exact_mod_cast (card_sphere_le_lattice x r).trans (IntegerLattice.card_sphere_le_add_one d r)

/-- Uniform polynomial sphere growth in any fixed dimension. -/
theorem card_sphere_le (x : ∀ i, ZMod (L i)) (r : ℕ) :
    ((univ.filter fun y ↦ (rectangularTorusGraph L).edist x y = r).card : ℝ) ≤
      2 ^ d * ((r : ℝ) + 1) ^ d := by
  have h : (univ.filter fun y ↦ (rectangularTorusGraph L).edist x y = r).card ≤
      (2 * r + 1) ^ d := (card_le_card fun _ hy ↦
        mem_graphBall.mpr (mem_filter.mp hy).2.le).trans (card_graphBall_le x r)
  rw [← mul_pow]
  exact_mod_cast h.trans (Nat.pow_le_pow_left (by omega : 2 * r + 1 ≤ 2 * (r + 1)) d)

end rectangularTorusGraph

end ManyBody
