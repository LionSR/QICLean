/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.TorusBox

/-!
# The edges of a square lattice on a torus

The qubits of the toric code sit on the edges of the `L × L` square lattice with periodic boundary
conditions. The edge `(x, 0)` joins the vertex `x` to `x + (1, 0)`, and the edge `(x, 1)` joins `x`
to `x + (0, 1)`. The box of radius `r` about `x` consists of the edges `(y, d)` with base point `y`
that differs from `x` by at most `r` in each coordinate. The boxes of radius at least one are the
balls of the graph in which two edges are adjacent when their base points differ by at most one in
each coordinate.

## Main definitions

* `ManyBody.ToricCode.Qubit` — the edges of the lattice.
* `ManyBody.ToricCode.box` — the box of radius `r` about a vertex.
* `ManyBody.ToricCode.edgeGraph` — the graph whose balls are the boxes.

## Main results

* `ManyBody.ToricCode.box_subset_graphBall` — the boxes are balls.
* `ManyBody.ToricCode.card_box_le` — a box of radius `r` has at most `2 (2r + 1)²` edges.
-/

@[expose] public section

namespace ManyBody.ToricCode

/-- The edges of the `L × L` square lattice on a torus: `(x, 0)` joins `x` to `x + (1, 0)`, and
`(x, 1)` joins `x` to `x + (0, 1)`. -/
abbrev Qubit (L : ℕ) : Type := (ZMod L × ZMod L) × Fin 2

variable {L : ℕ} [NeZero L]

/-- **The box** of radius `r` about the vertex `x`: the edges `(y, d)` whose base point `y` differs
from `x` by at most `r` in each coordinate. -/
abbrev box (x : ZMod L × ZMod L) (r : ℕ) : Finset (Qubit L) := torusBox Prod.fst x r

variable (L) in
omit [NeZero L] in
/-- The graph on the edges of the lattice in which two edges are adjacent when their base points
differ by at most one in each coordinate. -/
abbrev edgeGraph : SimpleGraph (Qubit L) := torusBoxGraph Prod.fst

/-- The boxes of positive radius lie in the balls of the graph. -/
theorem box_subset_graphBall (e : Qubit L) {r : ℕ} (hr : 1 ≤ r) :
    box e.1 r ⊆ graphBall (edgeGraph L) e r :=
  torusBox_subset_graphBall Prod.fst_surjective e hr

/-- A box of radius `r` has at most `2 (2r + 1)²` edges. -/
theorem card_box_le (x : ZMod L × ZMod L) (r : ℕ) : (box x r).card ≤ 2 * (2 * r + 1) ^ 2 := by
  have h : box x r = torusBox id x r ×ˢ (Finset.univ : Finset (Fin 2)) := by ext e; simp
  rw [h, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact Nat.mul_le_mul_left 2 (card_torusBox_le Function.injective_id x r)

end ManyBody.ToricCode
