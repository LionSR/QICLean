/-
Copyright (c) 2026 Sirui Lu and TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import QICLean.Init.EmptyIndex
import QICLean.Analysis.Optimization.ProbabilitySimplex
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The convex hull of a compact set is compact in finite dimension

In a finite-dimensional real normed space the convex hull of a compact set is
itself compact.  This is a standard consequence of Carathéodory's convexity
theorem: every point of the convex hull is a convex combination of at most
`finrank ℝ E + 1` points of the set. For each `n` the convex combinations of `n` points
form a compact set, the image of the product of the standard simplex of weights and the
families of `n` points under the continuous map `(w, g) ↦ ∑ i, w i • g i`. The convex hull
is the union of these sets over `n ≤ finrank ℝ E + 1`.

This is a general convex-geometry foundation lemma.  It underlies the
compactness of the set of states of bounded Schmidt number, used in Wolf's
Chapter 3 study of finite-dimensional quantum channels.
-/

@[expose] public section

open Set FiniteDimensional Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The convex hull of a compact set is compact** in a finite-dimensional real
normed space.

Every point of `convexHull ℝ s` is, by Carathéodory's theorem, a convex
combination of at most `finrank ℝ E + 1` points of `s`, and for each `n` the convex
combinations of `n` points of `s` form a compact set. -/
theorem IsCompact.convexHull {s : Set E} (hs : IsCompact s) :
    IsCompact (_root_.convexHull ℝ s) := by
  -- The convex combinations of `n` points of `s`.
  let K (n : ℕ) : Set E := (fun p : (Fin n → ℝ) × (Fin n → E) ↦ ∑ i, p.1 i • p.2 i) ''
    (probabilitySimplex (Fin n) ×ˢ univ.pi fun _ ↦ s)
  have hK (n : ℕ) : IsCompact (K n) :=
    (isCompact_probabilitySimplex.prod (isCompact_univ_pi fun _ ↦ hs)).image (by fun_prop)
  suffices h : _root_.convexHull ℝ s = ⋃ n ∈ Finset.range (finrank ℝ E + 2), K n from
    h ▸ Finset.isCompact_biUnion _ fun n _ ↦ hK n
  refine subset_antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun n _ ↦ ?_)
  · obtain ⟨ι, _, z, w, hzs, hz, hw, hw1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card ι ≤ finrank ℝ E + 1 :=
      hz.card_le_finrank_succ.trans (by gcongr; exact Submodule.finrank_le _)
    let e := (Fintype.equivFin ι).symm
    refine mem_iUnion₂.mpr ⟨Fintype.card ι, Finset.mem_range.mpr (by omega), (w ∘ e, z ∘ e),
      ⟨⟨fun i ↦ (hw _).le, (e.sum_comp w).trans hw1⟩, fun i _ ↦ hzs ⟨_, rfl⟩⟩,
      e.sum_comp fun i ↦ w i • z i⟩
  · rintro _ ⟨⟨w, g⟩, ⟨hw, hg⟩, rfl⟩
    exact mem_convexHull_of_exists_fintype w g hw.1 hw.2 (fun i ↦ hg i (mem_univ i)) rfl
