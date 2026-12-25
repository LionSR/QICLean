/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import QICLean.Init.EmptyIndex
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.Basic

/-!
# The probability simplex in real coordinates

The probability vectors on a finite index type, as a subset of the real coordinate space, form
a compact convex set in the unit cube that contains every coordinate vertex. This is the set of
weights of Mathlib's `StdSimplex ℝ ι`; minimax and enclosing-radius arguments need it as a set of
functions, with the topology and the linear structure of `ι → ℝ`.
-/

@[expose] public section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The probability vectors on a finite index type: nonnegative real coordinates of total one. -/
def probabilitySimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- A point mass is a probability vector. -/
theorem single_mem_probabilitySimplex [DecidableEq ι] (i : ι) :
    Pi.single i 1 ∈ probabilitySimplex ι :=
  ⟨fun j ↦ by by_cases h : j = i <;> simp [h], by simp⟩

/-- The coordinates of a probability vector are at most one. -/
theorem le_one_of_mem_probabilitySimplex {p : ι → ℝ} (hp : p ∈ probabilitySimplex ι) (i : ι) :
    p i ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ _)

/-- The probability simplex is convex. -/
theorem convex_probabilitySimplex : Convex ℝ (probabilitySimplex ι) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

/-- The probability simplex is compact. -/
theorem isCompact_probabilitySimplex : IsCompact (probabilitySimplex ι) := by
  have heq : probabilitySimplex ι =
      Set.range (fun p : Convexity.StdSimplex ℝ ι ↦ ⇑p.weights) := by
    rw [Convexity.StdSimplex.range_toFun_comp_weights]
    ext p
    simp [probabilitySimplex]
  rw [heq]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous
