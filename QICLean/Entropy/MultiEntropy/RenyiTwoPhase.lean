/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.GraphStatePolar
public import QICLean.Entropy.MultiEntropy.IsotropicGaussSum
public import QICLean.Entropy.MultiEntropy.ReplicaMobius

/-!
# The phase of the Rényi-2 replica contraction of a graph state

For `n = 2` the copies of the replica contraction of `m + 1` parties are the points `r ∈ F_2^m`, and
the contraction of a graph state is the Gauss sum of the phase
`Q(x) = Σ_r φ(x_r) + φ((Tx)_r)`, where `(Tx)_r(v) = x_{r + e(v)}(v)` and `e(v)` is the shift of the
party of `v` (arXiv:2601.16258, `eq:multientropy-perms`). With the difference `δx = Tx - x`,
`Q(x) = Σ_r φ(δx_r) + x_r · Γ δx_r`. The configurations with `δx = 0` form a subgroup on which `Q`
vanishes.

## Main definitions

* `MultiEntropy.RenyiTwo.adjApply`, `MultiEntropy.RenyiTwo.adjDot` — the adjacency matrix applied
  to a vector, and the bilinear form it defines.
* `MultiEntropy.RenyiTwo.diff` — the difference `δx`.
* `MultiEntropy.RenyiTwo.twoPhase` — the phase `Q`.
* `MultiEntropy.RenyiTwo.diffKer` — the subgroup `δx = 0`.

## Main results

* `MultiEntropy.RenyiTwo.twoPhase_eq` — `Q(x) = Σ_r φ(δx_r) + x_r · Γ δx_r`.
* `MultiEntropy.RenyiTwo.polar_twoPhase` — the polar of `Q`.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace MultiEntropy

namespace RenyiTwo

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (p : V → Fin (m + 1))

/-- The adjacency matrix over `F_2` applied to a vector. -/
def adjApply (b : V → ZMod 2) (u : V) : ZMod 2 := ∑ v, if G.Adj u v then b v else 0

/-- The bilinear form `a · Γ b` of the adjacency matrix. -/
def adjDot (a b : V → ZMod 2) : ZMod 2 := ∑ u, ∑ v, if G.Adj u v then a u * b v else 0

omit [LinearOrder V] in
theorem adjDot_eq (a b : V → ZMod 2) : adjDot G a b = ∑ u, a u * adjApply G b u := by
  simp only [adjDot, adjApply, Finset.mul_sum, mul_ite, mul_zero]

omit [LinearOrder V] in
theorem adjDot_comm (a b : V → ZMod 2) : adjDot G a b = adjDot G b a := by
  simp only [adjDot]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [G.adj_comm u v, mul_comm (a v)]

omit [LinearOrder V] in
theorem adjDot_add_left (a a' b : V → ZMod 2) :
    adjDot G (a + a') b = adjDot G a b + adjDot G a' b := by
  simp only [adjDot, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> ring

omit [LinearOrder V] in
theorem adjDot_add_right (a b b' : V → ZMod 2) :
    adjDot G a (b + b') = adjDot G a b + adjDot G a b' := by
  rw [adjDot_comm, adjDot_add_left, adjDot_comm G b, adjDot_comm G b']

omit [LinearOrder V] in
@[simp] theorem adjDot_zero_right (a : V → ZMod 2) : adjDot G a 0 = 0 := by simp [adjDot]

omit [LinearOrder V] in
@[simp] theorem adjDot_zero_left (b : V → ZMod 2) : adjDot G 0 b = 0 := by simp [adjDot]

omit [LinearOrder V] in
@[simp] theorem adjApply_zero (u : V) : adjApply G 0 u = 0 := by simp [adjApply]

omit [LinearOrder V] in
theorem adjApply_add (b b' : V → ZMod 2) (u : V) :
    adjApply G (b + b') u = adjApply G b u + adjApply G b' u := by
  simp only [adjApply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> ring

@[simp] theorem graphPhase_zero : graphPhase G (0 : V → ZMod 2) = 0 := by simp [graphPhase]

/-- `a · Γ a = 0`: the adjacency matrix is symmetric with zero diagonal. -/
theorem adjDot_self (a : V → ZMod 2) : adjDot G a a = 0 := by
  have h := graphPhase_add G a a
  rw [show a + a = 0 from funext fun v ↦ CharTwo.add_self_eq_zero (a v), graphPhase_zero,
    CharTwo.add_self_eq_zero, zero_add] at h
  exact h.symm

/-- The difference `δx_r(v) = x_{r + e(v)}(v) - x_r(v)`. -/
def diff (x : (Fin m → ZMod 2) → V → ZMod 2) : (Fin m → ZMod 2) → V → ZMod 2 :=
  fun r u ↦ x (r + partyShift 2 (p u)) u - x r u

/-- The difference as an additive map. -/
def diffHom : ((Fin m → ZMod 2) → V → ZMod 2) →+ ((Fin m → ZMod 2) → V → ZMod 2) where
  toFun := diff p
  map_zero' := by funext r u; simp [diff]
  map_add' x y := by funext r u; simp only [diff, Pi.add_apply]; ring

omit [Fintype V] [LinearOrder V] in
theorem diff_add (x y : (Fin m → ZMod 2) → V → ZMod 2) : diff p (x + y) = diff p x + diff p y :=
  (diffHom p).map_add x y

omit [Fintype V] [LinearOrder V] in
theorem diff_sum {ι : Type*} (s : Finset ι) (x : ι → (Fin m → ZMod 2) → V → ZMod 2) :
    diff p (∑ i ∈ s, x i) = ∑ i ∈ s, diff p (x i) :=
  map_sum (diffHom p) x s

/-- The phase of the Rényi-2 replica contraction of the graph state. -/
def twoPhase (x : (Fin m → ZMod 2) → V → ZMod 2) : ZMod 2 :=
  ∑ r, (graphPhase G (x r) + graphPhase G (fun v ↦ x (r + partyShift 2 (p v)) v))

/-- `Q(x) = Σ_r φ(δx_r) + x_r · Γ δx_r`. -/
theorem twoPhase_eq (x : (Fin m → ZMod 2) → V → ZMod 2) :
    twoPhase G p x = ∑ r, (graphPhase G (diff p x r) + adjDot G (x r) (diff p x r)) := by
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h : (fun v ↦ x (r + partyShift 2 (p v)) v) = x r + diff p x r := by
    funext v; simp [diff]
  rw [h, graphPhase_add]
  have e (a b c : ZMod 2) : a + (a + b + c) = b + c := by revert a b c; decide
  exact e _ _ _

/-- **The polar of the phase.** -/
theorem polar_twoPhase (x y : (Fin m → ZMod 2) → V → ZMod 2) :
    BinaryGaussSum.polar (twoPhase G p) x y =
      ∑ r, (adjDot G (diff p x r) (diff p y r) + adjDot G (x r) (diff p y r) +
        adjDot G (y r) (diff p x r)) := by
  simp only [BinaryGaussSum.polar, twoPhase_eq, diff_add, Pi.add_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h := graphPhase_add G (diff p x r) (diff p y r)
  change graphPhase G (diff p x r + diff p y r) = _ + _ + adjDot G _ _ at h
  rw [h, adjDot_add_left, adjDot_add_right, adjDot_add_right]
  ring

theorem polar_twoPhase_add (x y z : (Fin m → ZMod 2) → V → ZMod 2) :
    BinaryGaussSum.polar (twoPhase G p) x (y + z) =
      BinaryGaussSum.polar (twoPhase G p) x y + BinaryGaussSum.polar (twoPhase G p) x z := by
  simp only [polar_twoPhase, diff_add, Pi.add_apply, adjDot_add_left, adjDot_add_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- The configurations with `δx = 0`. -/
def diffKer : AddSubgroup ((Fin m → ZMod 2) → V → ZMod 2) := (diffHom p).ker

omit [Fintype V] [LinearOrder V] in
theorem mem_diffKer {k : (Fin m → ZMod 2) → V → ZMod 2} : k ∈ diffKer p ↔ diff p k = 0 :=
  Iff.rfl

/-- `Q` vanishes on the configurations with `δx = 0`. -/
theorem twoPhase_eq_zero_of_mem {k : (Fin m → ZMod 2) → V → ZMod 2} (hk : k ∈ diffKer p) :
    twoPhase G p k = 0 := by
  rw [twoPhase_eq, (mem_diffKer p).mp hk]
  simp

/-- The polar with a configuration of `δk = 0`. -/
theorem polar_twoPhase_of_mem (x : (Fin m → ZMod 2) → V → ZMod 2)
    {k : (Fin m → ZMod 2) → V → ZMod 2} (hk : k ∈ diffKer p) :
    BinaryGaussSum.polar (twoPhase G p) x k = ∑ u, ∑ r, k r u * adjApply G (diff p x r) u := by
  rw [polar_twoPhase, (mem_diffKer p).mp hk, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [adjDot_eq]

end RenyiTwo

end MultiEntropy
