/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.Replica
public import QICLean.Algebra.Kronecker.PauliString
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The replica contraction of graph states

For a normalized state the contraction with one copy is `1`. For the graph state
`ψ_G(x) = 2^{-N/2} (-1)^{Σ_{uv ∈ E} x_u x_v}` of a finite simple graph on `N` qubits, the replica
contraction is a binary Gauss sum over the assignments of a configuration to every copy.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace MultiEntropy

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
/-- With one copy the replica contraction is the squared norm. -/
theorem replicaContraction_one {m : ℕ} (ψ : (V → β) → ℂ) (p : V → Fin (m + 1)) :
    replicaContraction 1 ψ p = ∑ y, ((‖ψ y‖ ^ 2 : ℝ) : ℂ) := by
  have hs (r : Fin m → ZMod 1) (i : Fin (m + 1)) : r + partyShift 1 i = r := Subsingleton.elim _ _
  simp only [replicaContraction, hs]
  let e : ((Fin m → ZMod 1) → V → β) ≃ (V → β) :=
    Equiv.funUnique (Fin m → ZMod 1) (V → β)
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.prod_unique]
  simp [e, Complex.conj_mul']

variable [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The phase `Σ_{uv ∈ E} x_u x_v` of the graph state, each edge counted once as `u < v`. -/
def graphPhase (x : V → ZMod 2) : ZMod 2 :=
  ∑ u, ∑ v, if u < v ∧ G.Adj u v then x u * x v else 0

/-- **The graph state** `2^{-N/2} (-1)^{Σ_{uv ∈ E} x_u x_v}`. -/
noncomputable def graphState (x : V → ZMod 2) : ℂ :=
  ((√(1 / 2) : ℝ) : ℂ) ^ Fintype.card V * bitSign (graphPhase G x)

omit [DecidableEq V] in
theorem star_graphState (x : V → ZMod 2) : star (graphState G x) = graphState G x := by
  simp [graphState, Complex.conj_ofReal]

omit [DecidableEq V] in
theorem norm_graphState_sq (x : V → ZMod 2) :
    ‖graphState G x‖ ^ 2 = (1 / 2) ^ Fintype.card V := by
  have h : ‖bitSign (graphPhase G x)‖ = 1 := by
    unfold bitSign; split_ifs <;> simp
  rw [graphState, norm_mul, h, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    ← pow_mul, mul_comm, pow_mul, sq_abs, Real.sq_sqrt (by norm_num)]

/-- The graph state is normalized. -/
theorem replicaContraction_one_graphState {m : ℕ} (p : V → Fin (m + 1)) :
    replicaContraction 1 (graphState G) p = 1 := by
  rw [replicaContraction_one]
  simp only [norm_graphState_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    ZMod.card, nsmul_eq_mul]
  push_cast
  rw [← mul_pow]
  norm_num

/-- **The replica contraction of a graph state as a binary Gauss sum.** -/
theorem replicaContraction_graphState {m : ℕ} (n : ℕ) [NeZero n] (p : V → Fin (m + 1)) :
    replicaContraction n (graphState G) p =
      ((1 / 2 : ℂ) ^ (Fintype.card V * n ^ m)) *
        ∑ x : (Fin m → ZMod n) → V → ZMod 2,
          bitSign (∑ r, (graphPhase G (x r) +
            graphPhase G (fun v ↦ x (r + partyShift n (p v)) v))) := by
  rw [replicaContraction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h2 : ((√(1 / 2) : ℝ) : ℂ) ^ Fintype.card V * ((√(1 / 2) : ℝ) : ℂ) ^ Fintype.card V =
      (1 / 2 : ℂ) ^ Fintype.card V := by
    rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [star_graphState]
  simp only [graphState, bitSign_sum, bitSign_add]
  rw [Finset.prod_congr rfl fun r _ ↦ show
      ((√(1 / 2) : ℝ) : ℂ) ^ Fintype.card V * bitSign (graphPhase G (x r)) *
        (((√(1 / 2) : ℝ) : ℂ) ^ Fintype.card V *
          bitSign (graphPhase G fun v ↦ x (r + partyShift n (p v)) v)) =
      (1 / 2 : ℂ) ^ Fintype.card V * (bitSign (graphPhase G (x r)) *
        bitSign (graphPhase G fun v ↦ x (r + partyShift n (p v)) v)) by
    rw [← h2]; ring]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, ← pow_mul]

end MultiEntropy
