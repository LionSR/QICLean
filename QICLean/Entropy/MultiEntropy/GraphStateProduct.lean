/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.GraphStateReplica
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Replica contractions on disjoint graphs

The state of a disjoint union is the tensor product of its factors. Contractions multiply,
so that positive real contractions give additive multi-entropies.
-/

@[expose] public section

open Finset Matrix

namespace MultiEntropy

variable {l r m : ℕ} (G : SimpleGraph (Fin l)) (H : SimpleGraph (Fin r))

/-- The disjoint union on consecutive qubits. -/
def joinGraphs : SimpleGraph (Fin (l + r)) :=
  SimpleGraph.comap finSumFinEquiv.symm (G ⊕g H)

variable [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (joinGraphs G H).Adj]

theorem graphState_joinGraphs (x : Fin (l + r) → ZMod 2) :
    graphState (joinGraphs G H) x =
      graphState G (x ∘ Fin.castAdd r) * graphState H (x ∘ Fin.natAdd l) := by
  have he (f : Fin (l + r) → ZMod 2) :
      ∑ i, f i = ∑ i : Fin l, f (finSumFinEquiv (.inl i)) +
        ∑ j : Fin r, f (finSumFinEquiv (.inr j)) := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have hp : graphPhase (joinGraphs G H) x =
      graphPhase G (x ∘ Fin.castAdd r) + graphPhase H (x ∘ Fin.natAdd l) := by
    have hc (i j : Fin l) : Fin.castAdd r i < Fin.castAdd r j ↔ i < j := Iff.rfl
    simp only [graphPhase, he, joinGraphs, SimpleGraph.comap_adj, Equiv.symm_apply_apply,
      SimpleGraph.sum_adj]
    simp [hc]
  simp only [graphState, hp, Fintype.card_fin, pow_add, bitSign_add]
  ring

/-- Replicas of disjoint graphs can be summed independently. -/
theorem replicaContraction_joinGraphs (n : ℕ) [NeZero n] (p : Fin (l + r) → Fin (m + 1)) :
    replicaContraction n (graphState (joinGraphs G H)) p =
      replicaContraction n (graphState G) (p ∘ Fin.castAdd r) *
        replicaContraction n (graphState H) (p ∘ Fin.natAdd l) := by
  let R := Fin m → ZMod n
  let e : (R → Fin (l + r) → ZMod 2) ≃ (R → Fin l → ZMod 2) × (R → Fin r → ZMod 2) :=
    (Equiv.piCongrRight (fun _ : R ↦
      (finSumFinEquiv.symm.arrowCongr (Equiv.refl (ZMod 2))).trans
        (Equiv.sumArrowEquivProdArrow _ _ _))).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  unfold replicaContraction
  rw [sum_mul_sum, ← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun ρ _ ↦ ?_
  simp only [graphState_joinGraphs, star_mul']
  rw [mul_mul_mul_comm]
  rfl

/-- Additivity for positive real replica contractions. -/
theorem multiEntropy_joinGraphs (n : ℕ) [NeZero n] (p : Fin (l + r) → Fin (m + 1))
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hG : replicaContraction n (graphState G) (p ∘ Fin.castAdd r) = u)
    (hH : replicaContraction n (graphState H) (p ∘ Fin.natAdd l) = v) :
    multiEntropy n (graphState (joinGraphs G H)) p =
      multiEntropy n (graphState G) (p ∘ Fin.castAdd r) +
        multiEntropy n (graphState H) (p ∘ Fin.natAdd l) := by
  simp only [multiEntropy, replicaContraction_one_graphState, Complex.one_re,
    one_pow, div_one, replicaContraction_joinGraphs, hG, hH, ← Complex.ofReal_mul,
    Complex.ofReal_re, Real.log_mul hu.ne' hv.ne', mul_add]

end MultiEntropy
