/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.RenyiThree

/-!
# The genuine four-partite multi-entropy of graph states at Rényi index 3

arXiv:2607.06050 finds numerically that for stabilizer states the genuine four-partite
multi-entropy at Rényi index `3` is `GM_3^{(4)}(a) = -(a - 1/9) I_3` (equation `eq:GMn3`), and
states in its Discussions that a counting argument for it is an open question. Here this is proved
for graph states. By the formula of `MultiEntropy.multiEntropy_three_graphState`, every
multi-entropy in the definition of `GM_3^{(4)}` and of `I_{3,3}` is a combination of ranks of cut
matrices, and a cut matrix depends only on which of the four parties share a label. The identity is
then a cancellation among these ranks.

**Scope restriction (graph states):** the source states the identity for stabilizer states. Every
stabilizer state is carried to a graph state by local Clifford unitaries (Van den Nest, Dehaene and
De Moor), and a local unitary applied in the same way to every copy does not change the replica
contraction; this reduction is not formalized. See
`docs/paper-gaps/multi_entropy_graph_states.tex`.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace MultiEntropy

/-- The equality pattern of four labels: each label is replaced by the first index with the same
label. -/
def pattern {α : Type*} [DecidableEq α] (c : Fin 4 → α) : Fin 4 → Fin 4 :=
  ![0, if c 1 = c 0 then 0 else 1,
    if c 2 = c 0 then 0 else if c 2 = c 1 then 1 else 2,
    if c 3 = c 0 then 0 else if c 3 = c 1 then 1 else if c 3 = c 2 then 2 else 3]

theorem pattern_eq_iff (c : Fin 4 → ZMod 3) (i j : Fin 4) :
    pattern c i = pattern c j ↔ c i = c j := by
  revert c i j
  decide

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (p : V → Fin 4)

/-- The cut matrix of an equality pattern of the four parties. -/
def patternCut (d : Fin 4 → Fin 4) : Matrix V V (ZMod 2) :=
  fun u v ↦ if G.Adj u v ∧ d (p u) ≠ d (p v) then 1 else 0

omit [Fintype V] [LinearOrder V] in
theorem cutMatrix_comp {m : ℕ} (f : Fin 4 → Fin (m + 1)) (k : Fin m → ZMod 3) :
    cutMatrix G (fun v ↦ f (p v)) k =
      patternCut G p (pattern fun i ↦ CubeRootFourier.dot k (partyShift 3 (f i))) := by
  ext u v
  simp only [cutMatrix, patternCut, ne_eq, pattern_eq_iff]

omit [Fintype V] [LinearOrder V] in
theorem cutMatrix_id (k : Fin 3 → ZMod 3) :
    cutMatrix G p k = patternCut G p (pattern fun i ↦ CubeRootFourier.dot k (partyShift 3 i)) :=
  cutMatrix_comp G p (fun i ↦ i) k

omit [Fintype V] [LinearOrder V] in
theorem rank_patternCut_zero [Finite V] : (patternCut G p ![0, 0, 0, 0]).rank = 0 := by
  have h : patternCut G p ![0, 0, 0, 0] = 0 := by
    ext u v
    have h0 (i : Fin 4) : (![0, 0, 0, 0] : Fin 4 → Fin 4) i = 0 := by fin_cases i <;> rfl
    simp [patternCut, h0]
  rw [h, Matrix.rank_zero]

theorem sum_pi_succ {n : ℕ} (F : (Fin (n + 1) → ZMod 3) → ℝ) :
    ∑ k, F k = ∑ a : ZMod 3, ∑ k : Fin n → ZMod 3, F (Fin.cons a k) := by
  rw [← (Fin.consEquiv fun _ ↦ ZMod 3).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_pi_zero (F : (Fin 0 → ZMod 3) → ℝ) : ∑ k, F k = F ![] := by
  rw [Fintype.sum_unique]; congr 1

theorem sum_zmod_three (F : ZMod 3 → ℝ) : ∑ a, F a = F 0 + F 1 + F 2 := Fin.sum_univ_three F

/-- **The genuine four-partite multi-entropy of graph states at Rényi index 3**
(arXiv:2607.06050, equation `eq:GMn3`, for graph states). -/
theorem genuineMultiEntropy_three_graphState (a : ℝ) :
    genuineMultiEntropy 3 a (graphState G) p =
      (1 / 9 - a) * tripartiteInformation 3 (graphState G) p := by
  simp only [genuineMultiEntropy, tripartiteInformation, bipartite, multiEntropy_three_graphState]
  simp only [cutMatrix_id, cutMatrix_comp, Nat.cast_sum]
  simp only [sum_pi_succ, sum_pi_zero, sum_zmod_three]
  simp (config := { decide := true }) only [pattern, ite_true, ite_false]
  simp only [rank_patternCut_zero, Nat.cast_zero]
  norm_num
  ring

end MultiEntropy
