/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.GenuineMultiEntropy

/-!
# The genuine five-partite multi-entropy of graph states at Rényi index 3

arXiv:2612.15680 writes the genuine five-partite multi-entropy with a free parameter `b` (equation
`eq:GM5`, from Iizuka et al.) and its derivative `∂_b GM_n^{(5)}` (equation `eq:dGM5`), and proves
for bosonic Gaussian states that `GM_n^{(5)}(b) = (b + (n - 1)/(2 n²)) ∂_b GM_n^{(5)}` for `2 ≤ n <
5` (equation `eq:q5`). Here the case `n = 3`, `GM_3^{(5)}(b) = (b + 1/9) ∂_b GM_3^{(5)}`, is proved
for graph states of qubits, by the same cancellation among cut ranks as for four parties.

The sums `S_n^{(k)}[τ]` run over the set partitions of block type `τ`; each set partition enters
once, with its blocks in a fixed order.

For stabilizer states see `StabilizerGraph.genuineMultiEntropyFive_three_of_isStabilizerState` in
`QICLean.Representation.StabilizerGraph.MultiEntropyStabilizer`.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace MultiEntropy

section Definitions

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- The sum `S_n^{(4)}[2:1:1:1]` over the 10 set partitions of the five parties of block type
`[2:1:1:1]`; the blocks are listed by decreasing size and then by their least party. -/
noncomputable def S2111 (n : ℕ) [NeZero n] (ψ : (V → β) → ℂ) (p : V → Fin 5) : ℝ :=
  multiEntropy (m := 3) n ψ (fun v ↦ ![0, 0, 1, 2, 3] (p v)) +
    multiEntropy (m := 3) n ψ (fun v ↦ ![0, 1, 0, 2, 3] (p v)) +
    multiEntropy (m := 3) n ψ (fun v ↦ ![0, 1, 2, 0, 3] (p v)) +
    multiEntropy (m := 3) n ψ (fun v ↦ ![0, 1, 2, 3, 0] (p v)) +
    multiEntropy (m := 3) n ψ (fun v ↦ ![1, 0, 0, 2, 3] (p v)) +
    multiEntropy (m := 3) n ψ (fun v ↦ ![1, 0, 2, 0, 3] (p v)) +
    multiEntropy (m := 3) n ψ (fun v ↦ ![1, 0, 2, 3, 0] (p v)) +
    multiEntropy (m := 3) n ψ (fun v ↦ ![1, 2, 0, 0, 3] (p v)) +
    multiEntropy (m := 3) n ψ (fun v ↦ ![1, 2, 0, 3, 0] (p v)) +
    multiEntropy (m := 3) n ψ (fun v ↦ ![1, 2, 3, 0, 0] (p v))

/-- The sum `S_n^{(3)}[2:2:1]` over the 15 set partitions of the five parties of block type
`[2:2:1]`; the blocks are listed by decreasing size and then by their least party. -/
noncomputable def S221 (n : ℕ) [NeZero n] (ψ : (V → β) → ℂ) (p : V → Fin 5) : ℝ :=
  multiEntropy (m := 2) n ψ (fun v ↦ ![0, 0, 1, 1, 2] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![0, 0, 1, 2, 1] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![0, 0, 2, 1, 1] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![0, 1, 0, 1, 2] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![0, 1, 0, 2, 1] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![0, 1, 1, 0, 2] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![0, 1, 1, 2, 0] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![0, 1, 2, 0, 1] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![0, 1, 2, 1, 0] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![0, 2, 0, 1, 1] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![0, 2, 1, 0, 1] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![0, 2, 1, 1, 0] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![2, 0, 0, 1, 1] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![2, 0, 1, 0, 1] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![2, 0, 1, 1, 0] (p v))

/-- The sum `S_n^{(3)}[3:1:1]` over the 10 set partitions of the five parties of block type
`[3:1:1]`; the blocks are listed by decreasing size and then by their least party. -/
noncomputable def S311 (n : ℕ) [NeZero n] (ψ : (V → β) → ℂ) (p : V → Fin 5) : ℝ :=
  multiEntropy (m := 2) n ψ (fun v ↦ ![0, 0, 0, 1, 2] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![0, 0, 1, 0, 2] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![0, 0, 1, 2, 0] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![0, 1, 0, 0, 2] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![0, 1, 0, 2, 0] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![0, 1, 2, 0, 0] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![1, 0, 0, 0, 2] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![1, 0, 0, 2, 0] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![1, 0, 2, 0, 0] (p v)) +
    multiEntropy (m := 2) n ψ (fun v ↦ ![1, 2, 0, 0, 0] (p v))

/-- The sum `S_n^{(2)}[3:2]` over the 10 set partitions of the five parties of block type
`[3:2]`; the blocks are listed by decreasing size and then by their least party. -/
noncomputable def S32 (n : ℕ) [NeZero n] (ψ : (V → β) → ℂ) (p : V → Fin 5) : ℝ :=
  multiEntropy (m := 1) n ψ (fun v ↦ ![0, 0, 0, 1, 1] (p v)) +
    multiEntropy (m := 1) n ψ (fun v ↦ ![0, 0, 1, 0, 1] (p v)) +
    multiEntropy (m := 1) n ψ (fun v ↦ ![0, 0, 1, 1, 0] (p v)) +
    multiEntropy (m := 1) n ψ (fun v ↦ ![0, 1, 0, 0, 1] (p v)) +
    multiEntropy (m := 1) n ψ (fun v ↦ ![0, 1, 0, 1, 0] (p v)) +
    multiEntropy (m := 1) n ψ (fun v ↦ ![0, 1, 1, 0, 0] (p v)) +
    multiEntropy (m := 1) n ψ (fun v ↦ ![1, 0, 0, 0, 1] (p v)) +
    multiEntropy (m := 1) n ψ (fun v ↦ ![1, 0, 0, 1, 0] (p v)) +
    multiEntropy (m := 1) n ψ (fun v ↦ ![1, 0, 1, 0, 0] (p v)) +
    multiEntropy (m := 1) n ψ (fun v ↦ ![1, 1, 0, 0, 0] (p v))

/-- The sum `S_n^{(2)}[4:1]` over the 5 set partitions of the five parties of block type
`[4:1]`; the blocks are listed by decreasing size and then by their least party. -/
noncomputable def S41 (n : ℕ) [NeZero n] (ψ : (V → β) → ℂ) (p : V → Fin 5) : ℝ :=
  multiEntropy (m := 1) n ψ (fun v ↦ ![0, 0, 0, 0, 1] (p v)) +
    multiEntropy (m := 1) n ψ (fun v ↦ ![0, 0, 0, 1, 0] (p v)) +
    multiEntropy (m := 1) n ψ (fun v ↦ ![0, 0, 1, 0, 0] (p v)) +
    multiEntropy (m := 1) n ψ (fun v ↦ ![0, 1, 0, 0, 0] (p v)) +
    multiEntropy (m := 1) n ψ (fun v ↦ ![1, 0, 0, 0, 0] (p v))

/-- **The genuine five-partite multi-entropy** `GM_n^{(5)}(b)` (arXiv:2612.15680, `eq:GM5`). -/
noncomputable def genuineMultiEntropyFive (n : ℕ) [NeZero n] (b : ℝ) (ψ : (V → β) → ℂ)
    (p : V → Fin 5) : ℝ :=
  multiEntropy (m := 4) n ψ p - 1 / 4 * S2111 n ψ p + (1 + 4 * b) / 10 * S221 n ψ p +
    (1 - 16 * b) / 20 * S311 n ψ p - (1 + 4 * b) / 20 * S32 n ψ p + b * S41 n ψ p

/-- Its derivative in `b` (arXiv:2612.15680, `eq:dGM5`). -/
noncomputable def genuineMultiEntropyFiveDeriv (n : ℕ) [NeZero n] (ψ : (V → β) → ℂ)
    (p : V → Fin 5) : ℝ :=
  2 / 5 * S221 n ψ p - 4 / 5 * S311 n ψ p - 1 / 5 * S32 n ψ p + S41 n ψ p

end Definitions

/-- The equality pattern of five labels. -/
def pattern5 {α : Type*} [DecidableEq α] (c : Fin 5 → α) : Fin 5 → Fin 5 :=
  ![0, if c 1 = c 0 then 0 else 1,
    if c 2 = c 0 then 0 else if c 2 = c 1 then 1 else 2,
    if c 3 = c 0 then 0 else if c 3 = c 1 then 1 else if c 3 = c 2 then 2 else 3,
    if c 4 = c 0 then 0 else if c 4 = c 1 then 1 else if c 4 = c 2 then 2 else
      if c 4 = c 3 then 3 else 4]

set_option maxRecDepth 100000 in
theorem pattern5_eq_iff (c : Fin 5 → ZMod 3) (i j : Fin 5) :
    pattern5 c i = pattern5 c j ↔ c i = c j := by
  fin_cases i <;> fin_cases j <;> revert c <;> decide

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (p : V → Fin 5)

/-- The cut matrix of an equality pattern of the five parties. -/
def patternCut5 (d : Fin 5 → Fin 5) : Matrix V V (ZMod 2) :=
  fun u v ↦ if G.Adj u v ∧ d (p u) ≠ d (p v) then 1 else 0

omit [Fintype V] [LinearOrder V] in
theorem cutMatrix_comp5 {m : ℕ} (f : Fin 5 → Fin (m + 1)) (k : Fin m → ZMod 3) :
    cutMatrix G (fun v ↦ f (p v)) k =
      patternCut5 G p (pattern5 fun i ↦ CubeRootFourier.dot k (partyShift 3 (f i))) := by
  ext u v
  simp only [cutMatrix, patternCut5, ne_eq, pattern5_eq_iff]

omit [Fintype V] [LinearOrder V] in
theorem cutMatrix_id5 (k : Fin 4 → ZMod 3) :
    cutMatrix G p k = patternCut5 G p (pattern5 fun i ↦ CubeRootFourier.dot k (partyShift 3 i)) :=
  cutMatrix_comp5 G p (fun i ↦ i) k

omit [Fintype V] [LinearOrder V] in
theorem rank_patternCut5_zero [Finite V] : (patternCut5 G p ![0, 0, 0, 0, 0]).rank = 0 := by
  have h : patternCut5 G p ![0, 0, 0, 0, 0] = 0 := by
    ext u v
    have h0 (i : Fin 5) : (![0, 0, 0, 0, 0] : Fin 5 → Fin 5) i = 0 := by fin_cases i <;> rfl
    simp [patternCut5, h0]
  rw [h, Matrix.rank_zero]

/-- **The genuine five-partite multi-entropy of graph states at Rényi index 3.** For every graph
state of qubits and every distribution of its qubits over five parties,
`GM_3^{(5)}(b) = (b + 1/9) ∂_b GM_3^{(5)}` (arXiv:2612.15680, `eq:q5` at `n = 3`, proved there for
Gaussian states). -/
theorem genuineMultiEntropyFive_three_graphState (b : ℝ) :
    genuineMultiEntropyFive 3 b (graphState G) p =
      (b + 1 / 9) * genuineMultiEntropyFiveDeriv 3 (graphState G) p := by
  simp only [genuineMultiEntropyFive, genuineMultiEntropyFiveDeriv, S2111, S221, S311, S32, S41,
    multiEntropy_three_graphState]
  simp only [cutMatrix_id5, cutMatrix_comp5, Nat.cast_sum]
  simp only [sum_pi_succ, sum_pi_zero, sum_zmod_three]
  simp (config := { decide := true }) only [pattern5, ite_true, ite_false]
  simp only [rank_patternCut5_zero, Nat.cast_zero]
  norm_num
  ring

end MultiEntropy
