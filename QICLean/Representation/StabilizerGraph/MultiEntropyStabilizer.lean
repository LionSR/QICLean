/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.StabilizerGraph.GraphReduction
public import QICLean.Entropy.MultiEntropy.LocalUnitary
public import QICLean.Entropy.MultiEntropy.RenyiTwo
public import QICLean.Entropy.MultiEntropy.GenuineMultiEntropy
public import QICLean.Entropy.MultiEntropy.GenuineMultiEntropyFive
public import QICLean.Entropy.MultiEntropy.CoarseningReduction
public import QICLean.Entropy.MultiEntropy.ReplicaPositive

/-!
# Multi-entropies of stabilizer states

Every stabilizer state of qubits is a graph state up to a phase and a product of single-qubit
unitaries (`StabilizerGraph.exists_localUnitary_graphState`, after Van den Nest, Dehaene and
De Moor, arXiv:quant-ph/0308151, Theorem 1), and the replica contractions are invariant under both
(`MultiEntropy.replicaContraction_piKronecker_mulVec`, `MultiEntropy.replicaContraction_smul`).
Hence all the multi-entropies of a stabilizer state are those of one graph state, and the results
proved for graph states hold for stabilizer states, as their sources state them.

## Main results

* `StabilizerGraph.exists_graphState_replicaContraction_eq` — one graph state with the same replica
  contractions.
* `StabilizerGraph.replicaContraction_two_eq_prod_of_isStabilizerState` — arXiv:2601.16258,
  `eq:bipartitions`: `Z_2^{(q)} = ∏_{(R, R̂)} tr ρ_R²`.
* `StabilizerGraph.multiEntropy_two_eq_sum_of_isStabilizerState` —
  `S_2^{(q)} = 2^{2-q} Σ_{(R, R̂)} S_2(R)`.
* `StabilizerGraph.genuineMultiEntropy_three_of_isStabilizerState` — arXiv:2607.06050:
  `GM_3^{(4)}(a) = (1/9 - a) I_{3,3}`.
* `StabilizerGraph.genuineMultiEntropyFive_three_of_isStabilizerState` — arXiv:2612.15680,
  `eq:GM5`, `eq:dGM5`: `GM_3^{(5)}(b) = (b + 1/9) ∂_b GM_3^{(5)}`.
* `StabilizerGraph.sum_multiEntropy_three_coarsenings_eq_of_isStabilizerState` — every
  combination of Rényi-3 multi-entropies of coarsenings is a combination of multi-entropies of
  at most three parties (arXiv:2607.06050, line 99, at `n = 3`).
* `StabilizerGraph.replicaContraction_three_pos_of_isStabilizerState` — `Z_3^{(q)} > 0`.
-/

@[expose] public section

open Finset Matrix StabilizerPolytope MultiEntropy

namespace StabilizerGraph

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **The replica contractions of a stabilizer state are those of a graph state.** -/
theorem exists_graphState_replicaContraction_eq {ψ : (V → ZMod 2) → ℂ}
    (hψ : IsStabilizerState ψ) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj), ∀ (m n : ℕ) [NeZero n]
      (p : V → Fin (m + 1)), replicaContraction n ψ p = replicaContraction n (graphState G) p := by
  obtain ⟨G, hG, U, κ, hU, hκ, hψeq⟩ := exists_localUnitary_graphState hψ
  refine ⟨G, hG, fun m n _ p ↦ ?_⟩
  rw [hψeq, replicaContraction_smul n _ p hκ, replicaContraction_piKronecker_mulVec n _ p hU]

theorem exists_graphState_multiEntropy_eq {ψ : (V → ZMod 2) → ℂ} (hψ : IsStabilizerState ψ) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      (∀ (m n : ℕ) [NeZero n] (p : V → Fin (m + 1)),
        replicaContraction n ψ p = replicaContraction n (graphState G) p) ∧
      ∀ (m n : ℕ) [NeZero n] (p : V → Fin (m + 1)),
        multiEntropy n ψ p = multiEntropy n (graphState G) p := by
  obtain ⟨G, hG, h⟩ := exists_graphState_replicaContraction_eq hψ
  exact ⟨G, hG, h, fun m n _ p ↦ by simp only [multiEntropy, h m n p, h m 1 p]⟩

/-- **arXiv:2601.16258, `eq:bipartitions`.** For a stabilizer state of `q` parties, the Rényi-2
multi-invariant is the product over the bipartitions `(R, R̂)`, each counted once, of
`tr ρ_R²`. The source proves this for `q = 2, 3` and conjectures it in general. -/
theorem replicaContraction_two_eq_prod_of_isStabilizerState {ψ : (V → ZMod 2) → ℂ}
    (hψ : IsStabilizerState ψ) {m : ℕ} (p : V → Fin (m + 1)) :
    replicaContraction 2 ψ p =
      ∏ A : Finset (Fin m), replicaContraction (m := 1) 2 ψ (RenyiTwo.coarsen p A) := by
  obtain ⟨G, hG, h⟩ := exists_graphState_replicaContraction_eq hψ
  simp only [h]
  exact RenyiTwo.replicaContraction_two_eq_prod G p

/-- `S_2^{(q)} = 2^{2-q} Σ_{(R, R̂)} S_2(R)` for a stabilizer state. -/
theorem multiEntropy_two_eq_sum_of_isStabilizerState {ψ : (V → ZMod 2) → ℂ}
    (hψ : IsStabilizerState ψ) {m : ℕ} (p : V → Fin (m + 1)) :
    multiEntropy 2 ψ p =
      1 / (2 : ℝ) ^ ((m : ℤ) - 1) *
        ∑ A : Finset (Fin m), multiEntropy (m := 1) 2 ψ (RenyiTwo.coarsen p A) := by
  obtain ⟨G, hG, -, h⟩ := exists_graphState_multiEntropy_eq hψ
  simp only [h]
  exact RenyiTwo.multiEntropy_two_eq_sum G p

/-- **arXiv:2607.06050, the open question at `n = 3`:** `GM_3^{(4)}(a) = (1/9 - a) I_{3,3}` for
every stabilizer state of qubits. -/
theorem genuineMultiEntropy_three_of_isStabilizerState {ψ : (V → ZMod 2) → ℂ}
    (hψ : IsStabilizerState ψ) (p : V → Fin 4) (a : ℝ) :
    genuineMultiEntropy 3 a ψ p = (1 / 9 - a) * tripartiteInformation 3 ψ p := by
  obtain ⟨G, hG, -, h⟩ := exists_graphState_multiEntropy_eq hψ
  simp only [genuineMultiEntropy, tripartiteInformation, bipartite, h]
  exact genuineMultiEntropy_three_graphState G p a

/-- **arXiv:2612.15680, `eq:GM5` and `eq:dGM5`, for stabilizer states:**
`GM_3^{(5)}(b) = (b + 1/9) ∂_b GM_3^{(5)}`. -/
theorem genuineMultiEntropyFive_three_of_isStabilizerState {ψ : (V → ZMod 2) → ℂ}
    (hψ : IsStabilizerState ψ) (p : V → Fin 5) (b : ℝ) :
    genuineMultiEntropyFive 3 b ψ p = (b + 1 / 9) * genuineMultiEntropyFiveDeriv 3 ψ p := by
  obtain ⟨G, hG, -, h⟩ := exists_graphState_multiEntropy_eq hψ
  simp only [genuineMultiEntropyFive, genuineMultiEntropyFiveDeriv, S2111, S221, S311, S32, S41, h]
  exact genuineMultiEntropyFive_three_graphState G p b

/-- **The Rényi-3 collapse for stabilizer states** (arXiv:2607.06050, line 99, at `n = 3`): every
combination of Rényi-3 multi-entropies of coarsenings of the parties is a combination of
multi-entropies of at most three parties, with coefficients that do not depend on the state. -/
theorem sum_multiEntropy_three_coarsenings_eq_of_isStabilizerState {ψ : (V → ZMod 2) → ℂ}
    (hψ : IsStabilizerState ψ) {n : ℕ} {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (f : ∀ j, Fin (n + 1) → Fin (m j + 1)) (a : ι → ℝ) (p : V → Fin (n + 1)) :
    ∑ j, a j * multiEntropy 3 ψ (fun v ↦ f j (p v)) =
      ∑ g : Fin (n + 1) → Fin 3, (∑ j, a j * coeffThree (f j) g) *
          multiEntropy 3 ψ (fun v ↦ g (p v)) +
        ∑ h : Fin (n + 1) → Fin 2, (∑ j, a j * coeffTwo (f j) h) *
          multiEntropy 3 ψ (fun v ↦ h (p v)) := by
  obtain ⟨G, hG, -, h⟩ := exists_graphState_multiEntropy_eq hψ
  simp only [h]
  exact sum_multiEntropy_three_coarsenings_eq G m f a p

/-- `Z_3^{(q)}` of a stabilizer state is a positive real number. -/
theorem replicaContraction_three_pos_of_isStabilizerState {ψ : (V → ZMod 2) → ℂ}
    (hψ : IsStabilizerState ψ) {m : ℕ} (p : V → Fin (m + 1)) :
    0 < (replicaContraction 3 ψ p).re ∧ (replicaContraction 3 ψ p).im = 0 := by
  obtain ⟨G, hG, h⟩ := exists_graphState_replicaContraction_eq hψ
  rw [h]
  exact replicaContraction_three_graphState_pos G p

end StabilizerGraph
