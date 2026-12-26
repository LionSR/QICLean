/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.RenyiTwoSign

/-!
# The Rényi-2 multi-entropy of a graph state is a sum over bipartitions

S. Akella, A. Gadde and J. Pandey (arXiv:2601.16258) define the multi-invariant `Z_n^{(q)}` of a
`q`-party state by `n^{q-1}` copies of `ψ` and `ψ̄` placed at the points of `Z_n^{q-1}`, the leg of
party `a < q` of `ψ` at `r` being joined to `ψ̄` at `r + e_a` (`main.tex`, lines 127–147,
`eq:multientropy-perms`); this is `MultiEntropy.replicaContraction`. At `n = 2` it is the
Coxeter multi-invariant of the diagram with `q` isolated nodes (line 559). The source conjectures
(Section `subsec:conjecture`, lines 562–589, equation `eq:bipartitions`) that for every stabilizer
state

    Z_cox² = ∏_{(R, R̂)} |G_R| |G_{R̂}| / |G|,

the product running over the bipartitions of the parties, each counted once. For a stabilizer state
`|G_R| |G_{R̂}| / |G| = (tr ρ_R²)²`, so the conjecture says `Z_2^{(q)} = ∏_{(R, R̂)} tr ρ_R²`. The
source proves this for `q = 2, 3` by counting (Section `counting`, lines 430–529); arXiv:2612.15680
(lines 945–958) notes that it was open for general `q`.

We prove it for every number of parties and every graph state. A bipartition is indexed by the set
`A` of the first `m` parties that lie with the last one; `tr ρ_R²` is the replica contraction of
the coarsening of `p` into the two parties "covered by `A`" and "not covered by `A`". The term
`A = univ` is `1`.

**Scope restriction (graph states):** the source states the conjecture for stabilizer states. Every
stabilizer state is local-Clifford equivalent to a graph state and the replica contraction is
invariant under local unitaries, but this reduction is not formalized; see
`docs/paper-gaps/multi_entropy_graph_states.tex`.

The proof (`docs/conjectures/renyi_two_multi_entropy.md`): the contraction is
`2^{-N 2^m} Σ_x (-1)^{Q(x)}`. The configurations `k` with `δk = 0` form a subgroup on which `Q`
vanishes, so the Gauss sum equals the number of configurations orthogonal to it, provided `Q`
vanishes on those too (`RenyiTwoSign`). The Möbius decomposition in the copies (`RenyiTwoDecomp`,
`RenyiTwoPerp`) counts these configurations and all configurations.

## Main results

* `MultiEntropy.RenyiTwo.replicaContraction_two_graphState` — `Z_2^{(m+1)} = ∏_A |L_A| / |Ihat_A|`.
* `MultiEntropy.RenyiTwo.replicaContraction_two_eq_prod` — **`eq:bipartitions`**:
  `Z_2^{(q)} = ∏_{(R, R̂)} Z_2^{(2)}(R : R̂)`, the product of the purities of the bipartitions.
* `MultiEntropy.RenyiTwo.multiEntropy_two_eq_sum` — `S_2^{(q)} = 2^{-(q-2)} Σ_{(R, R̂)} S_2(R)`.
-/

@[expose] public section

open Finset Matrix ReplicaMobius
open scoped BigOperators

namespace MultiEntropy

namespace RenyiTwo

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (p : V → Fin (m + 1))

/-- The purity factor `|L_A| / |Ihat_A|` of a bipartition. -/
noncomputable def purity (A : Finset (Fin m)) : ℝ :=
  (Nat.card (Lsp G p A) : ℝ) / Nat.card (Ihat p A)

instance (A : Finset (Fin m)) : Finite (Lsp G p A) := Subtype.finite

omit [Fintype V] [LinearOrder V] in
theorem natCard_Ihat_pos [Finite V] (A : Finset (Fin m)) : 0 < Nat.card (Ihat p A) := by
  have : Finite (Ihat p A) := Subtype.finite
  have : Nonempty (Ihat p A) := ⟨⟨0, fun _ _ ↦ rfl⟩⟩
  exact Nat.card_pos

omit [LinearOrder V] in
theorem natCard_Lsp_pos (A : Finset (Fin m)) : 0 < Nat.card (Lsp G p A) := by
  have : Nonempty (Lsp G p A) := ⟨⟨0, fun u _ ↦ ⟨rfl, by simp⟩⟩⟩
  exact Nat.card_pos

omit [LinearOrder V] in
theorem purity_pos (A : Finset (Fin m)) : 0 < purity G p A :=
  div_pos (by exact_mod_cast natCard_Lsp_pos G p A) (by exact_mod_cast natCard_Ihat_pos p A)

private theorem bitSign_eq_sgn' (t : ZMod 2) : bitSign t = ((BinaryGaussSum.sgn t : ℤ) : ℂ) := by
  rcases zmod_two_cases t with rfl | rfl <;> simp [BinaryGaussSum.sgn]

/-- **The Rényi-2 replica contraction of a graph state** is the product of the purity factors. -/
theorem replicaContraction_two_graphState :
    replicaContraction 2 (graphState G) p = ((∏ A : Finset (Fin m), purity G p A : ℝ) : ℂ) := by
  rw [replicaContraction_graphState]
  change _ * ∑ x, bitSign (twoPhase G p x) = _
  simp only [bitSign_eq_sgn']
  rw [← Int.cast_sum, sum_sgn_twoPhase]
  have hcard := natCard_eq (V := V) p
  rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card,
    Nat.card_eq_fintype_card (α := V), Nat.card_eq_fintype_card (α := Fin m → ZMod 2),
    Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul] at hcard
  have hN : (0 : ℝ) < Nat.card (diffKer p) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hcard)
  have hpow : ((1 / 2 : ℂ) ^ (Fintype.card V * 2 ^ m)) =
      ((1 / (Nat.card (diffKer p) * ∏ A : Finset (Fin m), (Nat.card (Ihat p A) : ℝ)) : ℝ) : ℂ) := by
    rw [_root_.one_div_pow, ← Nat.cast_ofNat, ← Nat.cast_pow, hcard]
    push_cast; rfl
  rw [hpow]
  simp only [purity]
  rw [Finset.prod_div_distrib]
  push_cast
  have hI : (∏ A : Finset (Fin m), (Nat.card (Ihat p A) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun A _ ↦ by exact_mod_cast (natCard_Ihat_pos p A).ne'
  have hN' : (Nat.card (diffKer p) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

/-- The coarsening of the parties into those covered by `A` (label `1`) and the others. -/
def coarsen (A : Finset (Fin m)) (u : V) : Fin 2 := if Covered p A u then 1 else 0

omit [Fintype V] [LinearOrder V] in
theorem covered_coarsen_empty (A : Finset (Fin m)) (u : V) :
    Covered (coarsen p A) (∅ : Finset (Fin 1)) u ↔ Covered p A u := by
  change (∀ i : Fin 1, coarsen p A u = i.castSucc → i ∈ (∅ : Finset (Fin 1))) ↔ _
  constructor
  · intro h
    by_contra hc
    have := h 0 (by simp only [coarsen, hc, ite_false]; rfl)
    simp at this
  · intro hc i hi
    simp only [coarsen, hc, ite_true] at hi
    have : i = 0 := Subsingleton.elim _ _
    subst this
    exact absurd hi (by decide)

omit [Fintype V] [LinearOrder V] in
theorem covered_of_nonempty {q : V → Fin 2} {A' : Finset (Fin 1)} (h : A' ≠ ∅) (u : V) :
    Covered q A' u := by
  intro i _
  obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp h
  rwa [Subsingleton.elim i j]

omit [LinearOrder V] in
/-- The purity factor of the coarsening is that of `A`. -/
theorem purity_coarsen (A : Finset (Fin m)) :
    ∏ A' : Finset (Fin 1), purity G (coarsen p A) A' = purity G p A := by
  rw [Finset.prod_eq_single (∅ : Finset (Fin 1))]
  · simp only [purity]
    congr 2
    · exact Nat.card_congr (Equiv.subtypeEquivRight fun d ↦
        forall_congr' fun u ↦ by rw [covered_coarsen_empty])
    · exact Nat.card_congr (Equiv.subtypeEquivRight fun d ↦
        forall_congr' fun u ↦ by rw [covered_coarsen_empty])
  · intro A' _ hA'
    have h1 : Nat.card (Ihat (coarsen p A) A') = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ Subtype.ext (funext fun u ↦
        (a.property u (covered_of_nonempty hA' u)).trans
          (b.property u (covered_of_nonempty hA' u)).symm)⟩,
        ⟨⟨0, fun _ _ ↦ rfl⟩⟩⟩
    have h2 : Nat.card (Lsp G (coarsen p A) A') = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ Subtype.ext (funext fun u ↦
        (a.property u (covered_of_nonempty hA' u)).1.trans
          (b.property u (covered_of_nonempty hA' u)).1.symm)⟩,
        ⟨⟨0, fun u _ ↦ ⟨rfl, by simp⟩⟩⟩⟩
    simp [purity, h1, h2]
  · simp

/-- **arXiv:2601.16258, `eq:bipartitions`, for graph states.** The Rényi-2 multi-invariant of `q`
parties is the product over the bipartitions `(R, R̂)` of the parties, each counted once, of the
bipartite multi-invariants `tr ρ_R²`. The bipartition of `A` puts the parties covered by `A`
(the last party and the parties in `A`) on one side; `A = univ` contributes `1`.

**Scope restriction (graph states):** the source conjectures this for stabilizer states; see
`docs/paper-gaps/multi_entropy_graph_states.tex`. -/
theorem replicaContraction_two_eq_prod :
    replicaContraction 2 (graphState G) p =
      ∏ A : Finset (Fin m), replicaContraction (m := 1) 2 (graphState G) (coarsen p A) := by
  simp only [replicaContraction_two_graphState, purity_coarsen]
  push_cast; rfl

/-- The Rényi-2 replica contraction of a graph state is positive. -/
theorem replicaContraction_two_graphState_re_pos :
    0 < (replicaContraction 2 (graphState G) p).re := by
  rw [replicaContraction_two_graphState, Complex.ofReal_re]
  exact Finset.prod_pos fun A _ ↦ purity_pos G p A

/-- **The Rényi-2 multi-entropy of a graph state is a sum over bipartitions:**
`S_2^{(q)} = 2^{-(q-2)} Σ_{(R, R̂)} S_2(R)`, with `S_2(R)` the bipartite Rényi-2 entropy, i.e. the
multi-entropy of the coarsening into two parties.

**Scope restriction (graph states):** see `docs/paper-gaps/multi_entropy_graph_states.tex`. -/
theorem multiEntropy_two_eq_sum :
    multiEntropy 2 (graphState G) p =
      1 / (2 : ℝ) ^ ((m : ℤ) - 1) *
        ∑ A : Finset (Fin m), multiEntropy (m := 1) 2 (graphState G) (coarsen p A) := by
  simp only [multiEntropy, replicaContraction_one_graphState, Complex.one_re, one_pow, div_one,
    replicaContraction_two_graphState, Complex.ofReal_re, purity_coarsen]
  rw [Real.log_prod (fun A _ ↦ (purity_pos G p A).ne'), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  norm_num

end RenyiTwo

end MultiEntropy
