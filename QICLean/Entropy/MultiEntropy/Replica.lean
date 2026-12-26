/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import QICLean.Init.EmptyIndex

/-!
# Rényi multi-entropies

A pure state of a system of sites `V` with local basis `β` is a function `ψ : (V → β) → ℂ`; the
sites are distributed over `q = m + 1` parties by a map `p : V → Fin (m + 1)`. Following
arXiv:2607.06050, Appendix A ("Replica definition of multi-entropy", lines 1091–1150 of the TeX
source), the Rényi-`n` multi-entropy is

    S_n^{(q)} = 1/(1 - n) · 1/n^{q-2} · log (Z_n^{(q)} / (Z_1^{(q)})^{n^{q-1}}),

where `Z_n^{(q)} = ⟨ψ|^{⊗ n^{q-1}} Σ_1(g_1) ⋯ Σ_q(g_q) |ψ⟩^{⊗ n^{q-1}}`. The `n^{q-1}` copies are
labelled by the points of the periodic lattice `(ZMod n)^{q-1}`, the permutation `g_i` of party
`i < q` shifts the `i`-th coordinate by one, and `g_q` is the identity. In the basis, `Σ_i(g_i)`
sends the copy at `r` of a site of party `i` to the copy at `g_i r`, so

    Z_n^{(q)} = Σ_x ∏_r conj ψ(x_r) · ψ(v ↦ x_{g_{p(v)} r}(v)),

summed over all assignments `x` of a basis configuration to every copy. The source takes the
logarithm of a positive number; for a state for which `Z_n^{(q)}` is not a positive real number the
definition below uses its real part.

From the multi-entropies of `A : B : C : D` and of the coarser partitions, the source forms the
genuine multi-entropy `GM_n^{(4)}(a)` (equation `eq:GM4_definition`, lines 216–238) and the Rényi
tripartite information `I_{3,n}` (equation `eq:I3n_definition`, lines 103–115).

## Main definitions

* `MultiEntropy.replicaContraction` — `Z_n^{(q)}`.
* `MultiEntropy.multiEntropy` — `S_n^{(q)}`.
* `MultiEntropy.tripartiteInformation` — `I_{3,n}`.
* `MultiEntropy.genuineMultiEntropy` — `GM_n^{(4)}(a)`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace MultiEntropy

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- The shift `g_i` of the copies for party `i`: one step in coordinate `i` for the first `m`
parties, the identity for the last one. -/
def partyShift {m : ℕ} (n : ℕ) (i : Fin (m + 1)) : Fin m → ZMod n :=
  fun j ↦ if i = j.castSucc then 1 else 0

/-- **The replica contraction** `Z_n^{(q)}`, `q = m + 1` (arXiv:2607.06050,
`eq:multi_entropy_partition_function` and `eq:multi_entropy_permutation`). -/
noncomputable def replicaContraction {m : ℕ} (n : ℕ) [NeZero n] (ψ : (V → β) → ℂ)
    (p : V → Fin (m + 1)) : ℂ :=
  ∑ x : (Fin m → ZMod n) → V → β,
    ∏ r : Fin m → ZMod n, star (ψ (x r)) * ψ (fun v ↦ x (r + partyShift n (p v)) v)

/-- **The Rényi-`n` multi-entropy** `S_n^{(q)}`, `q = m + 1`, with the natural logarithm
(arXiv:2607.06050, `eq:multi_entropy_replica_definition`). -/
noncomputable def multiEntropy {m : ℕ} (n : ℕ) [NeZero n] (ψ : (V → β) → ℂ)
    (p : V → Fin (m + 1)) : ℝ :=
  1 / (1 - (n : ℝ)) * (1 / (n : ℝ) ^ ((m : ℤ) - 1)) *
    Real.log ((replicaContraction n ψ p).re /
      (replicaContraction 1 ψ p).re ^ (n ^ m))

/-- The bipartite multi-entropy `S_n^{(2)}` of the parties sent to `0` and to `1` by `f`. -/
noncomputable def bipartite (n : ℕ) [NeZero n] (ψ : (V → β) → ℂ) (p : V → Fin 4)
    (f : Fin 4 → Fin 2) : ℝ :=
  multiEntropy (m := 1) n ψ (fun v ↦ f (p v))

/-- **The Rényi tripartite information** `I_{3,n}` of the parties `A, B, C, D = 0, 1, 2, 3`
(arXiv:2607.06050, `eq:I3n_definition`). -/
noncomputable def tripartiteInformation (n : ℕ) [NeZero n] (ψ : (V → β) → ℂ) (p : V → Fin 4) :
    ℝ :=
  bipartite n ψ p ![1, 0, 0, 0] + bipartite n ψ p ![0, 1, 0, 0] + bipartite n ψ p ![0, 0, 1, 0] +
    bipartite n ψ p ![0, 0, 0, 1] - bipartite n ψ p ![0, 0, 1, 1] -
    bipartite n ψ p ![0, 1, 0, 1] - bipartite n ψ p ![0, 1, 1, 0]

/-- **The genuine four-partite multi-entropy** `GM_n^{(4)}(a)` (arXiv:2607.06050,
`eq:GM4_definition`). The tripartite terms `S_n^{(3)}(XY : Z : W)` list the merged pair first,
and the bipartite terms `S_n^{(2)}(XYZ : W)` the three parties first. -/
noncomputable def genuineMultiEntropy (n : ℕ) [NeZero n] (a : ℝ) (ψ : (V → β) → ℂ)
    (p : V → Fin 4) : ℝ :=
  multiEntropy (m := 3) n ψ p -
    1 / 3 * (multiEntropy (m := 2) n ψ (fun v ↦ ![0, 0, 1, 2] (p v)) +
      multiEntropy (m := 2) n ψ (fun v ↦ ![0, 1, 0, 2] (p v)) +
      multiEntropy (m := 2) n ψ (fun v ↦ ![0, 1, 2, 0] (p v)) +
      multiEntropy (m := 2) n ψ (fun v ↦ ![1, 0, 0, 2] (p v)) +
      multiEntropy (m := 2) n ψ (fun v ↦ ![1, 0, 2, 0] (p v)) +
      multiEntropy (m := 2) n ψ (fun v ↦ ![1, 2, 0, 0] (p v))) +
    1 / 3 * (bipartite n ψ p ![0, 0, 0, 1] + bipartite n ψ p ![0, 0, 1, 0] +
      bipartite n ψ p ![0, 1, 0, 0] + bipartite n ψ p ![1, 0, 0, 0]) -
    a * tripartiteInformation n ψ p

end MultiEntropy
