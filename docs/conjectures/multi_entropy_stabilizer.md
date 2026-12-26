# Genuine multi-entropy of qubit stabilizer states at Rényi index 3

**Status.** Proved in Lean for all stabilizer states of qubits, without `sorry`. The graph-state case is
proved first; the local Clifford reduction (Van den Nest, Dehaene, De Moor, arXiv:quant-ph/0308151,
Theorem 1, `StabilizerGraph.exists_localUnitary_graphState`) and the invariance of the replica
contraction under local unitaries (`MultiEntropy.replicaContraction_piKronecker_mulVec`) carry it to
stabilizer states (`QICLean/Representation/StabilizerGraph/MultiEntropyStabilizer.lean`). The scope
restriction in `docs/paper-gaps/multi_entropy_graph_states.tex` is resolved.

## In Lean

`QICLean/Entropy/MultiEntropy/`, namespace `MultiEntropy`. The definitions follow the source's
Appendix A for an arbitrary state; graph states enter only in the theorems.

| Statement | Declaration |
|---|---|
| `Z_n^{(q)}`, `S_n^{(q)}`, `I_{3,n}`, `GM_n^{(4)}(a)` | `replicaContraction`, `multiEntropy`, `tripartiteInformation`, `genuineMultiEntropy` |
| For a graph state, `S_3^{(q)} = (log 2 / (4 · 3^{q-2})) Σ_k rank_{F_2}(cut matrix of k)` | `multiEntropy_three_graphState` |
| `GM_3^{(4)}(a) = (1/9 - a) I_{3,3}` for every graph state and four-party map | `genuineMultiEntropy_three_graphState` |
| Every Rényi-3 multi-entropy, and every combination of them over coarsenings (every `GM_3^{(q)}`), is a combination of multi-entropies of at most three parties with state-independent coefficients: the collapse conjectured in arXiv:2607.06050 (line 99) at `n = 3`, `q ≥ 5` | `multiEntropy_three_eq_coarsenings`, `sum_multiEntropy_three_coarsenings_eq` |
| `GM_3^{(5)}(b) = (b + 1/9) ∂_b GM_3^{(5)}` with `eq:GM5`, `eq:dGM5` of arXiv:2612.15680 (proved there for Gaussian states only) | `genuineMultiEntropyFive_three_graphState` |
| For every stabilizer state: `GM_3^{(4)}`, `GM_3^{(5)}`, the Rényi-3 collapse, `Z_3 > 0` | `StabilizerGraph.genuineMultiEntropy_three_of_isStabilizerState`, `StabilizerGraph.genuineMultiEntropyFive_three_of_isStabilizerState`, `StabilizerGraph.sum_multiEntropy_three_coarsenings_eq_of_isStabilizerState`, `StabilizerGraph.replicaContraction_three_pos_of_isStabilizerState` |
| `Z_3^{(q)} = 2^{-r/2} > 0` for every graph state | `replicaContraction_three_graphState`, `replicaContraction_three_graphState_pos` |

The Lean proof does not use the normal form of Bravyi, Fattal and Gottesman. The Gauss sum of the replica
phase is `2^N` modulo `3` (the translations of the copies form a `3`-group whose fixed configurations
are constant), so it does not vanish; its square is `|W| |R|`; the radical is the kernel of a circulant
matrix whose rank splits over the field with four elements into the ranks of cut matrices
(`BinaryGaussSum`, `CubeRootFourier`, `GraphStatePolar`, `RenyiThree`). The four-party identity is then
a cancellation among the ranks of the cut matrices of the 15 equality patterns of the labels. Positivity is also proved in Lean: `replicaContraction_three_graphState` gives `Z_3 = 2^{-r/2}` with
`r = Σ_k r_k`, so the real part taken in the definition is `Z_3` itself. The proof uses that a symmetric
binary matrix with zero diagonal has even rank (`AlternatingRank.even_rank`, by a Gauss sum) and that
`k` and `-k` give the same cut matrix, so `4 ∣ r`; the residue of the Gauss sum modulo `3` then fixes
its sign.

## The source

S. Akella, N. Iizuka, A. Miyata, arXiv:2607.06050. For a pure state on four parties `A, B, C, D` the
genuine multi-entropy `GM_n^{(4)}(a)` is the combination of multi-entropies in its equation
`eq:GM4_definition`, and `I_{3,n}` is the Rényi tripartite information. For stabilizer states the source
finds `GM_3^{(4)} = -(a - 1/9) I_3` on `10^5` random graph states (Section "GM for the Stabilizer
Ground-State"). It notes that this "is not a consequence of the Coxeter structure", and writes (Discussions):

> Whether there is a similar counting argument for n = 3 case is an open question.

Its abstract conjectures, more generally, that "for stabilizer states and `q ≥ 4`, the `q`-partite genuine
multi-entropy at replica index `n < q` collapses to a linear combination of multi-entropies involving at
most `q - 2` parties".

arXiv:2612.15680 proves the identity at `n = 3` for bosonic Gaussian states. It remarks that its argument
"does not directly establish the stabilizer factorization" for qubit graph states, and that the identity
fails for a qutrit stabilizer state.

## The result

Let `ψ` be a pure stabilizer state of `N` qubits, distributed over parties `A_1, …, A_q`. Write `S(X)` for the
entropy in bits of a set `X` of parties. For three disjoint sets `T_1, T_2, T_0` covering all parties,
let `g(T_1, T_2, T_0)` be the number of GHZ triples in the normal form of Bravyi, Fattal and Gottesman for
this tripartition (`g = 0` if a set is empty). Equivalently, `g = N - dim(S_{12} + S_{10} + S_{20})`, where
`S_{ij}` is the subgroup of the stabilizer group supported on `T_i ∪ T_j`.

**Theorem (Rényi index 3).**

    S_3^{(q)}(A_1 : … : A_q) = (1 / (4 · 3^{q-2})) Σ_k [ S(T_1) + S(T_2) + S(T_1 ∪ T_2) - g(T_1, T_2, T_0) ],

summed over `k ∈ Z_3^{q-1}`, with `T_j` the parties `A_p` with `k_p = j`, and `k_q = 0`.

**Corollary.** For four parties, `GM_3^{(4)}(a) = (1/9 - a) I_3`. Substituting the theorem into
`eq:GM4_definition`, the terms `g` of the six tripartitions cancel identically, and what is left is `I_3/9`.

The theorem also gives the general conjecture at `n = 3` for every `q`, since `g` and `S` are quantities of
at most three groups of parties.

## The proof

1. Local Clifford unitaries, applied in the same way to every copy of a qubit, commute with the
   permutation of the copies. Every stabilizer state is locally Clifford equivalent to a graph state,
   so it suffices to take a graph state `ψ(x) = 2^{-N/2} (-1)^{Σ_{uv ∈ E} x_u x_v}`.
2. With `x_u ∈ F_2^Γ` the values of qubit `u` on the copies `Γ = Z_3^{q-1}`, one has
   `Z_3 = 2^{-27N} Σ_x (-1)^{f(x)}`, where `f(x) = Σ_{uv ∈ E} ⟨x_u, (1 + τ_{d_{uv}}) x_v⟩`,
   `d_{uv} = e_{p(v)} - e_{p(u)}`, `τ` is a translation and `⟨,⟩` is the standard form on `F_2^Γ`.
3. Since `|Γ|` is odd, the Fourier transform `x ↦ (x̂(χ))_χ` identifies `F_2^Γ` with
   `F_2 × F_4^{(|Γ|-1)/2}`: one coordinate for the trivial character, and one `a = x̂(χ) ∈ F_4` for each
   pair `{χ, χ̄}`, with `x̂(χ̄) = ā`. The trivial coordinate drops out of `f`. Each pair contributes
   `h_χ(a, a)`, where `h_χ` is the Hermitian form on `F_4^N` with entries `A_{uv} (1 + ω^{k_{p(v)} - k_{p(u)}})`.
   So `Z_3 = 2^{-27N} 2^N ∏_{pairs} G(h_χ)`.
4. The Gauss sum of a Hermitian form of rank `r` on `F_4^N` is `G = (-2)^r 4^{N-r}` (diagonalize; each
   nondegenerate line gives `1 + 3·(-1) = -2`).
5. **The rank.** `r_χ = S(T_1) + S(T_2) + S(T_0) - g(T_1, T_2, T_0)`. This follows by comparing `|Z_3|²` with
   the overlap formula for stabilizer states: the χ-part of `S_Φ ∩ S_{UΦ}` is
   `{s ∈ S ⊗ F_4 : ω s|_{T_1} + ω² s|_{T_2} ∈ S ⊗ F_4}`. Its dimension is invariant under local Cliffords and
   additive, and the normal form of Bravyi, Fattal and Gottesman gives
   `1` per local qubit, `0` per Bell pair between different groups, and `1` per GHZ triple.
6. **The sign.** In the normal form, `S(T_1) + S(T_2) + S(T_0) = 2E + 3g`, with `E` the number of Bell pairs
   between different groups. Hence `r_χ = 2E + 2g` is even, every `G(h_χ)` is positive, and
   `Z_3 = 2^{-Σ_{pairs} r_χ} > 0`.
7. Taking logarithms gives the theorem. The corollary is the formal cancellation.

## Checks

* The theorem was compared with an exact evaluation of `Z_3` as a binary Gauss sum on 200 random graph
  states (`q = 2, …, 5`, up to 7 qubits): it agrees exactly.
* The corollary holds to `2 · 10^{-15}` on 200 further random states. At `n = 4` it fails, as in the
  source: `F_2[Z_4^3]` is not semisimple. For qutrits it fails by arXiv:2612.15680: `F_3[Z_3^3]` is not
  semisimple.
* The cancellation of `g` was checked with exact rational arithmetic.
* Step 5 was compared character by character on 800 random graph states and assignments `k`, with no
  mismatch. Over `F_4` the rank was even in all 3000 cases tried.
* `Z_3 > 0` in about 32,000 random and structured cases (cycles, complete bipartite graphs, stars) with
  `q = 3, 4, 5` and up to 11 qubits.
