# Genuine multi-entropy of qubit stabilizer states at Rényi index 3

**Status.** A paper proof, not formalized, with one step (positivity of the replica contraction) checked
only numerically. Every step was checked numerically with exact arithmetic on random graph states.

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

1. `Z_3 = ⟨Φ|U Φ⟩` with `Φ = ψ^{⊗27}` and `U` the permutation of the copies. Both `Φ` and `UΦ` are stabilizer
   states, so `|Z_3|² = 2^{-27N} |S_Φ ∩ S_{UΦ}|`.
2. The intersection is the space of maps `f : Z_3^{q-1} → S` with `τ f ∈ S^{Z_3^{q-1}}`, where `τ` shifts the
   copies of the qubits of party `p` by `e_p`. Since `|Z_3^{q-1}|` is odd, `F_2[Z_3^{q-1}]` is semisimple.
   Over `F_4` the space splits by characters `χ = ω^{k·(·)}`: for `f = χ s` the condition becomes
   `ω s|_{T_1} + ω² s|_{T_2} ∈ S ⊗ F_4`.
3. The dimension of this space is invariant under Clifford unitaries within each group and additive
   under tensor products. On the normal form it is `1` per qubit of a local factor, `0` per Bell pair between
   different groups, and `1` per GHZ triple. Hence it equals `N - (S(T_1) + S(T_2) + S(T_0)) + g`.
4. Summing over the 27 characters and taking logarithms gives the theorem, provided `Z_3 > 0`.

**Gap.** Positivity of `Z_3` is checked numerically in every case (the Gauss sum always has sign `+1`), but
not proved. `Z_3` is real, because the relabelling `r ↦ -r` of the copies conjugates `U` to `U⁻¹`.

## Checks

* The theorem was compared with an exact evaluation of `Z_3` as a binary Gauss sum on 200 random graph
  states (`q = 2, …, 5`, up to 7 qubits): it agrees exactly.
* The corollary holds to `2 · 10^{-15}` on 200 further random states. At `n = 4` it fails, as in the
  source: `F_2[Z_4^3]` is not semisimple. For qutrits it fails by arXiv:2612.15680: `F_3[Z_3^3]` is not
  semisimple.
* The cancellation of `g` was checked with exact rational arithmetic.
