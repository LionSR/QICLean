# Largest integer energies of the fragmented chain H₃

## The claim

B. Mukherjee, D. Banerjee, K. Sengupta, A. Sen, *Minimal model for Hilbert space fragmentation
with local constraints*, arXiv:2106.14897, Section `sec:bubblestates`. The model is

`H₃ = ∑_{j=1}^{L} P↓_{j-2} ( |↓↑↓⟩⟨↑↓↑| + h.c. )_{j-1,j,j+1} P↓_{j+2}`

on the ring of `L` sites (`L` even, periodic boundary conditions), acting on the configurations
with no two adjacent `↑` (Eq. `H3def`, `w_s = 1`).

*Bubble Fock states* are made of units `X₁ = ↑↓↑` and `X₂ = ↓↑↓` on three consecutive sites, in a
background of `↓`, any two units separated by at least two consecutive `↓`. That is, the centres
of the units are at cyclic distance at least 5. *Bubble eigenstates* are the eigenstates obtained by
diagonalizing `H₃` on the span of the bubble Fock states with a fixed set of centres. With `n₁`
units in the state `X = (X₁ + X₂)/√2` and `n₂` in `Y = (X₁ - X₂)/√2` the energy is `n₁ - n₂`. The
largest number of units is `n₀ = ⌊L/5⌋`.

The paper compares bubble counts with exact diagonalization at `L = 16, 18, 20` (Table `table1`)
and then states:

> for L=16,18,20, E=±n₀ eigenstates are solely the bubble eigenstates. We conjecture that this
> property is true for any L.

That is: for every even `L`, the eigenspace of `H₃` at `E = n₀` (and at `-n₀`) is spanned by
bubble eigenstates. Equivalently, its dimension is the number of ways to place `n₀` centres on the
ring at mutual cyclic distance at least 5.

## Result: the claim fails for L = 10, 12, 14

**Proof.** Let `L ≥ 8`. Let `C` be the set of the `2L` configurations whose `↑` sites are `{i, i+3}`
or `{i, i+2, i+4}`, for `i` on the ring.

* From `{i, i+3}` the term at `j` acts only for `j = i` (giving `{i-1, i+1, i+3}`) and for
  `j = i + 3` (giving `{i, i+2, i+4}`). At other sites either the triple is not `↓↑↓` or `↑↓↑`, or
  the outer sites `j ± 2` are not `↓`.
* From `{a, a+2, a+4}` the term acts at `j = a + 1` (giving `{a+1, a+4}`) and at `j = a + 3`
  (giving `{a, a+3}`). At `j = a + 2` it is blocked by `↑` at `a` and `a + 4`.

So `C` is closed under `H₃`, and its graph is a cycle of length `2L` in which every vertex has
degree 2. The uniform vector on `C` is therefore an eigenvector of `H₃` with eigenvalue exactly
`2`, for every `L ≥ 8`.

No configuration in `C` is a bubble Fock state. In `{i, i+3}` the `↑` at `i` cannot be the centre
of an `X₂` unit, since another `↑` lies at distance 3, which is less than the spacing allows. It
cannot belong to an `X₁` unit either, since neither `i - 2` nor `i + 2` is `↑`. In
`{a, a+2, a+4}` the middle `↑` must belong to an `X₁` unit with one of the others. The remaining
`↑` then needs a unit whose centre is at distance 3 from that one. So the eigenvector is
orthogonal to every bubble eigenstate.

For `L = 10, 12, 14` one has `n₀ = ⌊L/5⌋ = 2`. Hence the eigenspace at `E = n₀ = 2` contains a
non-bubble state, and by the particle–hole symmetry `Q = ∏ σᶻ` so does `E = -2`. Exact
diagonalization confirms that the multiplicity of `E = 2` is exactly one more than the number of
bubble eigenstates (6 against 5, 19 against 18, 36 against 35).

For `L ≥ 16` one has `n₀ ≥ 3`, so this family no longer reaches `n₀`. The paper's data start at
`L = 16`, which is why they did not see it.

## Numerical evidence for L ≥ 16

Float exact diagonalization per fragment: dense eigenvalues for fragments of at most 1500 states,
shift-invert near `n₀` for larger ones. The multiplicity of `E = n₀` equals the number of bubble
eigenstates for `L = 16, 18, 20, 22, 24, 26, 28, 30` (16, 60, 5, 55, 210, 26, 196, 5), and every hit lies in a
bubble fragment, of size `2^{n₀}`. Up to `L = 20`, the only integer eigenvalues between 1 and `n₀ + 2` that
non-bubble fragments have are 1 and 2.

## Status

* **Proved in Lean for L = 10, 12, 14**: `FragmentedChain.not_bubble_spans_top_energy` in
  `QICLean/ManyBody/Hamiltonian/Fragmented/BubbleEigenstates.lean`. It shows `⌊L/5⌋ = 2`, that the
  cycle vector is nonzero with `H₃ v = 2 v`, and that `v` is orthogonal to every vector supported on
  bubble Fock states. It depends only on the standard axioms. Translation invariance reduces the
  facts about the cycle to the two configurations `{0, 3}` and `{0, 2, 4}`, which are checked in
  the kernel for each of the three lengths. The conjecture as stated, "for any L", is false.
* On paper only: that the cycle vector has eigenvalue 2 for every `L ≥ 8`.
* **Open:** the claim for `L ≥ 16`, which the counterexample does not touch. It would follow if no
  non-bubble fragment had an integer eigenvalue `≥ 3`. That is consistent with the data up to
  `L = 20`, but there is no proof.
