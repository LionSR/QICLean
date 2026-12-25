# The stabilizer entropy gap of gauge-invariant subspaces

**Status.** All of the following is proved in Lean, without `sorry`.

* For gauge groups of odd order, a noncommutative group gives a positive gap on every connected graph
  that is not a tree.
* For even order this is false: there are noncommutative groups, the first of order 32, with a negative
  gap.
* For every finite group, the gauge-invariant subspace is a stabilizer code for some labelling if and
  only if the group is commutative or the graph is a tree.

## The source

arXiv:2601.15842 (G. Esposito, S. Cepollaro, L. Cappiello, A. Hamma) defines the stabilizer entropy
gap of the gauge-invariant subspace `H_G` as the mean linear stabilizer entropy of its unit vectors
with respect to the Weyl operators of the large space, minus the mean with respect to Weyl operators
on `H_G` itself. It computes that the gap is zero for discrete abelian gauge groups. On nonabelian
groups it says:

> we argue that non-abelian gauge theories should be more complex to simulate, and provide an example
> that demonstrates this increased complexity (introduction)

> We expect non-abelianity of the gauge group directly affects the computational cost in terms of
> non-stabilizer resource. (conclusions)

> Further investigation would focus on formally proving this intuition (conclusions)

This is an expectation, not a formal conjecture. The statements below are our precise forms of it. The
source defines Weyl–Heisenberg operators for prime dimensions and tensor products of them. We use the
Weyl operators of any finite abelian group whose order is the dimension.

On a tree the gauge-invariant subspace is spanned by one stabilizer state, so the gap is zero for every
group; trees have to be excluded.

## Odd order

`GaugeInvariant.lean`, namespace `StabilizerEntropy.GaugeGraph`. Let `G` have odd order and let `Γ` be a
finite connected graph; loops and multiple edges are allowed. The configurations `E → G` are labelled by
a finite abelian group through any bijection.

| Statement | Declaration |
|---|---|
| The gap is nonnegative | `stabilizerEntropyGap_nonneg` |
| If `G` is not commutative and `Γ` is not a tree, the gap is positive for every labelling | `stabilizerEntropyGap_pos` |
| The gap is zero for some labelling iff `G` is commutative or `Γ` is a tree | `exists_stabilizerEntropyGap_eq_zero_iff` |

It rests on a theorem on subspaces (`WeylAverage.lean`): with the Weyl operators of an abelian group of
odd order, the mean stabilizer purity of a subspace of dimension `D` is at most `3/(D+2)`, the value for
the full space `ℂ^D`, and equality forces a stabilizer code. arXiv:2512.23013 gives sufficient
conditions for a gap at most zero and names necessary ones as a direction for further work. We found no
earlier proof of this bound, but the search was short.

## Even order: a counterexample

`ExtraspecialGap.lean`. Let `G` be the group of the triples `(c, a, b)` with `c ∈ ℤ₂`, `a, b ∈ ℤ₂ⁿ` and
`(c,a,b)(c',a',b') = (c + c' + a·b', a + a', b + b')`, of order `2^{2n+1}`, on one vertex with one loop.
The gauge-invariant vectors are the class functions, of dimension `D = 4ⁿ + 1`. With the labelling by
the coordinates and `M = 4ⁿ`,

    gap = - M (M - 2) (M - 7) / ((M + 1) (M + 2) (M + 3) (M + 4))

(`stabilizerEntropyGap_loop_eq`), which is negative for all `n ≥ 2` (`stabilizerEntropyGap_loop_neg`).

| `n` | order of `G` | `D` | gap |
|---|---|---|---|
| 1 | 8 (dihedral) | 5 | `+1/70 ≈ 0.01429` |
| 2 | 32 | 17 | `≈ -0.01734` |
| 3 | 128 | 65 | `≈ -0.01157` |

*What it means.* `D` is odd, so the reference value `3/(D+2)` is the same for every abelian group of order
`D`, and no choice on the small space matters. The large space consists of qubits, where a code of
dimension `D` would have purity `4/(D+3)`. The subspace is a qubit code plus one dimension, and its
purity is close to `4/D`. The negative sign therefore reflects the change from qubits to an odd
dimension as well as the subspace. It shows that noncommutativity of the gauge group does not by itself
make this gap positive. It does not say that such theories are easy to simulate.

## Codes, for every finite group

`exists_isStabilizerCode_iff`: for a connected graph, the gauge-invariant subspace is a stabilizer code for
some labelling if and only if `G` is commutative or `Γ` is a tree. For a noncommutative group on a graph
that is not a tree it is not a code for any labelling (`not_isStabilizerCode_gaugeIsometry`).

## Numerical checks, not in Lean

* The formula for the fourth moment agrees with a Monte Carlo average.
* The formula for the gap agrees with a direct computation of the purity for `n = 1, 2`.
* `S₃` with one loop: over all 720 labellings by `ℤ₂ × ℤ₃` the smallest gap is `0.1`.
* `μ ≤ 3/(D+2)`: no violation in a minimization over subspaces for `X = ℤ₃, ℤ₅, ℤ₃²`, nor for the
  parity eigenspaces of `ℤ₃, ℤ₅, ℤ₇, ℤ₉, ℤ₁₁, ℤ₃²`.

## Open

A characterization of the sign of the gap for groups of even order, and the least gap over all
labellings for a given group.
