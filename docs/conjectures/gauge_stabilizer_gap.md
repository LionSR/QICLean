# The stabilizer entropy gap of gauge-invariant subspaces

**Status: a precise form is proved in Lean for finite gauge groups of odd order.** Even order is open.

## The source

arXiv:2601.15842 (G. Esposito, S. Cepollaro, L. Cappiello, A. Hamma) defines the stabilizer entropy
gap of the gauge-invariant subspace `H_G` as the mean linear stabilizer entropy of its unit vectors
with respect to the Weyl operators of the large space, minus the mean with respect to Weyl operators
on `H_G` itself. It computes that the gap is zero for discrete abelian gauge groups. On nonabelian
groups it says, after one `SU(2)` example:

> We expect non-abelianity of the gauge group directly affects the computational cost in terms of
> non-stabilizer resource.

This is an expectation, not a formal conjecture. The statement below is our precise form of it.
The unrestricted reading is false for a trivial reason: on a tree the gauge-invariant subspace is
spanned by one stabilizer state, and the gap is zero for every group.

## The theorem

Let `G` be a finite group of odd order and `Γ` a finite connected graph; loops and multiple edges are
allowed. Label the configurations `E → G` by a finite abelian group through any bijection, and take the
Weyl operators of that group.

1. The gap is nonnegative.
2. If `G` is not abelian and `Γ` is not a tree, the gap is positive for every labelling.
3. The gap is zero for some labelling if and only if `G` is abelian or `Γ` is a tree.

Lean, in `QICLean/Representation/StabilizerEntropy/GaugeInvariant.lean`, namespace
`StabilizerEntropy.GaugeGraph`: `stabilizerEntropyGap_nonneg`, `stabilizerEntropyGap_pos`,
`exists_stabilizerEntropyGap_eq_zero_iff`. The mean is the integral over the Haar measure.
`gaugeIsometry_mul_conjTranspose_mulVec_eq_iff` identifies the subspace with the vectors invariant under
gauge transformations.

It rests on a general theorem on subspaces (`WeylAverage.lean`): with the Weyl operators of an abelian
group of odd order, the mean stabilizer purity of a subspace of dimension `D` is at most `3/(D+2)`, the
value for the full space `ℂ^D`; if equality holds, the diagonal of the projection is constant on its
support. arXiv:2512.23013 gives sufficient conditions for a gap at most zero and names necessary
conditions as a direction for further work. We found no earlier proof of this bound, but the search was
short.

The proof is in the blueprint chapter "The stabilizer entropy gap of gauge-invariant subspaces".

## Why odd order

For odd order the mean purity of `ℂ^D` is `3/(D+2)` for every abelian group of order `D`, and `D` is
odd. For even order the reference value depends on the group: it is `4/(D+3)` for qubits. The large
and the small space can then have different reference values, and the gap can be zero or negative for
reasons unrelated to the subspace being a stabilizer code (arXiv:2512.23013; for example the symmetric
subspace of two qubits has gap zero). For `D₄` with one loop, `D = 5` and the large space has three
qubits, so the two values are of this mixed kind.

## Numerical checks

* The formula for the fourth moment agrees with a Monte Carlo average.
* `μ ≤ 3/(D+2)`: no violation in a minimization over subspaces for `X = ℤ₃, ℤ₅, ℤ₃²`, nor for the
  parity eigenspaces of `ℤ₃, ℤ₅, ℤ₇, ℤ₉, ℤ₁₁, ℤ₃²`.
* The group of order 21 with one loop and random labellings by `ℤ₇ × ℤ₃`: mean purity at most `0.147`,
  against `3/(D+2) = 0.429`.
