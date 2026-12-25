# The assertions of quant-ph/0508031 against the library

Osborne, *Efficient approximation of the dynamics of one-dimensional quantum spin systems*
(version 2, `qldeff.tex`), compared with QICLean and TNLean. Numbers in the first column are source
lines. Names without a remark are in QICLean, relative to `ManyBody`; those marked TNLean are in the
companion library, in the namespace `TNLean.MPS.AreaLaw` unless another one is given.

**How far this was checked.** The source was read once in full. For the entries called proved the
signature was read; nothing was compiled for this comparison. For the entries called missing, names and docstrings
were searched with several keywords, so an unusual name can have been overlooked. "(s)" marks work
estimated at a few hundred lines or fewer; the estimates are untested.

| Part | Proved | Narrower | Missing | Wrong or imprecise | Not an assertion |
|---|---|---|---|---|---|
| Representation of operators | 2 | 0 | 0 | 0 | 1 |
| The decomposition at one cut | 5 | 0 | 0 | 1 | 0 |
| The decomposition of the chain | 2 | 0 | 1 | 1 | 0 |
| Auxiliary dimension and resources | 2 | 2 | 1 | 0 | 0 |
| Remarks | 0 | 0 | 0 | 0 | 2 |
| total | 11 | 2 | 2 | 2 | 3 |

## Conventions of the comparison

- The source has a chain of qubits with nearest-neighbour terms. Both libraries allow any site
  dimension \(q\).
- The source lets the terms depend on time but writes all formulas for \(e^{itH}\) with a fixed
  \(H\). The library is compared with the formulas. Time-dependent terms are a separate entry.
- "Auxiliary dimension" is compared with the rank across every cut, which is the least auxiliary
  dimension.

## Representation of operators

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| 259–277 | the form of a finitely correlated operator | proved | TNLean: `IsOpenMPO` |
| 277–280 | every operator has this form, and auxiliary dimension \(2^n\) suffices | proved | TNLean: from `MPSTensor.isOpenMPS_iff_internal_cutMatrix_rank_le`, since `IsOpenMPO` is the condition for the vector of matrix entries |
| 247–250 | next-nearest neighbours by blocking, a constant number of times | not an assertion | stated informally |

## The decomposition at one cut

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| 309–335 | the equation for \(V(t)\) and its time-ordered form | proved | `relativeEvolution` and the lemmas on `projectedRelativeEvolution`, with the other order of the factors |
| 338–353, 361–370 | \(L(t)\) is approximated by the evolution inside \(\Omega\), with an error \(\omega e^{\kappa\lvert t\rvert-\mu\lvert\Omega\rvert}\) | proved | `norm_heisenbergEvolution_sub_spatial_truncation_le_boundary`, with explicit constants |
| 361–366 | the intermediate bound by a sum over \(l\ge\lvert\Omega\rvert\) | wrong | the sum has to start near \(\lvert\Omega\rvert/2\): `docs/paper-gaps/osborne06_lieb_robinson_order.tex` |
| 375–383 | \(V'(t)\) is a unitary operator on \(\Omega\) | proved | `projectedRelativeEvolution_spec`; the generator is the projection of \(L(t)\) to \(\Omega\) and not \(\tau_t^{H_\Omega}(h_I)\) |
| 387–401 | \(\lVert V(t)-V'(t)\rVert\le\int_0^{\lvert t\rvert}\lVert L(s)-L'(s)\rVert\,ds\) | proved | `MatrixEvolution` comparison used in `projectedRelativeEvolution_spec` and `disjointProjectedPropagator_spec`, with the supremum of the integrand times \(\lvert t\rvert\) |
| 402–417 | the resulting approximation of \(e^{itH}\) at one cut | proved | `projectedRelativeEvolution_spec` with the bound above; on the chain, TNLean: `norm_chainGridBoundaryTerm_sub_regionExpectation_le` |

## The decomposition of the chain

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| 282–302, 409–426 | two layers of block unitaries approximate \(e^{itH}\) | proved | `disjointProjectedPropagator_spec`; on the chain, TNLean: `chainGridPropagator_spec`, `physicalChainPropagator_spec`. All cuts are treated at once and not one after the other |
| 304–306 | blocks of length \(c_0\lvert t\rvert+c_1\log(n/\epsilon)\) suffice | proved | TNLean: `chainPropagationRadius_width_le` |
| 245–246 | the same for terms that depend on time | missing | the evolution operators are defined for a fixed Hamiltonian |
| 300–301 | \(e^{itH}\) is exactly a partitioned automaton update | imprecise | it is the approximating product that has this form |

## Auxiliary dimension and resources

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| 301–304, 428–451 | a layer has auxiliary dimension \(2^{\lvert\Omega\rvert}\) | narrower | TNLean: `operatorSchmidtRank_disjoint_interval_prod_le` gives \(q^{2w}\) for blocks of length \(w\). An operator on \(w\) sites has rank at most \(q^{w}\) across a cut, by the smaller side |
| 453–462 | the auxiliary dimension of a product is at most the product | proved | `operatorSchmidtRank_mul_le` in `Algebra/OperatorSchmidt/Bounds` |
| 462–466 | two layers together have dimension \(2^{2\lvert\Omega\rvert}\) | narrower | TNLean: `operatorSchmidtRank_two_interval_layers_le`, exponent \(2(w_0+w_1)\) |
| 189–195, 253–257, 466–468 | for \(\lvert t\rvert\le c\log n\) the dimension is polynomial in \(n\) | proved | TNLean: `physicalChainPropagator_spec` with `chainPropagationRadius_width_le`; a stated polynomial for the window of the Gaussian filter is `exists_huangFilter_bond_polynomial` |
| 193–195, 470–477 | the representation can be computed efficiently | missing | no statement about running time for the propagator |

## Remarks

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| 147–159 | the Lie–Trotter expansion can have exponential storage cost and linear depth | not an assertion | refers to an analysis that is not given |
| 81–145 | properties of the density matrix renormalization group | not an assertion | quoted |

## What follows

The main theorem is proved for Hamiltonians that do not depend on time. The largest omission is the
time-dependent case. The exponents of the auxiliary dimension are twice the printed ones; the
improvement needs only the rank bound of an operator on a block by its smaller side, and changes no
polynomial statement.
