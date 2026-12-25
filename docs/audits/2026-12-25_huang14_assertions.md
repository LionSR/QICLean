# The assertions of arXiv:1406.6355 against the library

Huang, *A polynomial-time algorithm for the ground state of one-dimensional gapped Hamiltonians*
(version 6), compared with QICLean and TNLean. The first column gives the numbers of the source.
Names without a remark are in QICLean, with the namespaces `Matrix` and `ManyBody` omitted; those
marked TNLean are in the companion library, in the namespace `TNLean.MPS.AreaLaw`.

**How far this was checked.** The printed article was read once in full; its TeX source was not
available. For the entries called proved the signature or the docstring was read. Only the results
marked "new" were compiled for this comparison. The proofs of Lemmas 26–29 were read but not checked
in detail. For the entries called missing, names and docstrings were searched with several keywords,
so an unusual name can have been overlooked. "(s)" marks work estimated at a few hundred lines or
fewer; the estimates are untested.

| Part | Proved | Narrower | Missing | Wrong or imprecise | Not an assertion |
|---|---|---|---|---|---|
| Main results | 1 | 2 | 2 | 1 | 0 |
| Preliminaries | 8 | 0 | 0 | 1 | 0 |
| Algorithm for a unique ground state | 8 | 4 | 0 | 1 | 0 |
| Frustration-free chains | 2 | 0 | 1 | 0 | 0 |
| Degenerate ground states | 5 | 0 | 4 | 0 | 1 |
| total | 24 | 6 | 7 | 3 | 1 |

## Conventions of the comparison

- The chain has nearest-neighbour terms with \(0\le H_i\le1\), as in the source, and any site
  dimension \(q\). \(\epsilon\) is the gap and \(\epsilon_0\) the ground-state energy.
- "Efficient" in TNLean means a polynomial bound of the declared cost of the queries of a program;
  see <https://sirui-lu.com/TNLean/paper-gaps/lvv13_cost_model.pdf>. This is not a running time.
- Many steps are shared with Landau, Vazirani and Vidick, arXiv:1307.5143. The formal proof of
  Theorem 1 follows their order of steps and uses the Gaussian filter of the present source.

## Main results

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| Lemma 1 | matrix product approximation with \(\log D=\tilde O(\epsilon^{-1}+\epsilon^{-1/4}\log^{3/4}(n/\eta))\) | proved | TNLean: `exists_physical_dg_normalized_isOpenMPS_approximation`, for any degeneracy |
| Lemma 2 | subexponential algorithm by dynamic programming | missing | quoted from other work |
| Lemma 3 | randomized algorithm when the ground energy is small | narrower | TNLean: the sampled program in `GroundStateAlgorithm/QueryProgram/SampledProgram`, in the cost model |
| Theorem 1 | deterministic algorithm, polynomial in \(n\) | narrower | TNLean: `exists_theorem_one_of_valid`, in the cost model; polynomial in \(n\) and \(1/\eta\) for fixed \(\epsilon\) and \(q\ge2\) |
| Theorem 2 | exponent \(\omega+2+o(1)\) for frustration-free chains | imprecise | the printed proof uses Lemma 9 with a radius that is too small; see `docs/paper-gaps/lvv13_trimming_radius.tex`. No statement about the exponent is formalized |
| Lemma 4 and corollary | simulation of adiabatic computation | missing | Lemma 4 is quoted. The corollary is Theorem 1 for the final Hamiltonian |

## Preliminaries

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| Lemma 5 | overlap from the energy | proved | `Entropy.sq_norm_inner_ge_of_gap`, `Entropy.norm_inner_ge_of_gap` |
| Lemma 6 | overlap through a common vector | proved | `one_sub_two_mul_add_le_norm_inner` |
| Lemma 7 | expectation values in nearby vectors | proved | new: `norm_inner_toEuclideanLin_self_sub_le_of_overlap` |
| Lemma 8 | Eckart–Young | proved | `IsTrimmingProjection.norm_inner_le_re_inner_normalized` |
| Lemma 9 | trimming to rank \(D/\eta\) costs at most \(\eta\) of the overlap | wrong | rank \(D/\eta^2\) is needed: `docs/paper-gaps/lvv13_trimming_radius.tex`. Substitute: `IsTrimmingProjection.norm_inner_sub_le_norm_inner_leftApply` |
| Lemma 10 | the trimmed ground vector, one cut | proved | TNLean: `exists_aklv_sharp_physical_per_cut_approximation`, with Lemma 8 |
| Lemma 11 | \(\epsilon\le1\) | proved | `BondInteraction.gap_le_one_of_nonneg_of_le_one`; for a degenerate ground space `BondInteraction.gap_le_one_add_log_div_log` |
| Lemma 12 | energy \(\epsilon_0+25\sqrt\eta\) after trimming | proved | new: `IsTrimmingProjection.re_inner_normalized_le_twentyFive_mul_sqrt` |
| Definitions 1–5 | matrix product states and operators, support set, boundary contraction | proved | TNLean: `IsOpenMPS`, `IsOpenMPO`, `IsViable` and the coordinates of `BoundaryState/Gluing` |

## Algorithm for a unique ground state

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| 5.1 | extension of the support set | proved | TNLean: the extension step of `GroundStateAlgorithm/SuccessiveStep` |
| Lemma 13 | energy after gluing | proved | `re_trace_gluing_le_with_objective_slack` |
| 5.2.2 | a net of boundary contractions of size independent of \(n\) | narrower | TNLean: `exists_finset_boundary_traceNorm_net`; the net exponent differs, see <https://sirui-lu.com/TNLean/paper-gaps/lvv13_constant_bond.pdf> |
| Lemma 14 | truncation lemma, \(100\cdot2^{-t/20}\) | proved | `BondInteraction.norm_groundState_highProjection_le_exp` with \(2e^{-(t-20)/8}\); this implies the printed bound for \(t\ge0\) together with the trivial bound 1 |
| Lemma 15 | a witness of constant rank and small energy on the right | narrower | TNLean: `exists_trimmed_witness_chain`, which gives the rank and the energy; the cutoff of the right energy is used in another form |
| Lemma 16 | the leading eigenvector is a witness | proved | TNLean: `exists_leading_eigenvector_chain`, `ManyBody.ChainInteraction.exists_boundary_minimizer_leading_vector_of_isViable`; the matrix statement is `PosSemidef.exists_eigenvector_of_re_trace_mul_le` |
| Lemma 17 | bond truncation | narrower | TNLean: `GroundStateAlgorithm/SizeBondTrimming` with `exists_bond_trimming_reference`, overlap \(47/48\) and the corrected radius. The printed \(p_2=1000n\cdot2^{\tilde O(\cdot)}\) rests on Lemma 9 |
| (19) | the Gaussian filter as an integral | proved | `GaussianFilter.gaussianIntertwiner_shift_eq_cfc` |
| Lemma 18 | energy after the filter | proved | new: `GaussianFilter.re_inner_normalized_gaussianIntertwiner_le` |
| Lemma 19 | the filter is approximated by an operator of polynomial bond dimension | narrower | TNLean: `huangFilterApproximant_spec`, `exists_huangFilter_bond_polynomial`, for the errors used in Theorem 1; the quadrature is `Spectral/Filter/Gaussian/Quadrature` |
| 5.4 | error reduction of the support set | proved | TNLean: `isViable_errorReductionSet_gaussianFilterFactors` |
| 5.5 | a sequence of approximations of precision \(c/2^j\), bond dimension \(n^{1+o(1)}/\eta\) | imprecise | rests on Lemma 9; the argument gives \(n^{2+o(1)}/\eta^2\). The library reaches precision \(\eta\) in one step |
| 5.5 | a grid of trial energies | proved | TNLean: `huangEnergyMesh_accuracy` |

## Frustration-free chains

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| Lemma 20, (23) | detectability lemma for any order | proved | `re_inner_sum_complementProd_le`; on the chain, TNLean: `re_inner_physicalDetectability_le` |
| (24) | contraction on the complement of the ground vector | proved | `norm_sq_complementProd_le`; on the chain, TNLean: `norm_sq_physicalDetectability_le_of_gappedGroundState` |
| Lemma 21 | a power of the product has energy at most \(\eta'\epsilon\) and bond dimension \((\eta'\epsilon)^{-O(1/\epsilon)}\) | missing (s) | follows from (23), (24) and the rank bound of a product |

## Degenerate ground states

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| Lemma 22 | matrix product approximation of every ground vector | proved | TNLean: `exists_physical_dg_normalized_isOpenMPS_approximation`, `exists_physical_dg_orthonormal_mps_basis` |
| Theorem 3 | deterministic algorithm for two ground vectors | missing | TNLean: has a randomized algorithm for any degeneracy, `exists_dgAlgorithmProgram_valid_oracle_spec`, after arXiv:1602.08828 |
| Theorem 2, degenerate | the same exponent | not an assertion | announced without proof |
| Lemma 23 | a low-energy vector is near a ground vector | proved | new: `exists_ground_vector_sq_norm_inner_ge` |
| Lemma 24 | the trimmed ground vector, one cut | proved | TNLean: `exists_aklv_sharp_physical_per_cut_approximation` for one ground vector; for a degenerate ground space, the ranks of Lemma 22 with Lemma 8 |
| Lemma 25 | energy in the span of two vectors | proved | new: `re_inner_toEuclideanLin_add_le` |
| Lemma 26 | truncation lemma | proved | `BondInteraction.norm_groundState_highProjection_le_exp` is stated for any eigenvector |
| Lemma 27 | two witnesses of small energy | missing |  |
| Lemma 28 | the two convex programs find two vectors | missing |  |
| Lemma 29 | bond truncation of both | missing | the printed \(p_2=10000n\cdot2^{\tilde O(\cdot)}\) rests on Lemma 9 |

## What follows

Every lemma of Section 4 is now proved, except Lemma 9, which is false as printed. The main gap is
the deterministic algorithm for degenerate ground states, Section 7. Lemma 21 is short; it belongs
to TNLean, where the matrix product operators are.
