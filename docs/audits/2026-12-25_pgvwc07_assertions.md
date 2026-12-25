# The assertions of quant-ph/0608197 against the library

Pérez-García, Verstraete, Wolf and Cirac, *Matrix Product State Representations*
(`Papers/quant-ph_0608197/MPSarchive.tex`, lines 60–2270), compared with the signatures of TNLean
and QICLean. Numbers in brackets are source lines. Names without a library are in TNLean, relative
to `MPSTensor` or complete; "QICLean" marks the others.

**How far this was checked.** The source was read once in full. For the entries called proved the
statement of the main declaration was read and its hypotheses compared; nothing was compiled for
this comparison. For the entries called missing, names and docstrings of both libraries were
searched with several keywords, so a result under an unexpected name can have been overlooked.
Entries marked (n) rest on a numerical test of small cases, not on a proof. "(s)" marks work
estimated at a few hundred lines or fewer; the estimates are untested. An entry can bundle the parts
of one argument. The entries on canonical forms, gaps and ground spaces overlap
`2026-12-25_review_assertions.md`; estimates there are not repeated.

| Part | Proved | Narrower | Missing | Wrong or imprecise | Not an assertion |
|---|---|---|---|---|---|
| Section 2: definitions, examples, finitely correlated states | 5 | 7 | 1 | 2 | 0 |
| Section 3: canonical forms | 10 | 0 | 3 | 4 | 0 |
| Section 4: parent Hamiltonians, gap, sequential generation | 10 | 0 | 1 | 0 | 0 |
| Section 5: simulation | 3 | 2 | 6 | 0 | 2 |
| Appendix | 3 | 0 | 2 | 2 | 0 |
| total | 31 | 9 | 13 | 8 | 2 |

## Section 2: definitions, examples, finitely correlated states

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 60–235 | every state is an open-boundary matrix product state, bond dimension the largest cut rank | proved | `hasOBCRep_iff_cutRank_le` |
| 240–248 | expectation values of product operators as traces of products of `E_S` | narrower (s) | `mpvExpectation_piKronecker_const_eq_trace_div`: one tensor and the same operator at every site |
| 263–285 | a completely positive map with a fixed density defines a translation-invariant state on the infinite chain | narrower | `quasiLocalExpectation`, `stationaryBlockDensity`: purely generated states only |
| 287–289 | purely generated states are weakly dense in the translation-invariant states | missing | |
| 290–294 | ergodic if and only if the eigenvalue 1 of `E` is nondegenerate | wrong or imprecise | see below; no counterpart for the corrected statement |
| 295–299 | unique ergodic decomposition; an ergodic state is an average of `p` periodic states | narrower | `periodic_cyclic_sector_shift_and_average`, `directSum_faithful_stationary_of_periodic_weights`: the averages, without uniqueness or extremality |
| 299–301 | pure if and only if purely generated with trivial peripheral spectrum | narrower | `isPureQuasiLocalState_iff_hasComplementaryFixedPointGap_of_isMinimalAuxiliaryDim`: the state is assumed purely generated, with minimal auxiliary dimension |
| 301–309 | exponential clustering of such states, with rate `\|ν₂\|` | narrower (s) | `connectedCorrelator_eq_trace_transfer_tracelessPart`, `correlation_length_bound`: the second assumes one-site injectivity; the two are not combined. The printed rate needs a power of the distance if `ν₂` has a Jordan block |
| 326–329 | gapped Hamiltonians are approximated by frustration-free ones of range `O(log N)` | narrower | QICLean `ManyBody/Hamiltonian/Constraint/PositiveConstraints`: positive terms with approximate locality; the statement with a range `O(log N)` was not located |
| 331–337 | every such state has a frustration-free parent Hamiltonian of range about `2 log D / log d` | narrower | `parentHamiltonian_unique_gs` and Section 4 for every range above the injectivity length; the value of that length is the generic claim [898–903] |
| 340–350 | AKLT state and its Hamiltonian | proved | `akltHamiltonian_eigenspace_eq_mpvSubmodule`; for the matrices see below |
| 351–373 | Majumdar–Ghosh state | proved | `majumdarGhosh_mpv_eq_pairCovering`, `majumdarGhoshHamiltonian_eigenspace_eq_span` (even `N ≥ 4`) |
| 377–389 | cluster state | proved | `clusterSource_hamiltonian_eigenspace_eq_mpvSubmodule` |
| 374–376 | GHZ and Néel states | proved | `ghzB_mpv`, `neelTensor_isPeriodic` |
| 390–397 | W state: site-dependent matrices with `D = 2`; none that are translation invariant | wrong or imprecise | the first part is `wTensor_openState_eq_wIndicator`; the second fails for `N = 2, 3`, see below |

## Section 3: canonical forms

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 431–443 | Theorem 1: canonical form with open boundaries | proved | `exists_isCanonicalForm_of_cutRank_le` |
| 451–458 | its uniqueness; `Λ` holds the eigenvalues of the reduced states; the ranks are minimal | proved | `exists_unitary_gauge_of_coeff_eq`, `nonzero_eigenvalues_regionState_eq`, `exists_isCanonicalForm_iff_cutRank_le` |
| 461–522 | Theorem 2: all open-boundary representations from the canonical one | proved | `exists_canonical_coeff_eq_rectangular_maps` |
| 620–649 | Theorem 3: site-independent matrices, bond dimension `ND` | proved | `exists_mpvState_eq_iff_cyclic_invariant`, `pgvwc07_site_independent_matrices` |
| 612–619 | a reflection-symmetric state has `A_i = A_iᵀ`, a real state has real `A_i`, after doubling `D` | missing (s) | |
| 715–730 | for `N = 2` diagonal matrices give the same state | missing (s) | |
| 742–763 | Theorem 4: canonical form of a translation-invariant tensor | proved | `exists_pgvwc07_normalized_exact_form_after_rescaling_allow_empty`; `pgvwc07_ti_canonical_form_scope.tex` |
| 849–880 | Theorem 5: decomposition into `p` periodic states | proved | `pgvwc07_unital_stateVector_decomposition`; `pgvwc07_periodic_decomposition_scope.tex` |
| 896–898 | injectivity persists for larger lengths | proved | `isNBlkInjective_of_le_of_canonical` |
| 898–903 | generic tensors are injective from `L ≥ 2 ln D / ln d`; rigorous for `d = D = 2` | missing | (n) holds for random tensors with `d = 2, 3` and `D ≤ 7`; the case `d = D = 2` is (s) |
| 907–949 | condition C1 excludes several blocks; the cut ranks are `D²` | proved | `not_isNBlkInjective_of_ne`, `cutRank_mpv_eq_of_canonical` |
| 987–993 | Theorem 6: limit of the spectrum of half a chain | proved | `tendsto_halfChainEigenvalues_of_pgvwc07_canonical_c2`, `exists_halfChainSpectrumLimit_of_c2` |
| 987–993 | the correction is of order `|ν₂|^L` | wrong or imprecise | `pgvwc07_half_chain_spectrum_conventions.tex` |
| 1002–1015 | Theorem 7: the canonical form is unique up to a unitary | wrong or imprecise | corrected by a phase `ξ`, `ξ^N = 1`: `pgvwc07_uniqueness_of_canonical_form` |
| 1022–1058 | the two lemmas of its proof | proved | `pgvwc07_chainCoeff_combination_spec`, `kronecker_one_intertwines_iff_kroneckerSlice_intertwines` |
| 1127–1131 | `O(D⁸)` equations with `O(D⁴)` unknowns | wrong or imprecise | see below |
| 1154–1176 | Theorem 8: the canonical form from quadratic equations | wrong or imprecise | corrected: `exists_quadraticSolution_canonicalOBCWindow`, `exists_unitary_phase_of_same_state`; `pgvwc07_quadratic_reconstruction_phase.tex`, `pgvwc07_intertwiner_chain_off_by_one.tex` |

## Section 4: parent Hamiltonians, gap, sequential generation

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 1195–1237 | Theorem 9: unique ground state with open boundaries | proved | `ker_varyingPhysicalParentHamiltonian_eq_span`; `pgvwc07_open_parent_domain.tex` |
| 1240–1289 | Theorem 10 and its lemma: unique ground state on the ring | proved | `parentHamiltonian_unique_gs`, `span_range_evalWord_mul_nonzero_mul_evalWord_eq_top` |
| 1346–1408 | the words of length `3(b-1)(L₀+1)` span the block-diagonal matrices | proved | `wordTupleSpanTop_of_ge_of_isNBlkInjective`; "different" is read as not gauge-phase equivalent, `pgvwc07_direct_sum_input.tex` |
| 1407–1422 | Theorem 11: a degenerate ground space contains every block | proved | `PGVWC07CanonicalFormData.toEuclideanLin_hamiltonian_translationInvariant_blocks_eq_zero`, `blockCount_le_finrank_ker_…` |
| 1424–1458 | Theorem 12: the ground space is the span of the blocks | proved | `ker_parentHamiltonian_toTensorFromBlocks_eq_of_isNBlkInjective` |
| 1462–1466 | the gap as the largest `γ` with `H² ≥ γH` | proved | QICLean `quadraticForm_sq_ge_of_forall_hasEigenvalue` |
| 1467–1480 | regrouping into a 2-local interaction, `H ≤ H̃ ≤ 2H`, `h̃ ≥ γ(1 - P)` | missing (s) | not found as a statement; the printed sum has one term too many for an open chain of `m` blocks |
| 1483–1489 | Knabe's criterion | proved | QICLean `quadraticForm_sum_projections_of_cyclic_knabe_nearest_neighbor`; `ManyBody.Interaction.exists_isGapped_translationInvariant_of_nearestNeighbor` |
| 1490–1510 | the parent Hamiltonians have a gap | proved | `exists_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_of_isNBlkInjective` |
| 1525–1579 | sequential generation with an ancilla, probabilistic and deterministic | proved | `isProbabilisticallyGenerated_iff`, `isDeterministicallyGenerated_iff`, `…_iff_exists_transition`; least resources `isLeast_…` |
| 1580–1620 | sequential generation without an ancilla | proved | `is…WithoutAncilla_iff`; `pgvwc07_sequential_no_ancilla_two_sites.tex` |

## Section 5: simulation

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 1622–1649 | motivation, renormalization group | not an assertion | |
| 1650–1668 | close local reduced states give a large global overlap, `‖ψ_ex - ψ_appr‖² ≤ Nδ/Δ` | missing (s) | needs a normalization, see below; ingredient QICLean `IsGapped.mul_norm_sq_le_re_inner` |
| 1782–1795 | truncation error at most `2 Σ ε_k` | proved | `norm_sequentialTruncation_leadingEigenprojection_sub_sq_le`: `Σ ε_k` for the unnormalized vector |
| 1796–1812 | the tail bound by the Rényi entropy, `α < 1` | proved | QICLean `one_sub_kyFanNorm_le_of_renyiEntropy_le`; combined in `exists_normalized_isOpenMPS_of_renyiEntropy_le` |
| 1813–1838 | critical chains: `D` grows polynomially in `L` | narrower | `isEfficientlyApproximableByMPS_of_renyiEntropy_le`: logarithmic Rényi entropy is a hypothesis; the printed exponents and the entropy of critical chains, which the source quotes, are not stated |
| 1839–1851 | `α ≥ 1` is not sufficient; linear von Neumann entropy excludes approximation | proved | `AreaLaw/EntropyScaling/QutritFamily`, `VonNeumannObstruction` |
| 1852–1902 | description of variational algorithms | not an assertion | |
| 1921–1927 | expectation values, sampling and storage need polynomial resources | missing | no cost model for contractions |
| 1928–1931 | a gate on neighbouring sites raises the bond dimension by at most `d²` | narrower | QICLean `Layer.cutRank_kraus_mulVec_le`, `cutRank_mulVec_le_of_mem_supportedOperators`: the rank, without the cost of the update |
| 1932–1938 | a gate at distance `l` is `2l - 1` neighbouring gates; at most `4L` per qubit | missing (s) | |
| 1941–1955 | measurement-based computation on states of polynomial `D` is classically simulable | missing | complexity statement |
| 1956–1968 | the same for circuits, in particular with `O(log N)` gates over each line | missing | complexity statement |
| 1969–1978 | contraction of tensor networks is `♯P`-complete | missing | quoted by the source |

## Appendix

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 2094–2100 | an example with `L₀ ~ D²` | missing (s) | (n) `L₀ = D² - D` for `D = 2, …, 8` |
| 2101–2111 | the two conjectures: injectivity at a length `O(D²)` | proved | QICLean `Kraus.wielandtIndex_le_shitov`: `D² + 2D - 3` |
| 2115–2133 | with an invertible matrix the length `D²` suffices | proved | `wordSpan_eq_top_of_isNormal_of_mem_wordSpan_one_of_isUnit`: `D² - r + 1`, `r` the dimension of the span of the matrices |
| 2134–2143 | the same after blocking two sites if a matrix is Hermitian | wrong or imprecise | the argument uses `Σ A_i² = 1`, so all matrices Hermitian; that case is missing (s) |
| 2158–2170 | the W state with diagonal matrices of size `N + 1` | missing (s) | |
| 2182–2225 | a translation-invariant representation of the W state needs `D ≥ O(N^{1/3})` | proved | `lt_periodic_wState_poly_bound`, without a conjecture; `rmp_w_state_ti_bound.tex` |
| 2245–2268 | the bond dimension of exact ground states is independent of `N` or larger than `O(N^{1/3})` | wrong or imprecise | see below |

## Source errors and imprecisions

- **[290–294] Ergodicity.** The condition is sufficient, but it is necessary only for a minimal
  representation. With two copies of one tensor, `A_i ⊕ A_i`, the state is unchanged and the
  eigenvalue 1 is degenerate.
- **[340–350] AKLT.** The printed matrices `σz, √2 σ⁺, -√2 σ⁻` belong to the basis in the order
  `0, +, -`. (n) At `N = 5` this order gives the ground energy; the order `+, 0, -` does not.
- **[390–397] W state.** For `N = 3` the matrices `A₀ = diag(1, -1)` and
  `A₁ = ((1/2, 1), (-1/12, 1/2))` give the W state exactly: the traces of `A₀³`, `A₀A₁²`, `A₁³`
  vanish and that of `A₀²A₁` is one. (n) For `4 ≤ N ≤ 7` a numerical search found no
  representation with `D = 2`. `not_isPeriodicWState_of_lt` excludes one tensor for all lengths; the
  statement for one length `N ≥ 4` is missing.
- **[1127–1131] Number of unknowns.** The matrices `Y_j, Z_j` have size `D² × D²` and there are
  `O(D⁴)` of them, which makes `O(D⁸)` unknowns. This is a count from the text, not a formal
  statement.
- **[1650–1668] Overlap.** No normalization of `h`, no norm on the reduced states and no choice of
  phase are given. With terms `0 ≤ h ≤ 1`, the trace norm, and a nonnegative overlap `o`, the
  energy difference is at most `(N-1)δ/2` and at least `Δ(1 - o²)`. Since
  `‖ψ_ex - ψ_appr‖² = 2(1 - o)`, the printed bound follows.
- **[2245–2268] Dichotomy.** As printed the theorem speaks of any exact ground state. For the
  ferromagnet the ground space contains sums of about `log N` different product states, whose bond
  dimension is about `log N`: neither bounded nor of order `N^{1/3}`. The proof shows something
  else: below the threshold the *same* matrices give ground states for all larger `N`. This is
  `boundary_eq_zero_of_toEuclideanLin_hamiltonian_translationInvariant_eq_zero`, whose spanning
  hypothesis comes from the direct-sum lemma. For a unique ground state see
  `eventually_fixed_mps_or_prime_length_bound` and
  `spwc10_ground_state_dichotomy_quantifiers.tex`; that note has the exponent `1/5`, and whether the
  proved bound `D² + 2D - 3` improves it to `1/3` was not examined. No note on the present theorem
  was found.
- **Theorems 6, 7 and 8** are treated in the notes named in the tables.

## Candidates for work

1. Small and independent: overlap bound [1650–1668], regrouping [1467–1480], product expectation
   values with different operators and tensors [240–248], reflection-symmetric and real matrices
   [612–619], W state with diagonal matrices [2158–2170], diagonal matrices for `N = 2` [715–730],
   Hermitian matrices [2134–2143], long-range gates [1932–1938].
2. A note on the dichotomy [2245–2268] with the counterexample, and the corrected theorem from the
   two existing lemmas.
3. Larger: ergodic decomposition and extremality for finitely correlated states; exponential
   clustering without one-site injectivity.
4. Not proposed: the complexity statements, `♯P`-completeness, the entropy of critical chains, weak
   density.
