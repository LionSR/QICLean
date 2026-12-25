# The assertions of arXiv:1309.0816 against the library

Kliesch, Gogolin, Kastoryano, Riera and Eisert, *Locality of temperature*
(`locality_of_T_v4.tex`, lines 153–1720), compared with the signatures of QICLean. Numbers in the
first column are source lines. Names are relative to `ManyBody`.

**How far this was checked.** The source was read once in full. For the entries called proved the
signature or the docstring was read; only the results on 476–478 and 677–704 were compiled for this
comparison. For the entries called missing, names and docstrings were searched with several
keywords, so an unusual name can have been overlooked. "(s)" marks work estimated at a few hundred
lines or fewer; the estimates are untested.

| Part | Proved | Narrower | Missing | Wrong or imprecise | Not an assertion |
|---|---|---|---|---|---|
| Perturbation formula and main results | 5 | 6 | 4 | 3 | 3 |
| Generalized covariance | 5 | 1 | 1 | 2 | 1 |
| Fermions | 0 | 0 | 2 | 0 | 0 |
| Proofs | 11 | 2 | 1 | 4 | 0 |
| total | 21 | 9 | 8 | 9 | 4 |

## Conventions of the comparison

- The library has a finite family of terms with supports in a finite set of sites, of any
  dimensions. All results are for spin systems. The fermionic versions are counted as missing.
- Two conditions on the temperature replace the printed one, because the printed proof does not
  count the terms next to a cluster: \(\alpha(e^{4|\beta|J}-1)<1\), or a condition that counts these
  terms. "Narrower" refers to this unless stated otherwise. For two-site terms on a chain the
  printed range holds. See `docs/paper-gaps/kgkre14_cluster_boundary_cost.tex`.
- For chains with finite range, `Interaction.exists_norm_gibbs_covariance_chain_le` gives decay of
  the ordinary covariance at every temperature. The source does not state it.

## Perturbation formula and main results

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 259–282 | generalized covariance and the perturbation formula | proved | `generalizedCovariance`, `trace_gibbsState_sub_eq_integral_generalizedCovariance` |
| 338–351 | truncation formula and the factorization of the truncated state | proved | `Interaction.trace_truncated_sub_eq_integral`, `regionMatrix_gibbsState_place` |
| 353–366 | small covariance near the boundary allows truncation | proved | `Interaction.norm_trace_gibbsState_sub_truncated_le_of_covariance_le` |
| 353–366 | the converse, "if and only if" | not an assertion | stated informally, without quantities |
| 382–398 | distance and growth constant | proved | `connectingDist`, `termsDist`, `HasGrowthConstant` |
| 399–402, 735–738 | growth constants of lattices: \(\alpha\le2De\), \(\alpha\le((2R+1)^D-1)e\) | narrower | `hasGrowthConstant_of_degree_le_exp`: \(e\Delta\) if every support meets at most \(\Delta\) others. This is the printed constant for hypercubes, where \(\Delta=(2R+1)^D-1\). For the bonds of the cubic lattice \(\Delta=4D-2\), which gives the printed \(2De\) only for \(D=1\) |
| 736 | an animal of size \(m\) corresponds to a lattice animal of size \(m-1\) | imprecise | several trees belong to one animal; the resulting bound is not affected |
| 412–431 | exponential clustering | narrower | `Interaction.norm_generalizedCovariance_le`, `Interaction.norm_generalizedCovariance_le_of_hasClusterWeight` |
| 444–446 | trace norm from expectation values | proved | `traceNorm_regionMatrix_gibbsState_sub_le` |
| 460–472 | locality of temperature | narrower | `Interaction.traceNorm_regionMatrix_gibbsState_sub_truncated_le` and the version `_of_hasClusterWeight` |
| 476–478 | expectation values are stable against distant perturbations | narrower | `Interaction.traceNorm_regionMatrix_gibbsState_sub_le_of_eqOn`, for perturbations by terms of the same bounded strength |
| 484–486 | local expectation values can be computed efficiently | missing | no statement about running time |
| 506–509 | the results hold for fermions | missing | see the fermionic part below |
| 523–527 | \(1/(\beta^*J)\approx24.58\) on the square lattice | missing (s) | the arithmetic with \(\alpha=4e\) is correct on paper |
| 523–536 | comparison with the Ising model, with iron and with the Mermin–Wagner theorem | not an assertion | quoted or physical interpretation |
| 541–554 | thermalization and the foundations of statistical mechanics | not an assertion | quoted |
| 556–601 | approximation by a matrix product operator | narrower | `Interaction.exists_productForm_traceNorm_gibbsState_sub_le` and the version `_of_hasClusterWeight` |
| 567 | the size \(d^{2N(L)}\) of the tensors | imprecise | the printed argument does not give it; the library has index sets of size at most \((2^{M_x}+1)d_x^2\) |
| 603–639 | the tensor size needed for error \(\epsilon\), polynomial for \(D=1\) | narrower | `Interaction.exists_productForm_traceNorm_gibbsState_sub_le_epsilon`, `Interaction.exists_productForm_traceNorm_gibbsState_sub_le_epsilon_chain`, with the library's index sets and conditions on the temperature |
| 606 | "\(L\) must be at least" | imprecise | the value is sufficient; no lower bound is proved |
| 614–616 | expectation values in the product form can be computed in polynomial time | missing | no statement about running time |

## Generalized covariance

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 671–675 | the end points are the ordinary covariance | proved | `generalizedCovariance_one`, `generalizedCovariance_comm` |
| 677 | it vanishes for product states and disjoint supports | proved | `generalizedCovariance_kronecker`, for full rank |
| 678 | the continuous version vanishes for pure states | narrower | only the trace identity from which it follows, `Matrix.trace_vecMulVec_mul_mul_vecMulVec_mul`: every positive power of a rank-one projection is the projection. `generalizedCovariance` is defined for full rank |
| 680 | \(\lvert\operatorname{cov}^\tau_\rho(A,A')\rvert\le\lVert A\rVert\,\lVert A'\rVert\) | proved | `norm_generalizedCovariance_le`, by another argument |
| 682–699 | the printed proof of this bound | wrong | it uses \(\lVert A-\operatorname{Tr}(\rho A)\rVert=\lVert A\rVert\). For \(A=\operatorname{diag}(1,-1)\) and \(\rho=\operatorname{diag}(0,1)\) the two sides are 2 and 1. In 695 the norm \(\lVert\rho^\tau\rVert_{1/(1-\tau)}\) should be \(\lVert\rho^{1-\tau}\rVert_{1/(1-\tau)}\) |
| 701 | \(\tau\mapsto\operatorname{cov}^\tau(A,A)\) is convex | imprecise | true for Hermitian \(A\): `convexOn_re_generalizedCovariance_self`. For \(\rho=\operatorname{diag}(p,1-p)\), \(p\ne\frac12\), \(A_{12}=1\), \(A_{21}=-1\), and zero diagonal it is strictly concave |
| 703 | \(\tau\mapsto\operatorname{cov}^\tau(A,A')\) is not convex in general | proved | `exists_not_convexOn_norm_generalizedCovariance` |
| 704 | whether \(\lvert\operatorname{cov}^\tau(A,A')\rvert\) is convex | not an assertion | posed as open. The answer is no, `exists_not_convexOn_norm_generalizedCovariance`: \(\rho=\operatorname{diag}(p,1-p)\), \(A=a\sigma_z+b\sigma_x\), \(A'=a\sigma_z-b\sigma_x\) give \(4a^2p(1-p)-b^2(p^\tau(1-p)^{1-\tau}+p^{1-\tau}(1-p)^\tau)\), which is strictly concave, and positive for large \(a/b\) |
| 709 | symmetry under exchange of the observables and \(\tau\mapsto1-\tau\) | proved | `generalizedCovariance_comm` |
| 711–716 | the symmetrized covariance gives the same integral | missing (s) | |

## Fermions

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 743–812 | truncation formula, locality and factorization for even operators | missing | `Interaction` uses `supportedOperators`; there is no version for a local net |
| 1036–1072 | clustering for fermions | missing | the exchange of two copies needs the parity |

## Proofs

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 834–845 | derivative of the Gibbs state | proved | `hasDerivAt_trace_gibbsState_mul`, `continuous_generalizedCovariance_segment` |
| 931–935 | trace with the exchange operator | proved | `Matrix.trace_swapMatrix_mul_kronecker` |
| 943–968 | the covariance on two copies | proved | `ClusterExpansion.trace_doubled_eq`, `ClusterExpansion.trace_re_exp_sum_doubled` |
| 981–1004 | no contribution without a connecting cluster | proved | `thermalCovarianceNumerator_eq_zero_of_noLargeCluster` |
| 1013–1017 | the bound before the final estimate | narrower | `Interaction.norm_generalizedCovariance_le_exp_sub_one` |
| 1021–1024 | the threshold \(L_0\) | imprecise | the first line has \(\ln(2\beta J)\) for \(\ln(\alpha y(2\beta J))\); the final formula is correct |
| 898–915, 1105–1121 | truncated cluster expansion | narrower | `ClusterExpansion.norm_thermalCovarianceNumerator_le`, `ClusterExpansion.norm_trace_mul_exp_sub_truncatedExp_le` |
| 1123 | \(Z[\tilde H]/Z\) can grow exponentially | missing (s) | \(H=0\) is an example |
| 1126 | formula for \(\rho(\beta,L)\) | proved | `ClusterExpansion.truncatedExp` |
| 1153–1165 | absolute convergence | proved | `ClusterExpansion.hasSum_words_clusterPart`, `ClusterExpansion.hasSum_truncatedExpTerm` |
| 1249–1259 | alternating sum over sets of clusters | proved | in another form: `ClusterExpansion.ite_noLargeCluster_eq_sum`, `ClusterExpansion.truncatedExp_eq_sum` |
| 1288–1296 | removing terms from the exponential | imprecise for \(\beta<0\) | the factor \(e^{\lvert\beta\rvert H_G}\) should be \(e^{\beta H_G}\): take \(H=H_G=-1\). The bound by norms is `ClusterExpansion.re_trace_exp_sub_sum_sub_sum_le` |
| 1314–1323 | the sum over words with a given set of letters | proved | `ClusterExpansion.sum_words_contain_avoid` |
| 1379–1393 | factorization of \(\rho(G)\) over the clusters | proved | `ClusterExpansion.clusterOp_biUnion`, `ClusterExpansion.commute_clusterOp` |
| 1455–1470 | \(\lVert\rho(G)\rVert_1\le Z\,y(\beta J)^{\lvert G\rvert}\) | wrong | the terms next to \(G\) are not counted; counterexample in the gap note. The factor \(e^{-\beta\tilde H}\) is printed twice in 1463. Substitutes: `ClusterExpansion.norm_trace_mul_clusterPart_le_pow` and the bounds by a cluster weight |
| 1590–1615 | the sum over families of \(m\) animals | proved | `ClusterExpansion.norm_sum_nonempty_admissible_le`, `ClusterExpansion.norm_le_exp_sum_largeConnected_sub_one` |
| 1621–1659 | the bound of the terms \(\rho_m\) | not proved in the source | it rests on the bound of 1455–1470. In the shifted form the library bounds the sum over all \(m\) |
| 1666–1720 | the terms \(\rho_m\) as alternating sums | proved | in another form: `ClusterExpansion.ite_noLargeCluster_eq_sum` |

## What follows

The theorems of the source are proved on a smaller range of temperatures, and the reason is an
error of the source that the gap note records. The largest omission is the fermionic part. The
statements on 399–402 and 603–639 are short and independent of it. Those on 476–478 and 677–704
were added together with this comparison; see
`docs/paper-gaps/kgkre14_generalized_covariance.tex`.
