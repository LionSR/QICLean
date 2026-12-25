# The assertions of arXiv:0704.3906 against the libraries

Wolf, Verstraete, Hastings and Cirac, *Area laws in quantum systems: mutual information and
correlations* (`MIPRL.tex`, lines 82–660), compared with the signatures of QICLean and TNLean.
Numbers in the first column are source lines. Names in TNLean are marked.

**How far this was checked.** The source was read once in full. For the entries called proved the
signature or the docstring was read; only the results on 212–234 and 481–510 were compiled for this
comparison. For the entries called missing, names and docstrings of both libraries were searched
with several keywords, so an unusual name can have been overlooked. "(s)" marks work estimated at a
few hundred lines or fewer; the estimates are untested.

| Part | Proved | Narrower | Missing | Wrong or imprecise | Not an assertion |
|---|---|---|---|---|---|
| Area laws | 8 | 1 | 1 | 1 | 3 |
| Correlations | 4 | 0 | 0 | 2 | 2 |
| Chains | 0 | 4 | 4 | 5 | 0 |
| Saturation | 3 | 1 | 1 | 1 | 1 |
| Appendix | 0 | 0 | 2 | 1 | 1 |
| total | 15 | 6 | 8 | 10 | 7 |

## Conventions of the comparison

- Regions are disjoint finite sets of sites of a finite system. Statements about infinite chains
  have no counterpart unless one is named.
- \(\lvert\partial A\rvert\) is a number of sites in the source. The library counts the terms or
  the bonds that cross the boundary.
- Logarithms are natural.

## Area laws

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 82–171, 209, 212 | the abstract, the introduction and the operational meaning | not an assertion | what is stated precisely is listed below; the rest is quoted |
| 199–207 | definition of the mutual information | proved | `mutualInformation`, `ManyBody.stateMutualInformation` |
| 212 | it is nonnegative | proved | `ManyBody.stateMutualInformation_nonneg` |
| 212 | it vanishes exactly for product states | proved | `ManyBody.stateMutualInformation_eq_zero_iff` |
| 213 | it does not increase when a part is discarded | proved | `Entropy.mutualInformation_monotone_tripartite`, `IsChannel.mutualInformation_tensorMapBoth_le` |
| 218–223 | Gibbs distributions of finite range are Markov fields | proved | `ManyBody.classicalGibbs_markov` |
| 230–234 | \(I(A:B)=I(\partial A:\partial B)\le H(\partial A)\le\lvert\partial A\rvert\log d\) for classical Gibbs distributions | proved | `ManyBody.stateMutualInformation_classicalGibbs_eq`, `ManyBody.stateMutualInformation_classicalGibbs_le` |
| 256–263 | \(I(A:B)\le\beta\operatorname{Tr}[H_\partial(\rho_A\otimes\rho_B-\rho_{AB})]\) | proved | `ManyBody.stateMutualInformation_gibbsState_le`; exact with a relative entropy: `ManyBody.stateMutualInformation_gibbsState_add_relativeEntropy` |
| 267–269 | \(I(A:B)\le2\beta\lVert h\rVert\lvert\partial A\rvert\) for two-site terms | imprecise | one site of \(\partial A\) can belong to several crossing terms, so \(\lvert\partial A\rvert\) has to count terms; the norm is the largest absolute value of an eigenvalue. In this form: `ManyBody.Interaction.stateMutualInformation_gibbsState_le_card` |
| 270–277 | at zero temperature critical systems violate the area law | not an assertion | quoted |
| 283–285 | a system that violates the classical bound is not classical | proved | the contrapositive of 230–234 |
| 310–320 | \(I(A:B)\le2\lvert\partial A\rvert\log D\) for mixed PEPS | narrower (s) | chains, in TNLean: `MPOTensor.mutualInfoChain_le_of_lpdoWitness`. The entropy bound for pure PEPS on every graph is `TNLean.PEPS.entropy_normalizedRegionReducedDensity_le_boundary` in TNLean; the mutual information of the mixed state is not stated |
| 322–328 | Gibbs states of commuting terms are mixed PEPS | missing | see the appendix |
| 332 | Gibbs states of local Hamiltonians are approximately mixed PEPS | not an assertion | quoted |

## Correlations

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 345 | the mutual information is a relative entropy | proved | `quantumRelativeEntropy_product_marginals` |
| 347 | \(S(\rho\Vert\sigma)\ge\frac12\lVert\rho-\sigma\rVert_1^2\) | proved | used in `Matrix.half_mul_traceNorm_sub_sq_le_mutualInformation` |
| 350–353 | correlations are bounded by the mutual information | proved | `Matrix.norm_correlation_sq_le_mutualInformation`, `ManyBody.norm_correlation_sq_le_stateMutualInformation` |
| 357–360 | small correlation functions in strongly correlated states | not an assertion | quoted: data hiding, expanders |
| 367–370 | the length \(\xi_M\) | imprecise | the condition \(I_L(R)<I_0(R)/2\) fails for every \(L\) if \(I_0(R)=0\), so a product state has \(\xi_M=\infty\). The library uses \(\le\) |
| 373 | \(I(A:BC)\le I(A:B)+2S_C\) | proved | `ManyBody.stateMutualInformation_union_le` |
| 376–381 | \(I_0\le4\lvert\partial A\rvert\xi_M\) | imprecise | the factor \(\log d\) is missing, and the shell has at most about \(\xi_M\lvert\partial A\rvert\) sites only for \(\xi_M\ll R\). In terms of the shell: `ManyBody.stateMutualInformation_le_four_mul_entropy`, `ManyBody.stateMutualInformation_le_card_mul_log` |
| 385–390 | critical systems can obey an area law | not an assertion | quoted |

## Chains

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 412–423 | finitely correlated states and their correlation length | narrower | pure states, in TNLean: `MPSTensor.correlation_length_bound` and `MPS/Transfer/Correlation/` |
| 424–426, 640–643 | \(\lVert\rho_{AB}-\rho_A\otimes\rho_B\rVert_1=O(e^{-L/\xi})\) | missing | the exponent \(\xi=-1/\ln\eta\) is attained only if the eigenvalues of modulus \(\eta\) have no Jordan blocks |
| 427, 649 | the channel has a purification with a factor \(dD^2\) | narrower (s) | the bound of the number of Kraus operators by the rank of the Choi matrix: `hasKrausRankLE_choiRank_of_cp`. The purification at every site is not stated |
| 432 | continuity of the entropy | narrower | `Entropy.abs_vonNeumannEntropy_sub_le`, with a larger constant |
| 436, 658 | the purified systems have dimension \(\delta=D^2\) | imprecise | this bounds the rank on each side of the cut; the joint support has dimension at most \(D^4\). Only the constant changes |
| 439 | \(I_L(R)\le\log(D)\,O(Le^{-L/\xi})\) | missing | |
| 442 | \(I_L(R)\) increases with \(R\) | wrong in general | see the example below |
| 442–445 | \(\xi_M\) is finite and related to \(\xi\) | missing | |
| 447–452 | ground states of frustration-free Hamiltonians are finitely correlated and obey the area law | wrong in general | the spin-1 chain of Bravyi et al., arXiv:1203.5801, is frustration-free with entropy of order \(\log n\) |
| 447–452 | classical Gibbs states and Gibbs states of commuting terms on chains are finitely correlated | missing | |
| 458–474 | the model of random singlets | imprecise | the state is not defined, and only averages are described. The mutual information is the number of singlets in units of \(2\log2\). No counterpart |
| 476–481 | if \(S_L=K-f(L)\) for a pure state, then \(I_L(R)\to f(L)\) | wrong | the shell of a chain consists of two intervals, so \(S_C\le2S_L\) and \(\liminf_R I_L(R)\ge2K-2S_L=2f(L)\), with equality when the two parts of the shell decouple. The value \(f(L)\) belongs to a cut into two half-lines |
| 481–483 | if the block entropy diverges, then \(I_L(R)\to\infty\) | narrower | `ManyBody.tendsto_stateMutualInformation_atTop_of_regionEntropy`, for sequences of pure states of finite systems |

The assertion on 442 fails for this translation-invariant state with finitely many correlated
sites. For every \(j\) take three bits, uniformly distributed on the triples of even parity, and
place one at each of the sites \(j-4\), \(j\), \(j+4\); a site carries three bits, one from each of
three triples. Two bits of a triple are independent, so a triple contributes \(\log2\) to
\(I(A:B)\) if all its sites lie in \(A\cup B\) and both regions occur, and nothing otherwise. For
\(L=2\) and an interval \(A\) of 1, 2, 3, 4, 5, 6 sites the number of contributing triples is
3, 6, 5, 4, 6, 8.

## Saturation

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 486–487 | in one dimension the area law means that the mutual information saturates | not an assertion | a reading of the area law |
| 494–497 | \(S(L)\) is concave | narrower | `ManyBody.regionEntropyOf_ringBlock_concave`, for every translation-invariant state of a finite ring; infinite chains are not treated |
| 499–506 | \(I(L)\) increases for \(L<N/2\) | proved | `ManyBody.stateMutualInformation_ringBlock_sub`, `ManyBody.stateMutualInformation_ringBlock_mono` |
| 507–510 | \(I(L-1)=I(L)\) forces equality in strong subadditivity | proved | `ManyBody.regionEntropyOf_ringBlock_eq_of_saturation` |
| 510–512 | states with equality are quantum Markov chains | proved | `Matrix.idTensor_partialTraceRightPetzChannel_traceC_ABC_eq_of_isSSAEquality`, `Matrix.exists_markovTripartiteBlockForm` |
| 513–515 | \((\mathrm{id}\otimes\tilde T)(\rho_{L-1})=\rho_L\) | imprecise | \(\tilde T\) acts on \(L-1\) sites, so the equation is \((\mathrm{id}\otimes\tilde T)(\rho_L)=\rho_{L+1}\) |
| 517–521 | such states of infinite chains are finitely correlated with \(D=d^{L-1}\) | missing | |

## Appendix

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 549–566 | definition of pure and mixed PEPS | not an assertion | |
| 568–595 | the PEPS tensor of a Gibbs state of commuting two-site terms, \(D=d^2\) | missing | in 579, \(\eta\) stands for \(\beta\) |
| 623–629 | formulas for \(\rho_A\) and \(\rho_{AB}\) | missing (s) | |
| 633–636 | \(\mathcal E^L=(1-c\eta^L)\varrho\operatorname{tr}+c\eta^L\mathcal E'\) with a channel \(\mathcal E'\) and a constant \(c\) | wrong in general | \(c\) depends on \(L\) if an eigenvalue of modulus \(\eta\) has a Jordan block. The form also needs \(\varrho\) of full rank: if \(\varrho\) is singular, \(\mathcal E'\) need not be positive |

## What follows

The two area laws for quantum systems and the bound of correlations are proved. Missing are the
classical area law, the area law for mixed PEPS on general graphs, the representation of commuting
Gibbs states as mixed PEPS, and the exponential factorization of finitely correlated mixed states.
