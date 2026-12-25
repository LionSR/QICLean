# The assertions of arXiv:1109.1588 against the library

Michalakis and Zwolak, *Stability of frustration-free Hamiltonians* (`1109.1588v4.tex`, lines
90–737), compared with the signatures of QICLean and TNLean. Numbers in brackets are source lines.
QICLean names are relative to `ManyBody`; names in TNLean are marked.

**How far this was checked.** The source was read once in full. For the entries called proved the
signature or the docstring was read; only the results on [195–253] and [631] added together with
this comparison were compiled for it. For the entries
called missing, names and docstrings of both libraries were searched with several keywords, so an
unusual name can have been overlooked. "(s)" marks work estimated at a few hundred lines or fewer;
the estimates are untested.

| Part | Proved | Narrower | Missing | Wrong or imprecise | Not an assertion |
|---|---|---|---|---|---|
| Main theorem and its remarks | 4 | 1 | 0 | 1 | 0 |
| Assumptions and their consequences | 9 | 3 | 0 | 2 | 1 |
| Transformation | 6 | 2 | 1 | 2 | 0 |
| Relative bound and final argument | 3 | 1 | 0 | 0 | 0 |
| Discussion | 2 | 1 | 0 | 1 | 1 |
| total | 24 | 8 | 1 | 6 | 2 |

## Conventions of the comparison

- The source has a lattice \([0,L]^d\) with periodic boundary. The library has a finite graph whose
  spheres of radius \(r\) have at most \(K(r+1)^k\) sites, so \(k=d-1\) on the lattice, and terms
  that are positive semidefinite, of bounded range and bounded norm.
- The two parameters \(L^*\) and \(L-r\) of local topological order are replaced by one scale
  \(M\), and the number of sites is at most a power of \(M+1\).
- The gap of the perturbed Hamiltonian is a gap above a spectral projection of the dimension of the
  unperturbed ground space. This is how the source uses the word [613–626].
- Balls about sites and errors are written as \(\lVert A-E_B(A)\rVert\) with the normalized partial
  trace \(E_B\), in place of a decomposition into terms on larger and larger balls.

## Main theorem and its remarks

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 121 | constant range in place of range 1, positive terms in place of projections | proved | built into `exists_gap_stability` |
| 131 | the decay \((1+r)^{-(d+2)-\epsilon}\) of the perturbation suffices | narrower | `exists_gap_stability_of_hasPowerDecay`: decay \(q>d+m+1\) for local gaps of order \((r+1)^{-m}\), so the remark for \(m\le1\); see `docs/paper-gaps/mz11_perturbation_decay_rate.tex` |
| 134–136 | stability of the gap | proved | `exists_gap_stability`; for a unique ground state `exists_gap_stability_of_unique`, for all system sizes |
| 134–136, 618 | the theorem without a condition on \(L^*\) | imprecise | the proof needs \(L^*\) of the order of a power of \(L\) and says so only there. With a fixed \(L^*\) the error of the ground energies is not controlled |
| 92, 104 | extends the theorem for commuting projections | proved | `exists_band_stability_of_tqo` |
| 631 | the splitting of the ground energies decays faster than every power | proved | `exists_band_stability` |

## Assumptions and their consequences

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 165–172 | the projections \(P_B(\epsilon)\) | narrower (s) | only \(\epsilon=0\): `Interaction.regionGroundProjection_mul_of_subset`, `Interaction.HasLocalGap` |
| 168 | \(P_\Lambda(\epsilon)=P_0\) for \(0\le\epsilon\le\gamma\) | wrong at \(\epsilon=\gamma\) | \(P_B(\epsilon)\) contains the eigenvectors of energy \(\epsilon\) [162]; the condition is \(\epsilon<\gamma\) if \(\gamma\) is an eigenvalue |
| 193 | the Ising model in a weak uniform field is not stable | narrower | on a ring, in TNLean: `isingHamiltonian_add_field_unstable`, `eventually_not_exists_isingHamiltonian_add_field_patch` |
| 195 | the Ising model with a field at one site: global but no local topological order, not stable | proved | `exists_unstable_of_hasLocalGap`, on every connected graph |
| 91, 195 | local topological order is necessary for stability | not proved in the source | two examples show that a condition on local ground states is needed. The source itself notes that a stable \(H_0\) can violate the condition [197] |
| 197 | the condition generalizes TQO-1 and TQO-2 | proved | `Interaction.exists_compression_of_tqo`, `Interaction.hasLocalTQO_of_compression` |
| 197 | a path between two gapped frustration-free Hamiltonians with one ground space is gapped | proved | `IsGapped.convex_combination` |
| 199–203 | norms on the ground spaces of balls | proved | `Interaction.HasLocalTQO.norm_mul_regionGroundProjection_le`, constant \(\sqrt2\) in place of 2; \(P_{A(\ell)}P_A=P_{A(\ell)}\) holds without error for \(\epsilon=0\) |
| 211–215 | equivalence with the indistinguishability of local ground states | proved | `Interaction.HasLocalTQO.traceNorm_regionState_sub_le`, `Interaction.hasLocalTQO_of_traceNorm_regionState_sub_le`, up to a factor 2 as in the source's proof |
| 220–225 | area law from local topological order | proved | `Interaction.HasLocalTQO.regionEntropy_le_of_mem_zeroSpace` |
| 243 | for stabilizer Hamiltonians the error vanishes beyond a constant distance | proved | `Interaction.exists_compression_of_stabilizer`, under conditions on the generators that the toric code satisfies: `ToricCode.exists_compression`. Without them it is false: the Ising model |
| 243 | exponential decay gives a logarithmic correction to the area law | proved | `Interaction.HasLocalTQO.regionEntropy_le_log` |
| 251–253 | a chain with topological order and gap, without local gaps, not stable | proved | `exists_unstable_of_hasLocalTQO`: another interaction with the same properties, a weak field at every site of an Ising model |
| 254 | sums of projections without local gaps are not known | not an assertion | |
| 195 | under the condition, ground states differ only near the boundary | narrower | this is the condition `Interaction.HasLocalTQO` itself, read for the reduced states |

## Transformation

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 263 (i) | the filter fixes the Hamiltonian | proved | `heisenbergAverage_of_commute` |
| 264 (ii) | filtered operators commute with the ground projection | proved | `commute_filterIntegral` |
| 265 (iii) | the filter does not increase the norm | narrower | `SpectralFilter.norm_filterIntegral_le`, with the \(L^1\) norm of the kernel, which is not known to be nonnegative |
| 266 (iv) | filtered operators are local | proved | `exists_norm_heisenbergAverage_sub_le_rpow` and the theorems before it, with the factor \(\lvert S\rvert\) |
| 266, 380–386 | the error is \(\lVert O\rVert\) times a function of \(r'\) only | imprecise | the estimates sum over the sites of the ball of radius \(r\) [696–700], so the function also depends on \(r\). The library has the factor \(\lvert S\rvert\) |
| 267 (v) | the difference of the filters of \(H_s\) and \(H_0\) is local and of order \(sJ\) | missing | not needed: the derivative of the transformed Hamiltonian is used, `conj_spectralFlow_eq_add_sum` |
| 346, 377–387 | locality of the spectral flow | proved | `exists_norm_perturbedFlow_sub_regionExpectation_le` |
| 364–367 | \(U^\dagger H_sU=H_0+W+\Delta+E_0(s)\) | narrower (s) | `exists_quasilocal_transformation`, `exists_local_block_decomposition`; the constant is not identified with \(\operatorname{Tr}(H_sP_0(s))/\operatorname{Tr}P_0(s)\) |
| 412–416 | \(\lVert\Delta_u\rVert\) is small | proved | in `exists_local_block_decomposition` |
| 439–440 | decomposition into terms that annihilate local ground states | proved | `exists_local_block_decomposition` |
| 441–490 | the radii in its proof | wrong, repaired | `docs/paper-gaps/mz11_block_decomposition_radii.tex` |

## Relative bound and final argument

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 494–503 | \(\lvert\langle W\rangle\rvert\le cJ\langle H_0\rangle\) | narrower (s) | `relative_bound_of_mul_regionGroundProjection_eq_zero`, with the radii \(r_k=k\). For other \(r_k\), first add the terms of the radii between \(r_{k-1}\) and \(r_k\) |
| 598 | \(c\) is finite for local gaps and decay that are polynomial | proved | in `exists_gap_of_quasilocal_transformation` |
| 606–626 | the continuity argument in \(s\) | proved | `exists_gap_of_transformation`, `exists_gap_of_quasilocal_transformation` |
| 627–628 | stability of the gaps at higher energies, with \(J_0\) inversely proportional to the energy | proved | the statement on all eigenvalues in `exists_band_stability` |

## Discussion

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 631 | stability under symmetric perturbations if the condition holds for symmetric operators | proved | `exists_symmetric_band_stability`; the Ising model with perturbations that commute with the spin flip: `exists_ising_symmetric_stability` |
| 633 | parent Hamiltonians of matrix product states satisfy local topological order with exponential decay | imprecise | true for normal tensors, in TNLean: `exists_parentRingInteraction_localTQO`. False for several blocks: `not_parentRingInteraction_toTensorFromBlocks_localTQO` |
| 633 | such Hamiltonians are stable | proved | for injective blocks, in TNLean: `exists_parentRingInteraction_gap_stability`; the GHZ state is a counterexample in general |
| 635 | a gapped Hamiltonian becomes a frustration-free sum of quasi-local terms with the same ground space | narrower | for one ground state: `Interaction.positiveTerm_mulVec_eq_zero`, `Interaction.smul_one_sub_vecMulVec_le_sum_positiveTerm`, `IsUniformlyLocal.norm_positiveTerm_sub_regionExpectation_graphBall_le`, with \(\lVert\lvert X\rvert-\lvert Y\rvert\rVert\) bounded by a square root in place of Kato's logarithm. For several ground states \(P_0Q_uP_0\) need not be a multiple of \(P_0\), and then no constant \(E_0(Q_u)\) makes the new term vanish on \(P_0\) |
| 637–648 | open questions | not an assertion | |

The one missing entry [267 (v)] is not needed for the theorem.
