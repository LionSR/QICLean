# Spectral flow, stability of the gap, and gapped phases

This plan covers three theorems on finite graphs, with constants uniform in the size of the system.

1. **Spectral flow.** Along a differentiable path of local Hamiltonians whose low-energy patch stays
   separated from the rest of the spectrum, the spectral projections are related by a unitary
   evolution that is quasi-local (Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842).
2. **Stability of the gap.** A frustration-free Hamiltonian with local topological quantum order and
   local gaps keeps its gap under small quasi-local perturbations (Michalakis and Zwolak,
   arXiv:1109.1588).
3. **Invariance of the phase.** The class in `H²(G, U(1))` of a symmetric injective matrix product
   state is constant along symmetric paths with a uniform gap whose intermediate ground states are
   not assumed to be matrix product states. This part is in TNLean.

The target statements are in [`Skeleton.lean`](Skeleton.lean). They elaborate against the
definitions listed below; the file is outside the library, and nothing imports it. BMNS and MZ
denote the two papers above, cited by the labels of their arXiv sources. The plan is removed when
the statements are proved.

## Definitions

| Module | Content |
|---|---|
| `QICLean/Analysis/FilterFunction/FlowKernel.lean` | the odd kernel `W` |
| `QICLean/ManyBody/Hamiltonian/SpectralFlow/Defs.lean` | the generator, spectral patches; the average against the even kernel is `SpectralFilter.filterIntegral` |
| `QICLean/ManyBody/Dynamics/DecayFunction.lean` | decay functions, decay bounds, stretched-exponential and rapid decay |
| `QICLean/ManyBody/Hamiltonian/Stability/Defs.lean` | uniform locality, local topological quantum order, local gaps |

These modules are shared. A package that finds one of these definitions, or a statement in the
skeleton, to be wrong or unusable says so before it changes it.

## Packages

| Package | Targets | New modules |
|---|---|---|
| A | the kernel `W`; the derivative of a spectral patch; the unitary flow; `filterIntegral` commutes with the patch | `Analysis/FilterFunction/FlowKernel*.lean`, `ManyBody/Hamiltonian/SpectralFlow/{Generator,Projection,Unitary}.lean` |
| B | locality of the generator (that of `filterIntegral` is in `Spectral/Filter/FilterLocality.lean`); the generator as an interaction | `Spectral/Filter/KernelLocality.lean`, `ManyBody/Hamiltonian/SpectralFlow/{Locality,FlowInteraction}.lean` |
| C | decay functions on graphs; propagation bounds for time-dependent interactions with decaying tails; locality of the flow; factorization of the flow across a cut | `ManyBody/Dynamics/DecayFunction/*.lean`, `ManyBody/Dynamics/DecayPropagation*.lean` |
| D | relative boundedness; the local block decomposition; the continuity argument | `ManyBody/Hamiltonian/Stability/{RelativeBound,BlockDecomposition,Continuity}.lean` |
| E (TNLean) | local topological quantum order and local gaps of parent Hamiltonians of injective matrix product states | `TNLean/MPS/ParentHamiltonian/LocalIndistinguishability/` |
| F (TNLean) | the class in `H²(G, U(1))` under symmetric quasi-local unitaries | `TNLean/MPS/Symmetry/QuasiLocalFlow/` |

Packages A to F do not depend on one another. After them come the two theorems at the end of the
skeleton, the application to matrix product states, and the toric code.

## Conventions

- **Filter.** `W(t) = ∫_t^∞ w` for `t ≥ 0` and `-∫_{-∞}^t w` for `t < 0`, where `w` is the existing
  `spectralKernel p δ`. Then `∫ W(t) e^{iωt} dt = (1 - ŵ(ω)) i/ω`, which is `i/ω` for `|ω| ≥ δ`.
- **Flow.** `D(H, K) = ∫ W(t) e^{itH} K e^{-itH} dt`, `P' = i[D, P]`, `U' = i D U`, `U(0) = 1` and
  `P(s) = U(s) P(0) U(s)ᴴ`.
- **Uniformity.** A constant is quantified before the finite system, so that it cannot depend on the
  number of sites. The site spaces are arbitrary finite types; no bound depends on their dimension.
- **Scale.** One parameter `M` replaces the linear size `L` and the cut-off `L*` of MZ. The number of
  sites is at most `Kg (M + 1) ^ kg`.

## Differences from the sources

- **Decay of the perturbation.** MZ ask for a "rapidly decaying" perturbation without giving a rate.
  The theorem here assumes the rate `e^{-c r^α}`. For a power law the light cone is logarithmic, and
  the tail of the filter beyond it, `e^{-c (log l)^α}`, is not summable. The local
  indistinguishability needs only decay faster than every power.
- **Relative boundedness.** MZ colour the balls of the lattice. On a graph the shorter estimate
  `±W_u(r) ≤ w(r) (1 - P_B) ≤ (w(r) / g(r)) H_B`, summed over the centres `u`, suffices: a term of the
  Hamiltonian lies in at most as many balls of radius `r` as one ball has sites.
- **Hypotheses that are needed.** Stability is claimed only with frustration-freeness, local
  topological quantum order and local gaps together. A gap alone is not enough.

## Boundary with other work

The adiabatic theorem with Gevrey-class switching, needed for the preparation of ground states in
TNLean, is a different statement and is not part of this plan.
