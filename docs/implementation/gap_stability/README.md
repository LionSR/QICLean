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

The first two theorems are proved: `ManyBody.exists_quasilocal_spectralFlow` and
`ManyBody.exists_gap_stability`. BMNS and MZ denote the two papers above, cited by the labels of
their arXiv sources. The plan is removed when the third theorem is proved.

## Definitions

| Module | Content |
|---|---|
| `QICLean/Analysis/FilterFunction/FlowKernel.lean` | the odd kernel `W` |
| `QICLean/ManyBody/Hamiltonian/SpectralFlow/Defs.lean` | the generator, spectral patches; the average against the even kernel is `SpectralFilter.filterIntegral` |
| `QICLean/ManyBody/Dynamics/DecayFunction.lean` | decay functions, decay bounds, stretched-exponential and rapid decay |
| `QICLean/ManyBody/Dynamics/UniformlyLocal.lean` | the constants of a family of finite systems |
| `QICLean/ManyBody/Hamiltonian/Stability/Defs.lean` | local topological quantum order, local gaps |

## State

Proved in this repository, under `QICLean/`:

| Content | Modules |
|---|---|
| the kernel `W`; the derivative of a spectral patch; the unitary flow; the Hamiltonian in the frame of the flow | `Analysis/FilterFunction/FlowKernel*.lean`, `Analysis/Exponential/UnitaryEvolutionInterval.lean`, `ManyBody/Hamiltonian/SpectralFlow/{Generator,Projection,Unitary,TransformedHamiltonian}.lean` |
| locality of the generator for interactions of bounded range; quasi-local operators as interactions | `Spectral/Filter/KernelLocality.lean`, `ManyBody/Dynamics/RegionShell.lean`, `ManyBody/Hamiltonian/SpectralFlow/{Locality,FlowInteraction}.lean` |
| decay functions on graphs; propagation bounds for time-dependent interactions with decaying tails; locality of the evolution, the generator and the cutoff for such interactions | `ManyBody/Dynamics/DecayFunction/*.lean`, `ManyBody/Dynamics/DecayPropagation*.lean`, `ManyBody/Hamiltonian/SpectralFlow/DecayLocality.lean` |
| factorization of an evolution across a cut, on a graph and on a ring | `ManyBody/Dynamics/CutPropagator*.lean` |
| relative boundedness; the local block decomposition; the continuity argument; the gap from a quasi-local transformation | `ManyBody/Dynamics/RapidDecay.lean`, `ManyBody/Hamiltonian/Stability/{RegionProjection,RelativeBound,BlockDecomposition,Continuity,GapOfTransformation}.lean` |
| **the first theorem** | `ManyBody/Hamiltonian/SpectralFlow/QuasiLocalFlow.lean` |
| quasi-local operators about balls and their conjugation; the transformation of a perturbed Hamiltonian; **the second theorem** | `ManyBody/Dynamics/{BallDecomposition,QuasiLocalConjugation}.lean`, `ManyBody/Hamiltonian/Stability/{Transformation,GapStability}.lean` |

Open, in TNLean:

| Package | Content | New modules |
|---|---|---|
| E | local topological quantum order and local gaps of parent Hamiltonians of injective matrix product states | `TNLean/MPS/ParentHamiltonian/LocalIndistinguishability/` |
| F | the class in `H²(G, U(1))` under symmetric quasi-local unitaries | `TNLean/MPS/Symmetry/QuasiLocalFlow/` |

After them come the stability of the gap of matrix product states, the third theorem, and local
topological quantum order of the toric code.

### How the second theorem is proved

For `H(s) = H₀ + s V` with `V = ∑ₖ Vₖ`, the generator `D(s) = D(H(s), V)` satisfies
`V + i [H(s), D(s)] = F(H(s), V)`, the cutoff of `V`. Hence `U(s)ᴴ H(s) U(s)` has the derivative
`U(s)ᴴ F(H(s), V) U(s)`, and `U(1)ᴴ H(1) U(1) = H₀ + ∑ₖ Xₖ` with
`Xₖ = ∫₀¹ U(s)ᴴ F(H(s), Vₖ) U(s) ds`. Every `Xₖ` commutes with the ground projection `P₀`, is of
the size of `Vₖ`, and is quasi-local about the support of `Vₖ`. This replaces the comparison of the
terms of `H(s)` and `H₀` in MZ, Section `sec:perturbation`. The `Xₖ` with one centre `u` are
rearranged into operators `Z u r` on the balls about `u`, to which the relative bound applies.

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
