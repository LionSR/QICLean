# Concept glossary

This glossary records the mathematical meaning and hypothesis boundaries of
public QICLean constructions. Similar notation alone does not identify two
constructions.

## Closed-threshold spectral truncation

- **Declarations:** `Matrix.spectralProjectionGE`, `Matrix.shiftedPowerHead`,
  and `Matrix.shiftedPowerTail` in
  `QICLean/Spectral/Projection/ShiftedDensityTruncation.lean`.
- **Meaning:** For a Hermitian A, Π = 1_[b,∞)(A) selects eigenvalues at least
  b, including equality. For A ≥ 0 and b > 0, the shifted power F = (A+bI)^r
  has head H = FΠ and tail T = F(I−Π). The projection is determined by A
  and b; it is not extra input.
- **Source:** [OpenAI, September 24, 2026 PEPS manuscript, lines 484–502](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Polynomial-PEPS-approximation-of-gapped-square-grid-ground-states-September-24-2026/build/sections/03-patches.tex#L484-L502),
  `eq:patch-head-tail-bounds`, with b = exp(−R) and r = aⱼ/2.
- **Proved comparisons:** H and Π have the same range and rank for every
  real r; b rank Π ≤ Re(tr A) for every real b. With tr A = 1 and b > 0,
  rank H ≤ 1/b. The tail has Euclidean operator norm at most (2b)^r when
  r ≥ 0; this bound needs no trace normalization.
- **Boundaries:** The rank is measured before outside-identity extension.
  No support inverse replaces the full-space positive shift. Empty index
  types are allowed; trace one is then impossible. These objects do not
  themselves specify a minimizing tuple, ordered regional product,
  entropy-tail bound, or tensor-network approximation.

## Observable nets and localizing expectations

- **Declarations:** `ManyBody.IsObservableNet` in `QICLean/ManyBody/Sites/LocalNet.lean` and
  `ManyBody.IsLocalExpectation` in `QICLean/ManyBody/Sites/LocalExpectation.lean`.
- **Meaning:** `IsObservableNet region field` says that `region` is a net of local algebras
  (`ManyBody.IsLocalNet`) and that operators of `region D` also commute with those of `field D'`
  for disjoint `D` and `D'`. `IsLocalExpectation region field E` says that `E D` is a linear
  contraction compatible with the adjoint, which maps the observables of `D'` into
  `region (D ∩ D')` and fixes those of `D`, that `region ∅` consists of scalars, that
  `E D B` has the same traces as `B` against `region D`, and that
  `‖B - E D B‖` is at most the sum over `y ∉ D` of bounds for the commutators of `B` with the
  unitaries of `field {y}`.
- **Instances:** For a system of sites with finite basis types both families are
  `ManyBody.supportedOperators` and `E` is `ManyBody.regionExpectation`. For lattice fermions
  `region` is `ManyBody.siteEvenAlgebra`, `field` is `ManyBody.siteFermionAlgebra` and `E` is
  `ManyBody.fermionExpectation`. The Lieb–Robinson bounds,
  the localization of the dynamics, exponential clustering and the locality of the spectral-flow
  generator are stated for the two predicates, so the statements for spin systems are cases of
  them.
- **Boundaries:** In both classes the net determines the other data; do not declare a second
  instance for the same net with another `field` or `E`. For lattice fermions `field` has to
  contain the odd operators: commutators with even operators do not detect the parity of the
  complement of `D`. The classes do not say that `E D` maps an operator commuting with
  `region D` to a scalar, or that it is a module map.

## Charge transport

- **Declaration:** `ManyBody.IsChargeTransport` in
  `QICLean/ManyBody/ChargeTransport/Transport.lean`.
- **Meaning:** An almost local unitary operator U that almost commutes with a
  projection P and moves the charge Q of a region of a graph by T₋ and T₊ through
  two regions S₋ and S₊: Uᴴ Q U - Q is close to T₋ + T₊, and exp(2πi(Q + T₋)) to 1.
  The errors are f(n) at distance n for the locality of U and f(ℓ) for the rest.
- **Source:** arXiv:2001.06458, Assumption `ass: unitary`, with eqs.
  `eq: splitting` and `choice of T-`.
- **Used by:** the rational index
  `ManyBody.exists_hasRapidDecay_trace_transportedCharge_of_hasChargeRange` and its
  additivity `ManyBody.exists_hasRapidDecay_isChargeTransport_mul`.
- **Boundaries:** The structure does not assume that S₋ and S₊ are distant, that P
  is a projection, or that Q is the charge of a region; the theorems do.

## Translation along a circle

- **Declarations:** `ManyBody.IsCircleTranslation`, `ManyBody.circleSlice`,
  `ManyBody.circleStrip` and `ManyBody.circleHalf` in
  `QICLean/ManyBody/Sites/CircleCoordinate.lean`; `ManyBody.layerCharge` in
  `QICLean/ManyBody/ChargeTransport/CircleLayer.lean`.
- **Meaning:** A function π from the sites of a graph to ℤ_L that changes by at
  most one along an edge, and a permutation s of the sites that moves each site
  by at most one step with π(s x) = π(x) + 1. Slices, strips and half circles
  are the preimages under π of points and arcs.
- **Source:** arXiv:2001.06458, Section `sec: flsm`, for the product of a circle
  with a graph.
- **Examples:** `ManyBody.isCircleTranslation_boxProd` for the product of a circle
  with any graph; `ManyBody.isCircleTranslation_torusShift` for the torus ℤ_L^d
  in each direction.
- **Boundaries:** The permutation s need not be a graph automorphism. The number
  of sites is not bounded in terms of L; the theorems on charge transport assume
  a polynomial bound separately.

## Blocks of a translation-invariant ring

- **Declarations:** `ManyBody.IsRingInvariant` and `ManyBody.ringBlock` in
  `QICLean/ManyBody/Thermal/RingEntropy.lean`.
- **Meaning:** A matrix on the ring ℤ_N of identical sites is invariant if it does
  not change when both configurations are translated by one site. The block of
  length L at a consists of a, a + 1, …, a + L - 1.
- **Source:** arXiv:0704.3906, eqs. `ConcaveS` and `Idiff`.
- **Used by:** `ManyBody.regionEntropyOf_ringBlock_concave` and
  `ManyBody.stateMutualInformation_ringBlock_mono`.
- **Boundaries:** For L > N the block is the whole ring; the theorems assume L ≤ N.

## Boundary of a region for an interaction

- **Declaration:** `ManyBody.interactionBoundary` in
  `QICLean/ManyBody/Dynamics/LocalInteraction.lean`.
- **Meaning:** The sites of a region A that lie in the support of an interaction
  term not contained in A.
- **Source:** arXiv:0704.3906, before eq. `boundaryC`; arXiv:1810.02428,
  before Theorem `thm:lrb`.
- **Used by:** `ManyBody.stateMutualInformation_classicalGibbs_le` and the
  propagation bound `ManyBody.norm_commutator_propagator_le_of_continuousOn`.
- **Boundaries:** It counts sites, not terms: a site in several crossing supports
  counts once.

## Logarithmic weight

- **Declaration:** `Real.logWeight` in `QICLean/Analysis/Real/LogarithmicWeight.lean`.
- **Meaning:** The function r/(log r)^p for r ≥ e^p, continued by its value at
  e^p for smaller r. It is nonnegative, nondecreasing and subadditive.
- **Source:** arXiv:1810.02428, Section `sec:3_common_weights`.
- **Used by:** `Real.logWeight_add_le`; with
  `ManyBody.IsDecayFunction.mul_weight` it gives decay functions between the
  stretched exponentials and the exponential.
- **Boundaries:** The exponent p is positive in the monotonicity and in the
  subadditivity.

## Negativity and base norm of a cone

- **Declarations:** `ProperCone.negativity` and `ProperCone.baseNorm` in
  `QICLean/Analysis/Real/ConeBaseNorm.lean`.
- **Meaning:** For a closed convex cone C and a functional e, N(v) is the infimum of
  e(c) over c ∈ C with v + c ∈ C, and ‖v‖_B = e(v) + 2N(v).
- **Source:** arXiv:1102.5170, eqs. (15)–(18).
- **Used by:** the contraction theorems of `ConeBaseNormContraction.lean` and their optimality in
  `ConeBaseNormSharpness.lean`. For positive semidefinite matrices the base norm is the trace norm
  (`SemidefiniteProgram.HermitianMatrix.baseNorm_psdCone`, with the trace functional
  `SemidefiniteProgram.HermitianMatrix.traceFunctional`).
- **Boundaries:** This is a norm only if C has nonempty interior and e is positive on C \ {0}.
  If v has no decomposition, the infimum over the empty set is recorded as 0, not as ∞.

## Effects and distinguishability norm of a cone

- **Declarations:** `ProperCone.effectInterval` and `ProperCone.distinguishabilityNorm` in
  `QICLean/Analysis/Real/DistinguishabilityNorm.lean`.
- **Meaning:** The effects are the functionals f with 0 ≤ f ≤ e on C. For a set M of functionals
  ‖v‖_(M) is the supremum of 2f(v) − e(v) over f ∈ M.
- **Source:** arXiv:1102.5170, eqs. (49) and (50).
- **Used by:** the duality with the base norm (`ProperCone.distinguishabilityNorm_effectInterval`).
- **Boundaries:** M is any set; the theorems assume that it is nonempty and consists of effects.
  They also assume that C has nonempty interior, which the source does not state; see
  `docs/paper-gaps/rkw11_distinguishability_cone.tex`.

## Fidelity for a set of measurements

- **Declarations:** `ProperCone.measurementFidelity` and `ProperCone.groupedEffects` in
  `QICLean/Analysis/Real/MeasurementFidelity.lean`.
- **Meaning:** For a set of finite families (Eᵢ) the fidelity of a and b is the infimum of
  Σᵢ √(Eᵢ(a)Eᵢ(b)). The grouped effects are the closed convex hull of the partial sums of the
  families.
- **Source:** arXiv:1102.5170, eqs. (76) and (77).
- **Used by:** `ProperCone.one_sub_measurementFidelity_le`.
- **Boundaries:** The infimum need not be attained. The families have to sum to e in the theorems.

## Hermitian qubit matrices of Minkowski and Bloch vectors

- **Declarations:** `Wolf.pauliHermitian` and `Wolf.lorentzGap` in
  `QICLean/Channel/LorentzNormalForm/QubitHilbertMetric.lean`; `Wolf.blochCoordinates` and
  `Wolf.blochHermitian` in `QICLean/Channel/LorentzNormalForm/QubitProjectiveDiameter.lean`.
- **Meaning:** The Hermitian matrix with Pauli coordinates x, and (1 + r·σ)/2 for a Bloch
  vector r. The gap is √(⟨x,y⟩² − ⟨x,x⟩⟨y,y⟩) for the Minkowski form.
- **Source:** arXiv:1102.5170, Appendix A.
- **Used by:** `Wolf.projectiveEDist_blochHermitian` and
  `Wolf.opNorm_le_projectiveContractionFactor_and_eq_iff`.
- **Boundaries:** r may lie outside the unit ball; the matrix is positive semidefinite exactly
  when ‖r‖ ≤ 1.
