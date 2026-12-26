# Library layers below ManyBody and Circuit

What each directory of `Algebra`, `Analysis`, `Spectral`, `Channel`, `Kraus`, `Entropy`,
`Probability` and `Representation` is about, and which layer it belongs to, with the many-body layers
built on them. The layers `ManyBody/Sites`, `ManyBody/Dynamics`, `ManyBody/Hamiltonian` and `Circuit`
are described in [`import_structure.md`](import_structure.md). How the present arrangement was
reached is recorded in [`library_architecture_record.md`](library_architecture_record.md) and in the
history of this file.

## Principles

1. A layer is defined by the objects its statements mention, not by the paper
   or proof a module was written for. A declaration lives in the lowest layer
   whose objects suffice to state it.
2. Imports point downward. Two layers at the same height do not import each
   other; what both need moves down.
3. A directory is a layer or part of one, and its name states objects, never
   a proof technique or a source. A directory holds at most about forty
   modules at its top level and is divided by object beyond that. A module of
   one lemma is merged into the module that defines the object it is about.
4. A module that needs one lemma of a higher layer is split, not placed higher.

`scripts/check_import_layers.py` holds the layers in its table `BELOW`. It rejects an import that
points upward or sideways, and a cycle between the subdirectories of any directory. There are no
exceptions.

## Layers

```mermaid
flowchart BT
  AL["Algebra<br/>matrices over a ring, Kronecker products, polynomials, words, star subalgebras, partial trace"]
  AN["Analysis<br/>norms, order, functional calculus, exponentials, convexity, real analysis"]
  SP["Spectral<br/>eigenvalues, gaps, spectral projections and filters of one matrix"]
  CH["Channel<br/>linear maps on matrix algebras: positive, completely positive, Choi, dilations"]
  KR["Kraus<br/>finite families of matrices: words, transfer maps, Wielandt"]
  EN["Entropy<br/>entropies and information of one, two or three systems"]
  PR["Probability<br/>measures, random matrices and subspaces, concentration"]
  RE["Representation<br/>group actions on tensor powers, Schur–Weyl, characters"]
  S["ManyBody/Sites, Dynamics, Hamiltonian<br/>docs/import_structure.md"]
  ME["ManyBody/Entropy<br/>entropy of regions, filters on regions, regional typical states"]
  RP["ManyBody/ReflectionPositivity<br/>quantum spin systems on the torus, infrared bounds, long-range order"]
  MS["ManyBody/Subspace<br/>viable subspaces of a many-body system and their sampling"]
  MR["ManyBody/Replica<br/>copies of a many-body system: metrics, labels, Bell insertions"]
  MT["ManyBody/Thermal<br/>correlations and local approximation of Gibbs states"]
  MP["ManyBody/PoissonWord<br/>Poisson words of local channels on a many-body system"]
  C["Circuit<br/>docs/import_structure.md"]
  AL --> AN --> SP --> CH --> KR --> EN --> PR --> RE
  EN --> S
  S --> ME
  ME --> RP
  ME --> MS
  ME --> MR
  ME --> MT
  PR --> MS
  RE --> MR
  S --> MP
  PR --> MP
  CH --> C
  S --> C
```

The eight single-system layers form a chain: each may import every layer
before it. `ManyBody/Sites` and the layers above it may import the
single-system layers up to `Entropy`; `ManyBody/Subspace` and `ManyBody/PoissonWord` add
`Probability`, and `ManyBody/Replica` adds `Probability` and `Representation`. The circuit layers
import the single-system layers up to `Entropy` and `ManyBody/Sites`; the party layer
`Circuit/Party` adds `Probability`.

| Layer | Objects its statements mention | May import |
|---|---|---|
| `Algebra` | matrices over a ring or `ℂ`, entries, reindexing, rank, ranges, Kronecker products, permutations, polynomials and power sums, words and counts, star subalgebras of matrix algebras, the partial trace; no norms, limits or real functions | — |
| `Analysis` | norms, the Loewner order, functional calculus, exponentials and logarithms, convexity, majorization, scalar real analysis, optimization | Algebra |
| `Spectral` | eigenvalues and eigenvectors of one matrix, gaps above a kernel or a ground energy, spectral projections, spectral filters and truncations, low-energy subspaces, Jordan forms, spectral radius | Algebra, Analysis |
| `Channel` | linear maps between matrix algebras: positive and completely positive maps, their Kraus representations, Choi matrices, dilations, conditional expectations, operator systems, measurements, Schmidt decomposition and entanglement of bipartite vectors | the matrix layers |
| `Kraus` | a finite family of matrices `A : ι → Matrix`: its words and word spans, transfer map, blocking, injectivity and primitivity, mixed transfer maps of two families | the matrix layers, Channel |
| `Entropy` | von Neumann, relative, Rényi and Shannon entropy, mutual and conditional information, strong subadditivity and its equality case, typical subspaces | the layers above |
| `Probability` | measures, random variables, Haar and Gaussian random matrices and subspaces, Poisson words, concentration, measurability | the layers above |
| `Representation` | permutation and unitary group actions, Schur–Weyl duality, characters, Young diagrams, coherent states, copies of a system | the layers above |
| `ManyBody/Entropy` | entropy and information of regions, filters supported on regions, typical states of regions, cuts of the regional tensor product | single systems up to Entropy, Sites, Dynamics, Hamiltonian |
| `ManyBody/ReflectionPositivity` | quantum spin systems on the torus: reflections, Gaussian domination, infrared bounds, long-range order | as ManyBody/Entropy, with ManyBody/Entropy |
| `ManyBody/Subspace` | viable subspaces of a many-body system, their trimming and sampling | as ManyBody/Entropy, with Probability and ManyBody/Entropy |
| `ManyBody/Replica` | copies of a many-body system: replica metrics, labels of subsystems, Bell insertions, band metrics | as ManyBody/Entropy, with Probability, Representation and ManyBody/Entropy |
| `ManyBody/Thermal` | Gibbs states of a many-body system: their mutual information, decay of correlations and local approximation | as ManyBody/Entropy, with ManyBody/Entropy |
| `ManyBody/PoissonWord` | words of local channels on a many-body system under Poisson clocks: their thinning, omission of far events, spatial growth and local constraint products | single systems up to Entropy, Probability, Sites, Dynamics, Hamiltonian |

### Kraus and Channel

Both directories hold Kraus operators; the rule is the object of the statement.
A statement about a linear map `Φ : Matrix → Matrix` (positivity, complete
positivity, trace preservation, a Kraus representation of `Φ`, the freedom and
rank of that representation) belongs to `Channel`, in `Channel/KrausMap` when
the map is given by its Kraus family. A statement about the family itself, as a
tuple of matrices, belongs to `Kraus`: its words `A_{i₁} ⋯ A_{iₙ}`, the spans
of words, the transfer map as a function of the family, blocking, injectivity,
primitivity and Wielandt bounds, and the mixed transfer map of two families.
`Kraus` is the higher layer: it may import `Channel` (the transfer map of a
family is a channel), and `Channel` never imports `Kraus`.

### One tensor factor or many sites

A statement about sites, regions or supported operators belongs to `ManyBody`. Copies of a tripartite
system indexed by `Fin k` (`Representation/Replica`), and mutual information of the marginals of a
fixed tripartite state (`Entropy/MutualInformation`), mention no sites and stay below it.

## Directories

| Directory | Holds |
|---|---|
| `Algebra` | partial traces of matrices on product index types, pre-bialgebras |
| `Algebra/Cohomology` | scalar two- and three-cocycles of finite groups, commutator phases, restriction and extension, permutation coefficients, comparison with the cohomology of Mathlib |
| `Algebra/Combinatorics` | finite sums, counts, `Fin` and `ZMod` index bookkeeping, finite graphs |
| `Algebra/Hermitian` | Hermitian, positive semidefinite and projection matrices without norms |
| `Algebra/Kronecker` | Kronecker products, tensor maps, overlapping lifts on three factors |
| `Algebra/Matrix` | entries, reindexing, rank, ranges, traces, Minkowski-selfadjoint matrices, the unital Kronecker embeddings $A \mapsto A \otimes 1$ and $B \mapsto 1 \otimes B$ |
| `Algebra/MatrixAlgebra` | homomorphisms of full matrix algebras: Skolem–Noether, Burnside, centralizers |
| `Algebra/Module` | fixed submodules, subquotients, covering chains, spanning families, the radical of a quadratic form |
| `Algebra/Nilpotent` | nilpotent subspaces and nilpotent matrices |
| `Algebra/OperatorSchmidt` | the operator Schmidt decomposition and its rank |
| `Algebra/PerronFrobenius` | nonnegative matrices |
| `Algebra/Polynomial` | matrix polynomials, interpolation, power sums, Newton–Girard |
| `Algebra/SpinCover` | the spin cover of the Lorentz group (Euler angles are in `Analysis/Real`) |
| `Algebra/StarSubalgebra` | star subalgebras of matrix algebras, block forms, isotypic decompositions |
| `Algebra/Unitary` | unitary matrices between index types, Gram unitaries, permutation matrices |
| `Algebra/Word` | ordered words, letter counts and word coefficients |
| `Analysis` | the fixed ray of a projective contraction |
| `Analysis/Calculus` | derivatives and integrals of scalar and matrix functions, Fourier transforms, the Neumann series of an inverse |
| `Analysis/ClusterExpansion` | the cluster expansion of the exponential of a sum of matrices |
| `Analysis/Cohomology` | circle coefficients in degree two, unitary projective representations, twisted regular matrices |
| `Analysis/Complex` | holomorphic functions on strips, interpolation |
| `Analysis/Convexity` | operator convexity and concavity, Lieb's integrals, Jensen's inequality |
| `Analysis/CyclicInequality` | cyclic functionals of positive vectors (Nowosad, Yamagami) |
| `Analysis/Exponential` | matrix exponentials, unitary evolutions, commutator series |
| `Analysis/FilterFunction` | scalar profiles and kernels of spectral filters |
| `Analysis/FixedPoint` | Brouwer-type fixed-point theorems, retracts of density matrices |
| `Analysis/FunctionalCalculus` | the continuous functional calculus of matrices |
| `Analysis/Isometry` | isometries, compressions by isometries, polar corrections |
| `Analysis/Logarithm` | matrix logarithms |
| `Analysis/Majorization` | majorization of vectors and spectra, doubly stochastic matrices |
| `Analysis/Metric` | ball kernels, distance profiles and nets in metric spaces; short chains of points along a continuous path |
| `Analysis/Norm` | operator, Frobenius and Schatten norms, contractions |
| `Analysis/OperatorMean` | operator means and mean trees |
| `Analysis/Optimization` | semidefinite and conic programs, duality |
| `Analysis/Order` | the Loewner order, density matrices, positive cones |
| `Analysis/Parameter` | real parameter choices and budgets with no matrices |
| `Analysis/Projection` | projections, two-projection geometry, closeness of subspaces |
| `Analysis/Real` | scalar real analysis: special functions, series, decay, inequalities |
| `Analysis/Resolvent` | resolvents and their integrals, the integrands of the operator Jensen inequality |
| `Analysis/Subspace` | closeness and viability of subspaces of a tensor product |
| `Analysis/Support` | support projections, inverses on the support, faces of the positive cone |
| `Analysis/TensorProduct` | tensor products of subspaces and coordinates of matrices on them |
| `Analysis/Topology` | closedness and continuity of matrix sets and maps |
| `Analysis/TraceInequality` | trace inequalities (Hölder, Klein, fidelity) |
| `Analysis/TraceNorm` | the trace norm and trace distance |
| `Spectral/Eigenvalue` | eigenvalues, eigenvectors, extremal eigenvalues, singular values |
| `Spectral/Filter` | spectral filters and truncations of one matrix; `Filter/Gaussian` |
| `Spectral/Filter/Gaussian` | Gaussian filters and the spectral gap |
| `Spectral/Gap` | gaps above a kernel in eigenvalue, quadratic and norm form, and their transfer and perturbation |
| `Spectral/Jordan` | Jordan blocks and Fitting decompositions |
| `Spectral/LowEnergy` | low-energy subspaces of one matrix; `LowEnergy/Basis` |
| `Spectral/LowEnergy/Basis` | bases with decaying matrix elements built from commutators, off-diagonal parts in an eigenbasis |
| `Spectral/LowEnergy/ChebyshevViability` | viability of subspaces under Chebyshev filters |
| `Spectral/Perturbation` | perturbation of eigenvalues and spectral clusters |
| `Spectral/Projection` | spectral projections and cutoffs |
| `Spectral/Radius` | spectral radius and power decay |
| `Channel` | the definitions of positive, completely positive and trace-preserving maps and their general properties, and complete positivity on C⋆-matrices |
| `Channel/BoundarySDP` | semidefinite constraints on boundary matrices: approximate certificates, rational search, rounding and cost |
| `Channel/Choi` | Choi and Jamiołkowski matrices, Doeblin minorization, decomposition into completely positive maps, a net of the trace-norm ball |
| `Channel/ChoiTypeMap` | Choi-type positive maps: positivity, atomicity, indecomposability |
| `Channel/ConditionalExpectation` | conditional expectations onto subalgebras |
| `Channel/Convexity` | Lieb concavity and convexity proved with positive maps, the operator Jensen inequality |
| `Channel/Determinant` | the determinant of a positive trace-preserving map, its bounds and saturation |
| `Channel/Dilation` | Stinespring and environment dilations, open systems |
| `Channel/Distance` | the induced trace norm and the diamond norm of maps, fidelity over purifications |
| `Channel/Entanglement` | entanglement witnesses, the maximally entangled vector, PPT |
| `Channel/FixedPoint/Algebra` | the fixed-point algebra of a Schwarz map, its block form and conditional expectation |
| `Channel/FixedPoint/DensityBlock` | the density-block form of the fixed points (Wolf Theorem 6.14) |
| `Channel/FixedPoint/DirectSum` | maps on finite direct sums of matrix algebras and their fixed points |
| `Channel/FixedPoint/MeanErgodic` | Cesàro means, the mean-ergodic projection and its adjoint, the limiting Gram metric |
| `Channel/FixedPoint/Stationary` | stationary states, their spans and supports, maximal-rank fixed points |
| `Channel/FixedPoint/Weighted` | fixed points in corners and with weights, canonical gauges, maximal supports of Kraus maps |
| `Channel/Gluing` | gluing states across a tripartite cut |
| `Channel/Irreducible` | irreducible positive maps: invariant projections, the Collatz--Wielandt argument, time averages, spectral characterizations (Wolf, Theorems 6.2--6.4) |
| `Channel/Irreducible/Growth` | growth conditions equivalent to irreducibility |
| `Channel/KoashiImoto` | the Koashi--Imoto decomposition of a family of states and the maps that preserve it |
| `Channel/KrausMap` | maps given by Kraus families: CPTP, rank, freedom and its corollaries, gauges, closure, trace-preserving completion, ordered intervals of rectangular channels, interpolation and the condition number |
| `Channel/LorentzNormalForm` | Lorentz normal form of qubit maps: filtering operations, Lorentz singular values, the spinor action, classification of qubit channels |
| `Channel/Measurement` | effects and instruments |
| `Channel/OperatorMean` | derivatives of operator means, which are n-positive maps, and transport along mean trees |
| `Channel/OperatorSystem` | operator systems and their extensions |
| `Channel/POVM` | measurements with values in positive operators, instruments, the Naimark dilation, symmetric informationally complete measurements, replacement radii, projection-valued measures, the Holevo–Helstrom theorems, the fidelity as the least Bhattacharyya coefficient of a measurement (Fuchs–Caves) |
| `Channel/PSDConeAutomorphism` | rank under positive maps, automorphisms of the positive cone, roots of irreducible positive maps, rank reduction under linear constraints |
| `Channel/PartialTrace` | marginals: supports, ranks and contractions under the partial trace |
| `Channel/Peripheral/Asymptotic` | the asymptotic image and the convergence of states, the inverse on it and the structure of cycles (Wolf Theorem 6.16), positive maps of determinant of modulus one |
| `Channel/Peripheral/Irreducible` | irreducible Schwarz maps: their peripheral group, cyclic projections and cyclic decomposition |
| `Channel/Peripheral/Projection` | Jordan blocks, the peripheral spectral projection, Cesàro recurrence |
| `Channel/Peripheral/Spectrum` | the peripheral spectrum: eigenvalues of modulus one, spectral radius, powers, conjugations, primitivity |
| `Channel/Positive` | positive and k-positive maps, decomposability, examples, positive retractions |
| `Channel/Recovery` | Petz recovery maps |
| `Channel/Schmidt` | Schmidt decomposition, rank and number of bipartite vectors |
| `Channel/Schwarz` | Schwarz maps, the Russo–Dye estimate, weighted Hilbert–Schmidt maps, whitened Choi matrices and supported marginal channels |
| `Channel/Semigroup` | one-parameter semigroups of channels and their generators |
| `Channel/Semigroup/LindbladForm` | generators in Gorini--Kossakowski--Lindblad--Sudarshan form |
| `Channel/Semigroup/Primitivity` | primitive semigroups |
| `Channel/Semigroup/ReducibleQDS` | reducible semigroups |
| `Channel/TransferMatrix` | the transfer matrix of a map, its singular value decomposition, self-duality and detailed balance |
| `Channel/Twirl` | Weyl twirls |
| `Channel/Wigner` | Wigner's theorem, rank preservers of the positive cone |
| `Kraus` | words, word spans, transfer maps, blocking, injectivity |
| `Kraus/MixedMap` | mixed transfer maps of two families and their gaps |
| `Kraus/PrimitiveFixedPoint` | fixed points of primitive families |
| `Kraus/Tactic` | the simplification set of word evaluation |
| `Kraus/Wielandt` | the quantum Wielandt inequality and primitivity criteria |
| `Kraus/Wielandt/Inequality` | the quantum Wielandt inequality |
| `Kraus/Wielandt/Primitivity` | primitivity from word spans |
| `Kraus/Wielandt/RectangularSpan` | spans of rectangular products of words |
| `Kraus/Wielandt/RectangularSpan/UniversalityAux` | rank-one elements and eigenvectors of rectangular spans, the nilpotent index |
| `Kraus/Wielandt/Shitov` | Shitov's quadratic bound for exact word spans: basic words, their prefixes and periodic continuations |
| `Kraus/Wielandt/SpanGrowth` | growth of the cumulative word span and the passage to exact word spans |
| `Entropy/Classical` | Shannon entropy and classical mutual information |
| `Entropy/Conditional` | conditional entropy and its continuity and movement |
| `Entropy/Markov` | states with equality in strong subadditivity and their block forms |
| `Entropy/Markov/MarkovDilation` | the block form of a Markov state after a dilation |
| `Entropy/MutualInformation` | mutual information and its bounds by the dimensions |
| `Entropy/Recovery` | recovery and the equality case of data processing, Petz recovery at equality in strong subadditivity |
| `Entropy/Relative` | relative entropy and its integral representations |
| `Entropy/Renyi` | Rényi entropies |
| `Entropy/Stabilizer` | the stabilizer Rényi entropy of order two, its sum over cubes, and its minimum over local unitaries |
| `Entropy/StrongSubadditivity` | strong subadditivity, subadditivity, monotonicity of mutual information and data processing |
| `Entropy/Surprisal` | surprisal moments of a bipartite vector |
| `Entropy/Typical` | typical subspaces and states of i.i.d. sources |
| `Entropy/VonNeumann` | von Neumann entropy and its bounds |
| `Probability` | conditioning of finite uniform laws |
| `Probability/Concentration` | matrix Bernstein, second moments, covariances |
| `Probability/Gaussian` | complex Gaussian vectors and matrices |
| `Probability/Gibbs` | Gibbs states of finite configuration spaces, flip equations, the `ℤ₂` lattice gauge field on a torus and its Wilson loops |
| `Probability/Haar` | Haar random unitaries and subspaces, their sample projections |
| `Probability/Measurable` | measurability of matrix-valued maps |
| `Probability/Measure` | product measures |
| `Probability/PoissonWord` | the Poisson word law and its counts |
| `Probability/Sampling` | random sampling of subspaces and images, products of Haar unitaries of given ranks |
| `Representation` | representations of `ZMod 2`, projective representations of `SO(3)`, rigidity of projective classes, the class of a unitary completion, Gauss operators |
| `Representation/Bell` | Schur labels on tensor powers of the maximally entangled pair |
| `Representation/Character` | characters, irreducible labels, regular trace |
| `Representation/Coherent` | coherent states, Husimi functions, symbols |
| `Representation/Matrix` | matrix representations on column vectors, their contragredients and Kronecker products, invariants and intertwining matrices |
| `Representation/Partition` | Young diagrams, the hook recursion and the Weyl dimension formula |
| `Representation/Permutation` | permutation representations, irreducible labels, label projectors, isotypic parts |
| `Representation/Replica` | copies of a tripartite system with copy permutations, no regions |
| `Representation/SchurWeyl` | Schur–Weyl duality and highest weights, the hook dimension formula, Casimir and Jucys–Murphy elements, branching probabilities |
| `Representation/SpecialUnitary` | intertwiners of tensor powers of the special unitary group: matchings and determinant tensors |
| `Representation/TensorPower` | actions on tensor powers, splitting and merging copies, commutation of Schur labels |
| `Representation/Twirl` | unitary twirls |
| `Representation/YoungSubgroup` | Young subgroups acting on grouped copies |
| `ManyBody/Entropy` | regional entropy and information |
| `ManyBody/Entropy/Cut` | the tensor product of a region and its complement: coordinates, ranks, contractions, operators on one factor |
| `ManyBody/Entropy/Filter` | filters supported on regions: buffers, products of filters, clipping, stationarity, spectral tails of marginals |
| `ManyBody/Entropy/Filter/Regularized` | regularized regional filters |
| `ManyBody/Entropy/GibbsMarkov` | Gibbs states and their global Markov property |
| `ManyBody/Entropy/Template` | entropy of an ordered decomposition of a region |
| `ManyBody/Entropy/Typical` | typical projections of regional states |
| `ManyBody/PoissonWord` | words of local channels under Poisson clocks: omission of distant events, local constraint products, retained channels |
| `ManyBody/ReflectionPositivity` | spin Hamiltonians on the torus, reflection positivity, infrared bounds and long-range order |
| `ManyBody/Replica` | `AddedSite`, `BandMetric`, `Bell`, `CompressedSite`, `Configuration`, `Label`, `LowDefect`, `Metric`, `Symbol` |
| `ManyBody/Replica/AddedSite` | inserting a tensor power at an additional site |
| `ManyBody/Replica/BandMetric` | metrics of nested bands and the transport estimate: entropy gain, coherent integrals, energy |
| `ManyBody/Replica/Bell` | insertions of Bell vectors, their norms and restrictions, pinned factors and mean trees |
| `ManyBody/Replica/CompressedSite` | copies of the compressed auxiliary site |
| `ManyBody/Replica/Configuration` | coordinates of copies of a region, good and bad copies, merges, regional metrics |
| `ManyBody/Replica/Label` | irreducible labels of subsystems |
| `ManyBody/Replica/LowDefect` | the low-defect projection and its regional lower bounds |
| `ManyBody/Replica/Metric` | the replica metrics, their inverses, integral representations and marked ratios, similarity transforms |
| `ManyBody/Replica/NormComparison` | comparison of norms of replica vectors |
| `ManyBody/Replica/Symbol` | coherent symbols of operators on copies |
| `ManyBody/Subspace` | viable subspaces and their trimming; `Sampling` |
| `ManyBody/Subspace/Sampling` | random coordinate restriction of viable subspaces, its trimming and measurability |
| `ManyBody/Thermal` | Gibbs states: mutual information, decay of correlations, local approximation |
