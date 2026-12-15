# Audit: Wave Q-P4 — Core Small-Module Folds Across `Algebra`, `Analysis`, `Channel`, `Entropy`, `ManyBody`, `Representation`, and `Spectral`

Date: 2026-12-15  
Scope: Pure-QICLean small-module consolidation (zero active TNLean direct module imports or declaration callers broken; `Spectral/Peripheral*`, `Channel/PerronFrobenius*`, `Channel/Peripheral/Irreducible/*`, and `Channel/FixedPoint/Weighted/CanonicalGauge*` untouched for the upcoming L5+L6 lockstep PR).

Every deleted module below was verified to have **0 direct imports in TNLean** (excluding `TNLean/Archive/`). Every public declaration was relocated verbatim under its exact name, namespace, and signature into its natural object or sole-caller module, preserving full transitive availability for TNLean callers of `renyiEntropy` and `Module.End.hasEigenvalue_adjoint_iff`.

## 1. Small-Module Folds (27 Files Deleted, Ceiling `88 → 58`, Net `-30`)

### A. `Algebra/` (`13 → 9`, `-4`)
1. `QICLean/Algebra/Combinatorics/StoppedHalving.lean` → `QICLean/ManyBody/Subspace/Sampling/CanonicalHalfSamplingDimension.lean` (sole caller; `-1`).
2. `QICLean/Algebra/Combinatorics/UnionCoefficientBound.lean` → `QICLean/Algebra/Combinatorics/FinsetEnumeration.lean` (`-2`: deleted `UnionCoefficientBound` and raised TNLean-imported `FinsetEnumeration` from `2 → 3` public declarations; updated caller `QICLean/Analysis/ClusterExpansion/Path.lean`).
3. `QICLean/Algebra/Module/MultilinearSelectedSum.lean` → `QICLean/Circuit/Party/Compression/SourceReplacement/Contraction.lean` (sole caller; `-1`).

### B. `Analysis/` (`19 → 12`, `-7`)
4. `QICLean/Analysis/Isometry/FiniteOrbit.lean` → `QICLean/ManyBody/Hamiltonian/TranslationCommutator.lean` (sole caller; preserved the `**Local fix (arbitrary momentum denominators, lines 1644–1654):**` marker referencing `docs/paper-gaps/hastings05_translation_supercell.tex`; `-1`).
5. `QICLean/Analysis/Projection/PerpendicularShrinking.lean` → `QICLean/Analysis/Projection/ProductOverlapReplacement.lean` (`-2`: deleted `PerpendicularShrinking` and raised TNLean-imported `ProductOverlapReplacement` from `2 → 3` public declarations; updated callers `Channel/Schmidt/ProductOverlapBootstrap.lean` and `Spectral/Filter/DensityPowerIteration.lean`).
6. `QICLean/Analysis/Real/CappedGeometricSum.lean` → `QICLean/Entropy/VonNeumann/AGSPFavorableEntropy.lean` (sole caller; `-1`).
7. `QICLean/Analysis/Real/MinimumEnvelope.lean` → `QICLean/ManyBody/Entropy/Filter/Regularized/RadiusDerivative.lean` (`-1`; dropped redundant import in `MinimizerStationarity.lean` and fixed pre-existing `linter.style.numericProjections` and deprecated `lipschitzOnWith_of_nnnorm_deriv_le` warnings in `RadiusDerivative.lean`).
8. `QICLean/Analysis/Real/OptimizerStability.lean` → `QICLean/Entropy/Conditional/Optimizer.lean` (sole caller; `-1`).
9. `QICLean/Analysis/Real/SublinearRemainder.lean` → `QICLean/Representation/Bell/LabelDimensionRemainder.lean` (`-1`; updated caller `ManyBody/Replica/LowDefect/GlobalSchmidtBell.lean`).

### C. `Channel/` (`14 → 12`, `-2`) & `ManyBody/Entropy/` (`-1` double-drop)
10. `QICLean/Channel/Schmidt/PureApproximationSpectralTail.lean` → `QICLean/ManyBody/Entropy/Cut/RegionTraceNorm.lean` (sole caller; `-2` total: `-1` in `Channel` and `-1` in `ManyBody/Entropy` as TNLean-imported `RegionTraceNorm` rises from `2 → 4` public declarations).
11. `QICLean/Channel/Schmidt/PureMarginalApproximation.lean` → `QICLean/Circuit/Compile/DilationOutput.lean` (sole caller; `-1`).

### D. `Entropy/` (`6 → 4`, `-2`)
12. `QICLean/Entropy/Recovery/PetzRecoverySupport.lean` → `QICLean/Entropy/Recovery/PetzEqualityPrerequisites.lean` (`-1`; dropped redundant import in `WeylSupportPetzRecovery.lean`).
13. `QICLean/Entropy/Renyi/Defs.lean` → `QICLean/Entropy/Renyi/VonNeumannBound.lean` (`-1`; updated `FlatDensityEntropy.lean`, `Smooth.lean`, and `Tail.lean`, preserving transitive availability of `renyiEntropy` for all TNLean importers).

### E. `ManyBody/Dynamics/` (`3 → 1`, `-2`)
14. `QICLean/ManyBody/Dynamics/RingPropagation.lean` → `QICLean/ManyBody/Hamiltonian/RingGaussianFilter.lean` (sole caller; `-1`).
15. `QICLean/ManyBody/Dynamics/SupportedGaussianIntegral.lean` → `QICLean/ManyBody/Dynamics/DisjointRelativeEvolution.lean` (`-1`; updated callers `ManyBody/Hamiltonian/Chain/RelativeGenerator.lean` and `ManyBody/Hamiltonian/PlaneLocalization.lean`).

### F. `ManyBody/Entropy/` (`7 → 5`, `-2` including `RegionTraceNorm` above)
16. `QICLean/ManyBody/Entropy/ReplicaSwap.lean` → `QICLean/ManyBody/Entropy/SumSitesProduct.lean` (`-1`; dropped redundant import in `ManyBody/Entropy/InformationReset.lean`, extracted private `local_error_le_exp_mul_rpow` to clear pre-existing `linter.longDeclaration` on `information_reset_of_supported_localization`, and replaced `.1`/`.2` subtype numeric projections).

### G. `ManyBody/Hamiltonian/` (`2 → 1`, `-1`)
17. `QICLean/ManyBody/Hamiltonian/HardTruncation.lean` → `QICLean/ManyBody/Hamiltonian/DisjointRegionalGround.lean` (`-1`; preserved the `**Local fix (cutoff, constants and window count):**` marker on `exists_region_hard_truncation_spectral_comparison` and updated `\doclink` references in `docs/paper-gaps/akl14_hadamard_bound_scope.tex` and `docs/paper-gaps/alvv16_hard_truncation_windows.tex`).

### H. `ManyBody/Replica/` (`4 → 0`, `-4`, directory cleared)
18. `QICLean/ManyBody/Replica/BandMetric/Proposition.lean` → `QICLean/ManyBody/Replica/BandMetric/Energy.lean` (`-1`; updated callers `IntegratedEntropy.lean` and `RelativePinBound.lean`).
19. `QICLean/ManyBody/Replica/CompressedSite/CompressedTypicalLabelSequence.lean` → `QICLean/ManyBody/Replica/CompressedSite/CompressedTypicalLabelMass.lean` (`-1`).
20. `QICLean/ManyBody/Replica/CompressedSite/CompressedTypicalExponentialDomination.lean` → `QICLean/ManyBody/Replica/Bell/PinnedSharpLeaf.lean` (sole caller; `-1`).
21. `QICLean/ManyBody/Replica/Configuration/PhysicalSingletonEntropy.lean` → `QICLean/ManyBody/Replica/Configuration/PhysicalSingletonDensity.lean` (`-1`; updated caller `ManyBody/Replica/LowDefect/ComponentInverseSharp.lean`).

### I. `Representation/` (`2 → 1`, `-1`)
22. `QICLean/Representation/SchurWeyl/SchurSectorMass.lean` → `QICLean/Representation/SchurWeyl/HighLabelWindow.lean` (`-1`; dropped redundant import in `Representation/Bell/ReplicaPrevector.lean`).

### J. `Spectral/` (`10 → 5`, `-5`)
23. `QICLean/Spectral/Eigenvalue/AdjointEigenvalues.lean` → `QICLean/Spectral/Eigenvalue/EigenspaceMap.lean` (`-1`; updated caller `Channel/Peripheral/Spectrum/AdjointSpectrum.lean`, preserving transitive availability of `Module.End.hasEigenvalue_adjoint_iff` for all TNLean importers).
24. `QICLean/Spectral/Eigenvalue/KrausStateEffectCoupling.lean` → `QICLean/Spectral/Eigenvalue/SupportCompressionNorming.lean` (`-1`).
25. `QICLean/Spectral/Eigenvalue/ShiftedDensityClipping.lean` → `QICLean/ManyBody/Entropy/Filter/Regularized/ListCoordinates.lean` (sole caller; `-1`).
26. `QICLean/Spectral/Filter/UntrimmedTensorFamilyPowers.lean` → `QICLean/Analysis/Parameter/QuantitativeFilterIteration.lean` (`-1`).
27. `QICLean/Spectral/Jordan/UnitarySchurTriangularization.lean` → `QICLean/Spectral/Jordan/Similarity.lean` (`-1`; updated callers `Channel/Determinant/KrausRankTwo.lean` and `Channel/Peripheral/Asymptotic/SchurAsymptoticConvergence.lean`).

## 2. Retained Zero-TNLean Small Modules (Explicitly Deferred)

Only 3 zero-TNLean small modules remain out of 58 total (the other 55 are directly imported by active TNLean modules):
- `QICLean/Channel/Peripheral/Irreducible/CyclicProjections.lean` (943 LOC; cannot be folded without exceeding the 1,000-line file limit, and in `Channel/Peripheral/Irreducible/*` reserved for L5+L6).
- `QICLean/Channel/PerronFrobenius/SpectralRadiusEigenvector.lean` (261 LOC; explicitly reserved for the L5+L6 lockstep PR).
- `QICLean/ManyBody/Hamiltonian/Martingale/NachtergaeleLowerEndpoint.lean` (605 LOC; imports 766-LOC `NachtergaeleFullRangeEstimate.lean`, so folding would exceed the 1,000-line file limit).

## 3. Pre-Existing Build & Linter Cleanups Uncovered in Touched Modules

While compiling and running strict-elaboration checks (`-DwarningAsError=true`) across all modified modules and their transitive dependencies, the following pre-existing issues were resolved without changing any downstream behavior:

- **Pre-existing `main` build regressions (2 files)**:
  - `QICLean/ManyBody/Entropy/MutualInformationPerturbation.lean`: added `rw [← Matrix.traceNorm_eq_re_trace_abs]` after `traceDistance` was unified onto `traceNorm (ρ - σ) / 2` in Wave Q-P2 (`7c29e630`).
  - `QICLean/Probability/Measurable/MatrixFamilySupportMeasurable.lean`: replaced direct `.measurable` on Pi-codomain continuous maps with `Measurable.of_eval fun i ↦ ...` to avoid missing `BorelSpace (ι → Matrix m n ℂ)` synthesis.
- **Pre-existing Lean v4.37 linter warnings in touched files (8 files)**:
  - `QICLean/Analysis/Parameter/QuantitativeFilterIteration.lean`: `Real.exp_nat_mul` → `Real.exp_natCast_mul`.
  - `QICLean/Channel/Schmidt/ProductOverlapBootstrap.lean`: weakened `[Fintype n]` → `[Finite n]` on `schmidtRank_smul_eq_of_ne_zero` and private `exists_product_of_schmidtRank_le_one` (`linter.unusedFintypeInType`; strictly more general).
  - `QICLean/Entropy/Recovery/WeylSupportPetzRecovery.lean`: removed two redundant `all_goals` combinators.
  - `QICLean/ManyBody/Entropy/Filter/Regularized/RadiusDerivative.lean`: replaced `.1` with `.val` and `lipschitzOnWith_of_nnnorm_deriv_le` with `lipschitzOnWith_of_nnNorm_deriv_le`.
  - `QICLean/ManyBody/Entropy/InformationReset.lean`: extracted private `local_error_le_exp_mul_rpow` to satisfy `linter.longDeclaration` and replaced subtype `.1`/`.2` numeric projections.
  - `QICLean/ManyBody/Entropy/SumSitesProduct.lean`, `QICLean/ManyBody/Hamiltonian/Chain/RelativeGenerator.lean`, and `QICLean/ManyBody/Hamiltonian/PlaneLocalization.lean`: replaced subtype `.1`/`.2` numeric projections with `.val`/`.property`.

## 4. Ceiling Summary (`scripts/small_lean_module_ceilings.txt`)

Total recorded small-module ceiling drops from **`88 → 58`** (`-30`), clearing `ManyBody/Replica` (`4 → 0`) entirely. Every modified file remains well under 1,000 lines, and all import-layer, sublayer, mutual-directory, pass-through, blueprint-sync, and strict-elaboration checks pass with zero warnings.
