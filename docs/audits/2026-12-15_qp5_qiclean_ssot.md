# Audit: Wave Q-P5 — Zero-TNLean Small-Module Folds and SSOT Proof Consolidation

Date: 2026-12-15  
Scope: Pure-QICLean Single Source of Truth and small-module consolidation (zero active TNLean direct module imports or declaration callers broken; all 242 public declarations across the 34 deleted modules preserved verbatim under their exact names, namespaces, and signatures).

After Waves Q-P1–Q-P4 and L5–L6 reduced the small-module ceiling to `51` across `14` directories, `49` of the `51` remaining small modules were directly imported by active TNLean files and only `2` (`CyclicProjections.lean` and `NachtergaeleLowerEndpoint.lean`) had zero active TNLean imports. Wave Q-P5 eliminates `34` of those `51` small modules — dropping the repository ceiling from **`51 → 17`** (`-34`, clearing **`9` entire directories to zero**) — by:

1. Compressing the 943-LOC `CyclicProjections.lean` to a ~220-LOC `Fin m` Fourier-projection proof folded into its sole caller `AbstractEigenvectors.lean` (`-720` LOC net, deleting 1 of the 2 remaining zero-TNLean small modules).
2. Folding `33` tightly coupled, zero-TNLean sibling or direct-dependency modules into their matching TNLean-imported small modules (keeping every TNLean-imported module path and every public declaration intact, while raising each small module to `≥ 3` public declarations as one coherent interface).
3. Deduplicating the 55-line proof of `Matrix.traceNorm_pureStateProj_sub_le` onto `Matrix.traceNorm_vecMulVec_sub_le` inside `AsymptoticPreparation.lean` (`-50` LOC).

## 1. Small-Module Folds (34 Files Deleted, Ceiling `51 → 17`, Net `-34`)

### A. `ManyBody/Entropy` (`5 → 0`, directory cleared)
1. `QICLean/Entropy/VonNeumann/AGSPFavorableEntropy.lean` → `QICLean/ManyBody/Entropy/AGSPRegionalEntropy.lean` (sole caller; 568 LOC; updated `docs/paper-gaps/aklv13_entropy_small_shrinking.tex`).
2. `QICLean/Algebra/OperatorSchmidt/OperatorRightContraction.lean` → `QICLean/ManyBody/Entropy/Cut/RegionalRightContraction.lean` (sole caller; 165 LOC).
3. `QICLean/ManyBody/Entropy/Cut/SubregionCut.lean` → `QICLean/ManyBody/Entropy/Cut/RightLocalLift.lean` (247 LOC).
4. `QICLean/ManyBody/Entropy/Cut/RegionTensorSplitting.lean` → `QICLean/ManyBody/Entropy/Cut/SupportedOperatorSchmidtWords.lean` (258 LOC).
5. `QICLean/ManyBody/Entropy/CutRankOverlap.lean` → `QICLean/ManyBody/Entropy/ViableSubspaceEntropy.lean` (271 LOC).

### B. `ManyBody/Subspace` (`1 → 0`, directory cleared)
6. `QICLean/ManyBody/Subspace/TrimmingInvariance.lean` → `QICLean/ManyBody/Subspace/ReferenceFilterTrimming.lean` (342 LOC).

### C. `ManyBody/Sites` (`1 → 0`, directory cleared)
7. `QICLean/ManyBody/Sites/SiteAction.lean` → `QICLean/ManyBody/Sites/SupportedUnitary.lean` (212 LOC).

### D. `ManyBody/Dynamics` (`1 → 0`, directory cleared)
8. `QICLean/ManyBody/Dynamics/ProductFormula.lean` → `QICLean/ManyBody/Dynamics/SwappedDoubledInteraction.lean` (195 LOC; updated `docs/paper-gaps/hastings05_planar_domain_scope.tex`).

### E. `Representation` (`1 → 0`, directory cleared)
9. `QICLean/Representation/Twirl/UnitaryTwirl.lean` → `QICLean/Representation/Twirl/FiniteGroupUnitaryAverage.lean` (258 LOC).

### F. `Circuit/Model` (`1 → 0`, directory cleared)
10. `QICLean/Channel/Positive/PureStateTraceNorm.lean` → `QICLean/Circuit/Model/AsymptoticPreparation.lean` (sole caller; deduplicated `Matrix.traceNorm_pureStateProj_sub_le` via `Matrix.traceNorm_vecMulVec_sub_le`, dropping unused `UnitPhaseScalar` import; 205 LOC).

### G. `Circuit/Party` (`1 → 0`, directory cleared)
11. `QICLean/Circuit/Party/Sheet/Stack.lean` → `QICLean/Circuit/Party/Sheet/TaggedBirthDeath.lean` (482 LOC).

### H. `Entropy` (`4 → 0`, directory cleared)
12. `QICLean/Entropy/Renyi/SupportCompressedEntropy.lean` → `QICLean/Entropy/MutualInformation/OperatorSchmidt.lean` (sole caller; 621 LOC).
13. `QICLean/Entropy/MutualInformation/PhysicalBufferOverlap.lean` → `QICLean/Entropy/MutualInformation/EffectMutualInformation.lean` (374 LOC).
14. `QICLean/Entropy/MutualInformation/PurificationSplitting.lean` → `QICLean/Entropy/MutualInformation/ProductMarginals.lean` (direct importer; 399 LOC).
15. `QICLean/Entropy/StrongSubadditivity/EqualitySeparability.lean` → `QICLean/Entropy/StrongSubadditivity/PositiveOverlappingProduct.lean` (832 LOC).

### I. `Spectral` (`5 → 0`, directory cleared)
16. `QICLean/Spectral/Eigenvalue/RitzSubspace.lean` → `QICLean/Spectral/Eigenvalue/PositiveRayleighEigenvalue.lean` (278 LOC).
17. `QICLean/Spectral/Filter/ExponentialWeights.lean` → `QICLean/Spectral/LowEnergy/ExponentialWeightRestriction.lean` (direct dependency; 496 LOC).
18. `QICLean/Spectral/LowEnergy/ChebyshevViability/ActualCluster.lean` → `QICLean/Spectral/LowEnergy/Cluster.lean` (652 LOC).
19. `QICLean/Spectral/LowEnergy/StateCount.lean` → `QICLean/Spectral/LowEnergy/RelativeLowEnergyCloseness.lean` (250 LOC; updated `docs/paper-gaps/hastings05_final_state_count.tex`).
20. `QICLean/Spectral/Perturbation/HermitianSpectrumPerturbation.lean` → `QICLean/Spectral/Perturbation/ClusterNormPerturbation.lean` (430 LOC).

### J. `Channel` (`5 → 1`, `-4`)
21. `QICLean/Channel/Peripheral/Irreducible/CyclicProjections.lean` (943 LOC, zero-TNLean) → compressed to a ~220-LOC `Fin m` Fourier-projection proof and folded into its sole caller `QICLean/Channel/Peripheral/Irreducible/AbstractEigenvectors.lean` (680 LOC total; preserves exact signature of `exists_cyclic_projections_of_peripheral_unitary`).
22. `QICLean/Channel/FixedPoint/DirectSum/DirectSumTraceAdjoint.lean` → `QICLean/Channel/FixedPoint/DirectSum/DirectSumBlockRetraction.lean` (447 LOC).
23. `QICLean/Channel/Positive/DecomposablePPT.lean` → `QICLean/Channel/Positive/PositiveSkolemNoether.lean` (189 LOC; updated `docs/paper-gaps/wolf_breuer_hall_even_dim_restriction.tex`).
24. `QICLean/Channel/Semigroup/GeneratorDefs.lean` → `QICLean/Channel/Semigroup/CPClosure.lean` (275 LOC).

### K. `Algebra` (`9 → 3`, `-6`)
25. `QICLean/Algebra/Hermitian/MaximallyMixed.lean` → `QICLean/Algebra/Hermitian/FrameOperator.lean` (101 LOC).
26. `QICLean/Algebra/Matrix/EntrywiseConjugation.lean` → `QICLean/Algebra/Matrix/MatrixInvolutionConjugation.lean` (153 LOC; updated prose reference in `Channel/Peripheral/Spectrum/AntilinearConjugation.lean`).
27. `QICLean/Algebra/Matrix/BlockCongruence.lean` → `QICLean/Algebra/Matrix/MatrixDensitySum.lean` (130 LOC).
28. `QICLean/Algebra/Matrix/SeedKernelCompletion.lean` → `QICLean/Algebra/Matrix/MatrixSingleSpan.lean` (96 LOC).
29. `QICLean/Algebra/Polynomial/OrderedPolynomialGaps.lean` → `QICLean/Algebra/Word/CoreWordCoefficients.lean` (direct dependency; 518 LOC).
30. `QICLean/Algebra/Word/TaggedInterleavings.lean` → `QICLean/Algebra/Word/FunctionalWordComparison.lean` (313 LOC).

### L. `Analysis` (`12 → 8`, `-4`)
31. `QICLean/Analysis/Real/BellOverlapLogBound.lean` → `QICLean/Analysis/Real/LogRankRounding.lean` (260 LOC).
32. `QICLean/Analysis/Real/FiniteExponentialRetainedMass.lean` → `QICLean/Analysis/Real/InformationResetScalar.lean` (257 LOC).
33. `QICLean/Analysis/Norm/ApproximateContractionRescaling.lean` → `QICLean/Analysis/Norm/ExpectationOverlap.lean` (148 LOC; updated prose reference in `Analysis/TensorProduct/TensorProductContraction.lean`).
34. `QICLean/Analysis/Norm/MinimumGain.lean` → `QICLean/Analysis/Norm/PrincipalSubmatrixNorm.lean` (322 LOC).

## 2. Pre-Existing Lean v4.37 Linter Cleanups Across Compiled Closure

While compiling all 530 modified and transitive-importer modules under `-DwarningAsError=true`, pre-existing Lean v4.37 linter warnings were cleared cleanly across 26 files without altering any public TNLean-facing signature:

- **Deprecated APIs**: `Real.exp_nat_mul` → `Real.exp_natCast_mul` (`Spectral/LowEnergy/HierarchicalProjection.lean`, `ManyBody/Replica/RelativePin.lean`); `Module.End.mul_apply` → `mul_apply_eq_comp` (`ManyBody/Hamiltonian/Translation.lean`, `Channel/Peripheral/Asymptotic/PrimitivePositiveMap.lean`); `Matrix.rank_eq_finrank_span_row` → `Matrix.finrank_span_range_row` (`Channel/Semigroup/KossakowskiRank.lean`); `FiniteDimensional.complete` → `FiniteDimensional.completeSpace` (`Channel/Semigroup/ReducibleQDS/GeneratorCompression.lean`); `Submodule.closed_of_finiteDimensional` → `Submodule.isClosed_of_finiteDimensional` (`ManyBody/Hamiltonian/GaussianFilterTruncation.lean`); `Finset.nonempty_iff_ne_empty` → `Finset.ne_empty_iff_nonempty` (`ManyBody/Replica/Bell/PinnedSharpTree.lean`, `ManyBody/Replica/Bell/SchmidtBellPhysicalWitness.lean`).
- **Numeric projections & unused simp/binder warnings**: replaced `.1`/`.2` on `Subtype`/`Fin` with `.val`/`.property`/`.isLt` across `ManyBody/Entropy/Cut/RegionalRightContraction.lean`, `ManyBody/Entropy/Cut/RightLocalLift.lean`, `ManyBody/Entropy/RegionPurificationSplitting.lean`, `ManyBody/Entropy/Typical/CompressedTypicalSiteCoordinates.lean`, `ManyBody/Hamiltonian/Chain/ThreeWaySplitting.lean`, `ManyBody/Hamiltonian/FrustrationFreeSweep.lean`, `ManyBody/PoissonWord/Thinning.lean`, `ManyBody/PoissonWord/LatticeOmission.lean`, `ManyBody/PoissonWord/LocalConstraintProducts.lean`, `Probability/PoissonWord/Thinning.lean`, `Representation/Twirl/ReplicaSpectralLaw.lean`, `Representation/Permutation/SignedPermutationSpan.lean`, `Channel/Wigner/Rigidity.lean`, `Circuit/Party/Effect/Replacement.lean`, `Circuit/Party/Compression/SourceReplacement/CorrectedTerm.lean`, `Circuit/Party/Compression/SourceReplacement/Columns.lean` (plus two unused `mul_apply` simp arguments), `Circuit/Party/Compression/SourceSampling/SchmidtCoordinates.lean`, `Circuit/Party/Compression/CorrectedSources/Partition.lean`, `Circuit/Party/Compression/CorrectedSources/CrossingVectors.lean`, `Circuit/Party/Compression/CorrectedSources/InputFrames.lean`, `Circuit/Party/Compression/CorrectedSources/InputVectors.lean`, and `Circuit/Party/Compression/CorrectedSources/SideCoordinates.lean`.
- **Long declaration & unused `DecidableEq`**: extracted private `conjTranspose_ambientSupportEmbedding_mul` in `Entropy/Markov/AmbientMarkovBipartiteBlockForm.lean` (`207 → 194` lines) and dropped unused `[DecidableEq n]` on zero-TNLean `Kraus.isPositivityImproving_mapLM_of_span_eq_top` in `Kraus/Wielandt/ZeroErrorCapacity.lean`.

## 3. Retained Small Modules (`17` Remaining Across `5` Directories)

Only `17` small modules remain repository-wide (`Algebra: 3`, `Analysis: 8`, `Channel: 1`, `Kraus: 4`, `ManyBody/Hamiltonian: 1`):
- `16` are directly imported by active TNLean modules (including the two tactic/attribute modules `Algebra/Combinatorics/GeneralizeDecide.lean` and `Kraus/Tactic/Attr.lean`).
- Only `1` zero-TNLean small module remains in the entire 2,150-module library: `QICLean/ManyBody/Hamiltonian/Martingale/NachtergaeleLowerEndpoint.lean` (605 LOC false-source counterexample importing 766-LOC `NachtergaeleFullRangeEstimate.lean`, which cannot be folded without exceeding the 1,000-line file limit).

## 4. Verification Summary

- **Strict topological compilation**: all `530/530` modified and transitive-importer modules (including regenerated aggregators and `QICLean.lean`) compiled via `lake env lean` with `-DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true -DmaxSynthPendingDepth=3 -Dweak.linter.mathlibStandardSet=true -DwarningAsError=true` — **0 errors, 0 warnings, 0 modules ≥ 45s**.
- **Blueprint & policy checks**: `blueprint_lean_sync.py --root . --ci --report-duplicate-tags` (`15,913 / 15,913`, 100.0%), `generate_import_aggregators.py --check`, `check_import_layers.py --base-ref origin/main`, `check_small_lean_modules.py --base-ref origin/main` (`51 → 17`), `check_oversized_lean_files.py`, `check_pass_through_declarations.py --base-ref origin/main` (0), `check_numbered_lean_files.py`, `check_reader_facing_prose.py`, `test_architecture_policies.py` (55/55 OK), `test_lean_file_policies.py` (25/25 OK).
- **Zero TNLean breakage**: verified `0` active TNLean direct imports broken across all 34 deleted files and `0` missing public declarations across all 242 relocated declarations.
