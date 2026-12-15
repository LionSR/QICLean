# Audit: Wave Q-P2 + Q-P3 — Norm/Frobenius/Filter/Kronecker SSOT and `Circuit/Party` Small-Module Folds

Date: 2026-12-15  
Scope: Pure-QICLean Single Source of Truth cleanup (zero active TNLean symbol callers or direct module importers broken).

Per `CLAUDE.md` and `docs/project_conventions.md`, QICLean does not retain dead declarations solely as `@[deprecated]` compatibility aliases; every retired declaration and deleted module below was verified to have zero active references in TNLean (excluding `TNLean/Archive/`).

## 1. Wave Q-P2: Norms / Schatten / Frobenius / Filter / Kronecker SSOT

### A. Weighted Frobenius Inner Product (`FrobeniusHilbert.lean` & `WeightedSupertrace.lean`)

- Generalized `Matrix.rhoWeighted_inner`, `Matrix.rhoWeighted_norm_sq`, `Matrix.rhoWeightedEquivEuclidean`, `Matrix.rhoWeightedEquivEuclidean_apply`, and `Matrix.rhoWeightedEquivEuclidean_symm_apply` in `QICLean/Analysis/Norm/FrobeniusHilbert.lean` from `Fin D` to arbitrary finite index types (`[Fintype n]` / `[DecidableEq n]`), remaining 100% compatible with all TNLean callers (`Matrix.rhoWeighted_inner ρ hρ`, `Matrix.rhoWeighted_norm_sq ρ hρ`).
- Deleted ~150 LOC of private copy-pasted weighted-Frobenius boilerplate in `QICLean/Analysis/Norm/WeightedSupertrace.lean` (`entryL2Norm`, `norm_frobeniusEquivEuclidean_eq_entryL2Norm`, `entryL2Norm_eq_frobenius_norm`, `weightedEquivEuclidean`, `entryL2Norm_mul_sqrt_eq_weighted_norm`, `norm_trace_conjTranspose_mul_le_entryL2Norm`), reusing `Matrix.frobeniusEquivEuclidean`, `Matrix.inner_frobeniusEquivEuclidean`, `Matrix.rhoWeightedEquivEuclidean`, `Matrix.frobenius_norm_transpose`, and `weighted_matrix_norm_instances`.
- Retained `QICLean/Analysis/Norm/WeightedSupertrace.lean` and the exact signature of `Matrix.norm_trace_comp_two_sided_mul_le_weighted` (actively imported and called by `TNLean/MPS/ParentHamiltonian/ProjectorDefect/FNWBoundaryEstimate.lean`).

### B. Schatten Norm Bridges & Deduplication (`SchattenVariational.lean` & `SchattenAndRussoDye.lean`)

- Added canonical bridges `Matrix.schattenNorm_one` (`schattenNorm A 1 = traceNorm A`) and `Matrix.schattenNorm_two` (`schattenNorm A 2 = ‖A‖` in Frobenius norm) in `QICLean/Analysis/TraceInequality/SchattenVariational.lean`, and simplified private `abs_unitary_mul_cfc` via `Matrix.abs_unitary_mul`.
- Replaced the 47-line hand-rolled unitary-invariance proof for `schattenNorm · 1` in `QICLean/Analysis/Majorization/SchattenAndRussoDye.lean` with a 2-line proof using `Matrix.schattenNorm_one`, `Matrix.traceNorm_mul_unitary`, and `Matrix.traceNorm_unitary_mul`.

### C. Trace Distance SSOT (`TraceDistance.lean`)

- Redefined `Matrix.traceDistance ρ σ := traceNorm (ρ - σ) / 2` in `QICLean/Analysis/TraceNorm/TraceDistance.lean` (verified zero TNLean unfolders), turning `Matrix.traceDistance_eq_traceNorm` into `rfl` and simplifying `Matrix.traceDistance_nonneg`.
- Updated the four internal QICLean proof sites that unfolded `traceDistance` directly (`QICLean/Analysis/TraceNorm/PureStateTraceDistance.lean`, `QICLean/Channel/Schmidt/PureInputIsometryDiscrimination.lean`, `QICLean/Channel/Schmidt/PureMarginalApproximation.lean`, and `QICLean/ManyBody/Entropy/Filter/Regularized/MinimizerStationarity.lean`).

### D. Rectangular Generalization in `Variational.lean`

- Generalized `Matrix.traceNorm_le_sqrt_dim_mul_frobenius_norm` in `QICLean/Analysis/TraceNorm/Variational.lean` from square `Matrix (Fin D) (Fin D) ℂ` to arbitrary rectangular `Matrix m n ℂ` (`traceNorm A ≤ Real.sqrt (Fintype.card n) * ‖A‖`), matching `Matrix.frobenius_norm_le_traceNorm`. Verified zero TNLean callers; updated the three QICLean call sites that required `Fintype.card_fin` (`ReferenceReplacementOptimization.lean`, `TraceMemoryPullback.lean`, `SchurAsymptoticConvergence.lean`).

### E. Retired Declarations (6 Declarations, Verified 0 TNLean Callers)

1. **`Entropy.localLiftₗ`** (`QICLean/ManyBody/Entropy/Filter/Stationarity.lean`) — superseded by `(ManyBody.placeHom (X := fun v ↦ Fin (n v)) D).toLinearMap`; migrated all QICLean call sites (`Stationarity.lean`, `Clipping.lean`, `PatchStationarity.lean`, `Maximizer.lean`, `ZeroFloorEnergy.lean`, `SchmidtPinning.lean`).
2. **`Entropy.toEuclideanLin_mul_apply'`** (`QICLean/ManyBody/Entropy/Filter/Stationarity.lean`) — exact duplicate of `Entropy.toEuclideanLin_mul_apply` / `Matrix.toEuclideanLin_mul_apply`; migrated all QICLean call sites (`Stationarity.lean`, `Clipping.lean`, `PatchStationarity.lean`, `Regularized/Marginal.lean`).
3. **`Entropy.localLift_injective`** (`QICLean/ManyBody/Entropy/Filter/Power.lean`) — superseded by `ManyBody.place_injective`; migrated sole call site in `Power.lean` and updated `blueprint/src/chapter/ch13_marginal_tails.tex`.
4. **`Entropy.localLiftCLM`** & **`Entropy.localLiftCLM_apply`** (`QICLean/ManyBody/Entropy/Filter/Power.lean`) — superseded by `(ManyBody.placeHom ...).toLinearMap.toContinuousLinearMap` and `ManyBody.norm_place_le` (strictly tightening `Entropy.norm_chainPow_le` to eliminate the operator-norm factor); updated `blueprint/src/chapter/ch13_marginal_tails.tex`.
5. **`Matrix.l2_opNorm_kronecker_le`** (`QICLean/Analysis/Norm/KroneckerOperatorNorm.lean`) — superseded by exact equality `Matrix.l2_opNorm_kronecker` (moved together with `Matrix.exists_unit_toEuclideanLin_norm_eq_l2_opNorm` from `KroneckerNormExact.lean` into `KroneckerOperatorNorm.lean`, and still re-exported by `KroneckerNormExact.lean`); migrated all QICLean call sites (`MatrixKroneckerContraction.lean`, `DetailedBalance.lean`, `SystemUpdate.lean`) and updated `blueprint/src/chapter/ch09_channel_asymptotics_detailed_balance.tex`.

### F. Retained / Skipped Candidates (Zero-TNLean-Breakage & Scope Discipline)

- **`EuclideanSpace.vecKron`** (`QICLean/Analysis/Norm/MatrixKroneckerContraction.lean`): retained untouched because TNLean has 35 active references across 9+ files including `simp only [..., EuclideanSpace.vecKron, Finset.prod_mul_distrib]` (`TNLean/PEPS/Approximation/Protocol/DyadicProtocolInitialStep.lean:95`) and `simp [EuclideanSpace.vecKron]` (`TNLean/PEPS/Approximation/PartyCircuit/SourceBlockMatrix.lean:54`), which would break if `EuclideanSpace.vecKron` unfolded through `Matrix.vecKronecker`.
- **`Matrix.pureStateProj`, `Matrix.IsUnitVector`, `Matrix.AreOrthogonal`** (`QICLean/Analysis/Order/DensityMatrix.lean`): retained because they are concise domain-specific abstractions embedded across 16 QICLean files and 4 blueprint chapters (`ch02`, `ch09`, `ch12`, `ch23`) without a single cleaner canonical replacement.

## 2. Wave Q-P3: `Circuit/Party` Small-Module Folds (`14 → 1`, 11 Files Deleted)

All 11 deleted modules were verified to have **0 active TNLean imports**. Every public declaration is preserved under its exact name, and every receiving file remains well below 1000 LOC with 0 import-layer violations:

1. `QICLean/Circuit/Party/Syntax/LocalProduct.lean` → `QICLean/Circuit/Party/Syntax/Local.lean` (-1 small module).
2. `QICLean/Circuit/Party/Source/ZeroPartyGate.lean` → `QICLean/Circuit/Party/Source/LocalPart.lean` (-1 small module; `ExteriorScalar.lean` already imports `LocalPartCoarsen` → `LocalPart`).
3. `QICLean/Circuit/Party/Source/GroupedElimination.lean` → `QICLean/Circuit/Party/Monomial/WeightedGate.lean` (-1 small module).
4. `QICLean/Circuit/Party/Compression/CorrectedSources/SchmidtOutput.lean` → `QICLean/Circuit/Party/Compression/CorrectedSources/TensorPartition.lean` (-2 small modules: `SchmidtOutput` deleted and `TensorPartition` rises from 2 → 4 public declarations while preserving the TNLean-imported module `TensorPartition`).
5. `QICLean/Circuit/Party/Compression/CorrectedSources/SideInput.lean` → `QICLean/Circuit/Party/Compression/CorrectedSources/BranchOutput.lean` (-1 small module).
6. `QICLean/Circuit/Party/Compression/PartialExpansion/SubstitutionResidual.lean` → `QICLean/Circuit/Party/Compression/SourceReplacement/CorrectedContraction.lean` (-1 small module).
7. `QICLean/Circuit/Party/Compression/SourceSampling/SampledContraction.lean` + `SampledPhysicalSum.lean` → `QICLean/Circuit/Party/Compression/SourceSampling/PhysicalSum.lean` (-3 small modules: both deleted and `PhysicalSum` rises from 1 → 3 public declarations while preserving the TNLean-imported module `PhysicalSum`).
8. `QICLean/Circuit/Party/Compression/SourceSampling/PhysicalDensity.lean` → `QICLean/Circuit/Party/Compression/SourceSampling/ExteriorFactor.lean` (-1 small module).
9. `QICLean/Circuit/Party/Compression/SourceSampling/BranchEstimate.lean` + `CorrectedTermBound.lean` → `QICLean/Circuit/Party/Compression/SourceSampling/Approximation.lean` (-2 small modules; removed the two deleted entries from `party_probability` in `scripts/check_import_layers.py`).

Retained small module in `Circuit/Party`: `QICLean/Circuit/Party/Sheet/TaggedBirthDeath.lean` (directly imported by `TNLean/PEPS/Approximation/Frames/FrameBoundedChanges.lean`).

Net ceiling delta in `scripts/small_lean_module_ceilings.txt`: `Circuit/Party: 14 → 1` (total small-module ceiling `101 → 88`).
