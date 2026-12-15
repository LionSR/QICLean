# Audit: Wave L6 — Unify Irreducible Perron-Frobenius, Ergodicity, and Fixed-Point Algebra SSOT

Date: 2026-12-15  
Scope: Lockstep QICLean Single Source of Truth cleanup across `Channel/Irreducible/`, `Channel/PerronFrobenius/`, `Channel/FixedPoint/`, and `Channel/KrausMap/KrausGauge.lean` (downstream TNLean consumers will be updated in the paired lockstep pin-bump PR).

Per `CLAUDE.md` and `docs/project_conventions.md`, QICLean does not retain dead declarations solely as `@[deprecated]` compatibility aliases; every retired or relocated declaration below is superseded by a strictly more general or already-canonical declaration, all non-`Archive` QICLean callers have been migrated, and all blueprint `\lean{...}` tags and paper-gap notes have been updated.

## 1. Deleted and Folded Modules (9 Files Deleted)

| Former module (deleted) | Action | Declarations retired / relocated | Canonical replacement / destination |
|---|---|---|---|
| `QICLean/Channel/Irreducible/PerronFrobenius.lean` | Deleted (−1 small module) | Retired `exists_posDef_eigenvector_of_irreducible_cp`, `eigenvalue_unique_of_irreducible_cp` | `exists_posDef_eigenvector_of_irreducible_positive_of_ne_zero`, `positive_eigenvalue_eq_perron_of_irreducible_positive` (`CollatzWielandt.lean`) |
| `QICLean/Channel/Irreducible/KrausSetup.lean` | Deleted | Retired `IsIrreducibleMap.map_posSemidef_ne_zero`, `IrreducibleCPKrausSetup`, `irreducibleCPKrausSetup`, `IrreducibleCPKrausSetup.exists_nonzero_kraus`, `IrreducibleCPKrausSetup.exists_posDef_adjoint_eigenvector`, `Kraus.exists_posDef_adjoint_eigenvector` (and private `PerronFrobeniusNormalization.exists_supportProjection`) | Trace-adjoint positive-map theory (`exists_posDef_traceAdjointMap_eigenvector_at_perron`, `CollatzWielandt.lean`) |
| `QICLean/Channel/Irreducible/FromSpectral.lean` | Deleted | Retired `SpectralProperties`, `HasSpectralProperties`, `isIrreducibleMap_of_hasSpectralProperties`, `isIrreducibleMap_of_channel_posDef_fixedPoint_unique`; relocated `isIrreducibleMap_of_positive_tracePreserving_posDef_fixedPoint_unique` (+ private `proj_mul_posDef_mul_proj_ne_zero`) | `QICLean/Channel/Irreducible/PositiveMapSpectralCharacterization.lean` (plus new `isIrreducibleMap_of_positive_posDef_eigenvectors_unique`) |
| `QICLean/Channel/Irreducible/FixedPointUniqueness.lean` | Deleted | Retired `posDef_of_posSemidef_fixedPoint_irreducible_cp`, `posSemidef_fixedPoint_unique_of_irreducible_cp`; relocated `exists_critical_scalar`, `exists_smul_eq_of_posDef_fixedPoints_of_fixedPoint_posDef` | `posDef_of_posSemidef_eigenvector_irreducible` (`Growth/KernelDescent.lean`), `eigenvector_eq_smul_of_irreducible_positive` & relocated helpers (`CollatzWielandt.lean`) |
| `QICLean/Channel/Irreducible/StationarySupport.lean` | Deleted | Retired `Channel.support_proj_fixed`, `Channel.stationaryState`, `Channel.stationaryState_spec`, `Channel.stationarySupport`, `Channel.stationarySupport_isOrthogonalProjection`, `Channel.stationarySupport_invariant`, `Channel.stationarySupport_eq_one` | `IsPositiveMap.exists_unique_density_fixedPoint_of_irreducible` (`Ergodicity.lean`) and positive-map support theory (`StationarySupportRestriction.lean`) |
| `QICLean/Channel/FixedPoint/Weighted/CanonicalGauge.lean` | Deleted (−1 small module) | Retired `gauged_tracePreserving`, `gauged_unital` | `Kraus.gauged_isTP_of_map_conjTranspose_fixedPoint`, new polymorphic `Kraus.gauged_isUnital_of_map_fixedPoint` (`KrausGauge.lean`) |
| `QICLean/Channel/PerronFrobenius/SpectralRadiusEigenvector.lean` & `QICLean/Channel/PerronFrobenius.lean` | Folded & deleted (−1 small module) | Relocated `spectralRadius_le_of_upperCollatzWielandtFeasible_of_posDef`, `exists_density_eigenvector_spectralRadius` (Wolf Thm 6.5) | `QICLean/Channel/Irreducible/SpectralRadius.lean` |
| `QICLean/Channel/Irreducible/PositiveMapErgodicity.lean` | Folded & deleted | Relocated `wolfTimeAverage`, `wolfTimeAverage_eq_reindexedSum`, `wolfTimeAverage_eq_oneIndexedSum`, `wolfTimeAverage_eq_cesaroMean`, `wolfTimeAverage_eq_birkhoffAverage`, `IsPositiveMap.wolfTimeAverage_tendsto_of_irreducible`, `wolf_corollary_6_3` | `QICLean/Channel/Irreducible/Ergodicity.lean` |

## 2. Trimmed, Generalized, and Augmented Modules

1. **`QICLean/Channel/KrausMap/KrausGauge.lean`**: added polymorphic `Kraus.gauged_isUnital_of_map_fixedPoint` (derived directly from `gauged_isTP_of_map_conjTranspose_fixedPoint` applied to `fun i => (K i)ᴴ` with `Sᴴ`).
2. **`QICLean/Channel/Irreducible/PositiveMapSpectralCharacterization.lean`**: absorbed `isIrreducibleMap_of_positive_tracePreserving_posDef_fixedPoint_unique` and factored out `isIrreducibleMap_of_positive_posDef_eigenvectors_unique` from `isIrreducibleMap_of_hasWolfSpectralProperties`.
3. **`QICLean/Channel/Irreducible/CollatzWielandt.lean`**: absorbed `exists_critical_scalar` and `exists_smul_eq_of_posDef_fixedPoints_of_fixedPoint_posDef`.
4. **`QICLean/Channel/Irreducible/SpectralRadius.lean`**: retired `spectralRadius_eq_of_posDef_eigenvector_of_irreducible_cp` and `spectralRadius_toReal_eq_of_posDef_eigenvector_of_irreducible_cp` (superseded by `spectralRadius_eq_of_posDef_eigenvector_of_positive`), and absorbed `SpectralRadiusEigenvector.lean` without importing `Peripheral`.
5. **`QICLean/Channel/Irreducible/Ergodicity.lean`**: retired `IsChannel.exists_unique_density_fixedPoint_of_irreducible` and absorbed `PositiveMapErgodicity.lean` (9 public declarations total).
6. **`QICLean/Channel/FixedPoint/MeanErgodic/Cesaro.lean`**: retired `IsChannel.exists_posSemidef_fixedPoint` and `IsChannel.exists_fixed_density_of_preserves_compression` (1-line wrappers around `IsPositiveMap.*`).
7. **`QICLean/Channel/FixedPoint/Stationary/StationaryStates.lean`**: retired `IsStationaryMap.exists_stationaryState_of_channel` (0 callers; superseded by `IsStationaryMap.exists_stationaryState_of_linear`).
8. **`QICLean/Channel/FixedPoint/Algebra/Algebra.lean`**: retired `Kraus.fixedPoints`, `Kraus.mem_fixedPoints`, `Kraus.conjTranspose_mem_fixedPoints`, `Kraus.ks_equality_of_mem_fixedPoints`, `Kraus.mem_multiplicativeDomain_of_mem_fixedPoints`, `Kraus.mul_mem_fixedPoints`, `Kraus.fixedPointsStarSubalgebra`, and `Kraus.mem_fixedPointsStarSubalgebra` (superseded by `SchwarzMap.*` in `AbstractAlgebra.lean`); `Kraus.adjointFixedPointsStarSubalgebra` now calls `SchwarzMap.fixedPointsStarSubalgebra` directly.
9. **`QICLean/Channel/FixedPoint/Algebra/ChoiEffros.lean`**: generalized from `K : Fin d → Mat` in namespace `Kraus` to polymorphic positive Schwarz maps `E` in namespace `SchwarzMap` (`SchwarzMap.map_mem_multiplicativeDomain_of_idempotent`, `SchwarzMap.choi_effros_sandwich`, `SchwarzMap.choi_effros_left`, `SchwarzMap.choi_effros_right`, `SchwarzMap.choi_effros_left_eq_right`), dropping its import of `Algebra.lean`.

## 3. QICLean Callers Migrated (16 Files)

- `QICLean/Kraus/PrimitiveFixedPoint/Irreducible.lean`
- `QICLean/Kraus/PrimitiveFixedPoint/Assembly.lean`
- `QICLean/Kraus/PrimitiveFixedPoint/Blocking.lean`
- `QICLean/Kraus/PrimitiveFixedPoint/FromPeripheral.lean`
- `QICLean/Kraus/MixedMap/Gap.lean`
- `QICLean/Kraus/MixedMap/GaugeRigidity.lean`
- `QICLean/Kraus/MixedMap/GaugeConstruction.lean`
- `QICLean/Kraus/Wielandt/Primitivity/VectorSpreadToPrimitive.lean`
- `QICLean/Kraus/Wielandt/Primitivity/StronglyIrreducibleToFullWordSpan.lean`
- `QICLean/Kraus/Wielandt/ZeroErrorDichotomy.lean`
- `QICLean/Channel/Semigroup/Primitivity/Basic.lean`
- `QICLean/Channel/Semigroup/Primitivity/Helpers.lean`
- `QICLean/Channel/Semigroup/Primitivity/IrreducibleAnalysis.lean`
- `QICLean/Channel/Semigroup/Primitivity/MainTheorem.lean`
- `QICLean/Channel/Semigroup/ReducibleQDS/Equivalence.lean`
- `QICLean/Channel/Semigroup/RelaxationCorollary.lean`

## 4. Small-Module Ceiling Delta

Deleting `PerronFrobenius.lean`, `CanonicalGauge.lean`, and `SpectralRadiusEigenvector.lean` (while keeping `Ergodicity.lean` at 9 public declarations via the `PositiveMapErgodicity.lean` fold) lowers the `Channel` small-module ceiling from `8 → 5` and the repository total from `54 → 51`.
