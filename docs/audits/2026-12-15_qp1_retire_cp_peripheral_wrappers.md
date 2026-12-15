# Audit: Wave Q-P1 — Retire Pure-QICLean CP/Channel/Peripheral Kraus Wrappers, CFC Square-Root Refactor, and Small-Module Folds

Date: 2026-12-15  
Scope: Pure-QICLean Single Source of Truth cleanup (zero active TNLean symbol callers or direct module importers broken).

Per `CLAUDE.md` and `docs/project_conventions.md`, QICLean does not retain dead declarations solely as `@[deprecated]` compatibility aliases; every retired declaration below was verified to have zero active callers in TNLean (excluding `TNLean/Archive/`) and is superseded by a strictly more general or already-canonical declaration.

## 1. CP / `IsChannel` / `IsCPMap` Wrappers Retired (20 Declarations)

1. **`QICLean/Channel/Irreducible/Growth/OneStep.lean` (deleted; folded into `Growth/KernelDescent.lean`):**
   - Retired `posDef_of_ker_subset_irreducible_cp` (superseded by `posDef_of_ker_subset_irreducible`).
   - Retired `posDef_of_posSemidef_eigenvector_irreducible_cp` (superseded by `posDef_of_posSemidef_eigenvector_irreducible`; migrated QICLean callers in `KrausSetup.lean` and `PerronFrobenius.lean`).
2. **`QICLean/Channel/Irreducible/Growth/KernelDescent.lean` (trimmed + absorbed `OneStep.lean`):**
   - Retired `mulVecLin_ker_idPlusE_lt_of_not_posDef` (superseded by `mulVecLin_ker_idPlusE_lt_of_not_posDef_of_positive`).
   - Retired `growth_posDef_of_irreducible_cp` (superseded by `growth_posDef_of_irreducible`).
3. **`QICLean/Channel/Irreducible/Growth/Exponential.lean` (trimmed):**
   - Retired `exp_truncation_posDef_of_irreducible_cp` (superseded by `exp_truncation_posDef_of_irreducible`).
   - Retired `exp_posDef_of_irreducible_cp` (superseded by `exp_posDef_of_irreducible`).
   - Retired `irreducible_iff_exp_posDef_forall` (superseded by `irreducible_iff_exp_posDef_forall_of_positive`).
4. **`QICLean/Channel/Irreducible/Growth/OrthogonalTrace.lean` (deleted; folded into `Growth.lean`):**
   - Retired `orthogonal_trace_pos_of_irreducible_cp` (superseded by `orthogonal_trace_pos_of_irreducible`).
5. **`QICLean/Channel/FixedPoint/MeanErgodic/Cesaro.lean` (trimmed):**
   - Retired `IsChannel.posSemidef_parts_of_hermitian_fixedPoint` (superseded by `IsPositiveMap.posSemidef_parts_of_hermitian_fixedPoint`; migrated callers in `Kraus/Wielandt/Primitivity/VectorSpreadToPrimitive.lean` and `Channel/Peripheral/Irreducible/IrreducibleChannel.lean`).
   - Retired `IsChannel.cesaroMean_mem_densityMatrices` (superseded by `IsPositiveMap.cesaroMean_mem_densityMatrices`).
   - Retired `IsChannel.cesaroMean_subseq_limit_fixedPoint` (superseded by `IsPositiveMap.cesaroMean_subseq_limit_fixedPoint`).
6. **`QICLean/Channel/Irreducible/Ergodicity.lean` (trimmed):**
   - Retired `IsChannel.cesaroMean_tendsto_of_irreducible` (superseded by `IsPositiveMap.cesaroMean_tendsto_of_irreducible`).
7. **`QICLean/Channel/Irreducible/FromSpectral.lean` & `PositiveMapSpectralCharacterization.lean` (trimmed):**
   - Retired `hasSpectralProperties_of_irreducible_cp` (superseded by `hasWolfSpectralProperties_of_irreducible_positive`).
   - Retired `isIrreducibleMap_iff_spectral_properties` (0 callers; forward implication depended on `hasSpectralProperties_of_irreducible_cp`; superseded by `wolf_theorem_6_4`).
   - Retired `hasSpectralProperties_iff_hasWolfSpectralProperties_of_cp` (0 callers; superseded by `wolf_theorem_6_4`).
   - Retained `SpectralProperties`, `HasSpectralProperties`, `isIrreducibleMap_of_hasSpectralProperties`, and `isIrreducibleMap_of_channel_posDef_fixedPoint_unique` (called by TNLean).
8. **`QICLean/Channel/Irreducible/FixedPointUniqueness.lean` (trimmed & refactored):**
   - Retired `IsChannel.exists_hasUniqueFixedPoint_of_irreducible` (migrated caller `Kraus/PrimitiveFixedPoint/Assembly.lean`).
   - Replaced private `sqrtΛ'` / `sqrtInvΛ'` and 6 diagonal-factorization helper lemmas (~135 LOC) in `exists_critical_scalar` with `CFC.sqrt`.
9. **`QICLean/Channel/Irreducible/PerronFrobenius.lean` (trimmed):**
   - Retired `posSemidef_eigenvector_unique_of_irreducible_cp` (migrated caller `Channel/Peripheral/Irreducible/IrreducibleChannel.lean` to `posSemidef_fixedPoint_unique_of_irreducible_cp`).
   - Retained `exists_posDef_eigenvector_of_irreducible_cp` and `eigenvalue_unique_of_irreducible_cp` (called by TNLean).
10. **`QICLean/Channel/Determinant/Bound.lean` (trimmed):**
    - Retired `channelDet_norm_le_one_of_channel` (superseded by `channelDet_norm_le_one_of_positive_tracePreserving`).
11. **`QICLean/Channel/Schwarz/TwoPositive.lean` (trimmed):**
    - Retired `IsCPMap.is2PositiveMap` (superseded by `IsCPMap.isNPositiveMap 2`).
12. **`QICLean/Channel/TransferMatrix/SelfDual.lean` (trimmed):**
    - Retired `traceAdjointMap_of_kraus` (superseded by `Kraus.traceAdjointMap_mapLM`; migrated both internal uses in `self_dual_tfae`).
13. **`QICLean/Channel/Peripheral/Spectrum/RankOnePositiveProjection.lean` (deleted):**
    - Retired `IsCPMap.exists_posSemidef_trace_factors_of_finrank_range_eq_one_of_idempotent` (superseded by `IsPositiveMap.exists_posSemidef_trace_factors_of_finrank_range_eq_one_of_idempotent`, moved into `SpectralRadius.lean`).

### Skipped Candidate (Retained Due to Active Internal Callers)

- **`QICLean/Channel/Schwarz/WeightedHilbertSchmidt.lean`: `Matrix.IsChannel.supportProj_mul_map`** — retained because it has 3 active internal callers (`IsChannel.map_mul_supportProj`, `outputSupportCompressedMap_isChannel`, `supportedWeightedHilbertSchmidtMap_norm_le_aux`) for rectangular `Fin r → Fin p` channels and is not superseded by the square `StationarySupportRestriction` lemma.

## 2. Dead `Channel/Peripheral/Irreducible/` Kraus Wrappers Retired (7 Declarations)

1. **`QICLean/Channel/Peripheral/Irreducible/CyclicGroupKraus.lean` (trimmed):**
   - Retired `Kraus.peripheralEigenvalues_mul_mem_of_irreducible_unital_of_adjoint_fixedPoint` (superseded by `SchwarzMap.peripheralEigenvalues_mul_mem`).
   - Retained `Kraus.peripheralEigenvalues_eq_range_primitiveRoot` (called by TNLean), delegating directly to `SchwarzMap.peripheralEigenvalues_mul_mem`.
2. **`QICLean/Channel/Peripheral/Irreducible/ClosureFixedPointKraus.lean` (trimmed):**
   - Retired `Kraus.isUnit_peripheral_eigenvector` (superseded by `SchwarzMap.exists_peripheral_unitary`).
   - Retired `Kraus.peripheralEigenvalues_pow_mem_of_irreducible_unital_of_adjoint_fixedPoint` (superseded by `SchwarzMap.peripheralEigenvalues_mul_mem`; migrated `Channel/Semigroup/Primitivity/Helpers.lean` and dropped its unused adjoint-fixed-point derivation).
   - Retained `Kraus.peripheral_isRootOfUnity_of_irreducible_unital_of_adjoint_fixedPoint` (called by TNLean), delegating directly to `SchwarzMap.peripheralEigenvalues_mul_mem`.
3. **`QICLean/Channel/Peripheral/Irreducible/GroupStructure.lean` (trimmed):**
   - Retired `PeripheralSpectrum.peripheral_eigenvalues_closed_under_mul`, `PeripheralSpectrum.peripheral_eigenvalues_closed_under_inv`, `PeripheralSpectrum.peripheral_eigenvalues_form_cyclic_group`, and `PeripheralSpectrum.channel_period_divides_dim` (superseded by `SchwarzMap.peripheralEigenvalues_mul_mem` and `SchwarzMap.wolf_theorem_6_6`).
   - Retained `PeripheralSpectrum.peripheral_eigenvalues_cyclic_structure` and `PeripheralSpectrum.peripheral_eigenvalue_multiplicity_one` (called by TNLean), delegating directly to `SchwarzMap.peripheralEigenvalues_mul_mem` and `SchwarzMap.peripheral_eigenspace_finrank_eq_one` (-575 LOC).

## 3. Small-Module Folds & Ceiling Delta (`Channel: 15 → 14`)

Trimming the three TNLean-imported files `PerronFrobenius.lean` (3 → 2), `ClosureFixedPointKraus.lean` (3 → 1), and `GroupStructure.lean` (6 → 2) added 3 small modules to `Channel`. To keep the directory strictly below its prior ceiling without breaking any TNLean import, five pure-QICLean modules (all verified 0 TNLean imports) were folded into their natural sibling/parent modules and deleted:

1. `QICLean/Channel/Peripheral/Spectrum/RankOnePositiveProjection.lean` → `SpectralRadius.lean` (-1 small module).
2. `QICLean/Channel/Irreducible/Growth/OneStep.lean` → `Growth/KernelDescent.lean` (prevents both from becoming small modules).
3. `QICLean/Channel/Irreducible/Growth/OrthogonalTrace.lean` → `Growth.lean` (-1 small module; `Growth.lean` rises from 1 to 4 public declarations).
4. `QICLean/Channel/FixedPoint/DensityBlock/FullSupportBlockRetraction.lean` → `SupportCompressedDensityBlocks.lean` (its sole importer; -1 small module).
5. `QICLean/Channel/Measurement/MeasurementConvexity.lean` → `NoInformationWithoutDisturbance.lean` (-1 small module).

Net `Channel` small-module count: `15 + 3 - 4 = 14` (total small-module ceiling `102 → 101`).
