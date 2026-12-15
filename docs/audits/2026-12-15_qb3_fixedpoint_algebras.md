# Single Source of Truth Cleanup: Fixed-Point Algebra and Weighted Corner Consolidation

This note records the public declarations removed or relocated without `@[deprecated]` aliases
as part of the QICLean fixed-point single-source-of-truth consolidation (following
`docs/project_conventions.md`, which specifies that QICLean does not retain otherwise dead
declarations solely as deprecated compatibility aliases). All removed declarations have zero
downstream callers in QICLean or TNLean.

## Deleted modules and retired Kraus-only duplicates

1. **`QICLean/Channel/FixedPoint/Weighted/WeightedFixedPoints.lean` (deleted):**
   Superseded by the source-general `IsPositiveMap.weightedFixedPointsStarSubalgebra` in
   `QICLean/Channel/FixedPoint/Weighted/AbstractWeightedFixedPoints.lean`.
   - `Kraus.rightCanonicalGauge`, `Kraus.map_rightCanonicalGauge`,
     `Kraus.map_rightCanonicalGauge_eq_iff`, `Kraus.isUnital_rightCanonicalGauge`,
     `Kraus.adjointMap_rightCanonicalGauge_fixedPoint`,
     `Kraus.weightedFixedPointsStarSubalgebra`, `Kraus.mem_weightedFixedPointsStarSubalgebra_iff`.
2. **`QICLean/Channel/FixedPoint/Weighted/WeightedCornerFixedPoints.lean` (deleted):**
   Superseded by `IsPositiveMap.weightedCornerFixedPointsStarSubalgebra` and
   `IsPositiveMap.wolfCorollary67` in `AbstractWeightedFixedPoints.lean`.
   - Retired: `Kraus.weightedCornerFixed_mul`, `Kraus.weightedCornerFixedPointsStarSubalgebra`,
     `Kraus.mem_weightedCornerFixedPointsStarSubalgebra`,
     `Kraus.exists_weightedCorner_sqrt_eq_of_fixedPoint`.
   - Relocated (same names): `Kraus.stationaryProj_mul_cfc_sqrt`,
     `Kraus.cfc_sqrt_mul_stationaryProj`, `Kraus.sqrt_conj_supported`, and
     `Kraus.cfc_sqrt_compression` are moved into
     `QICLean/Channel/FixedPoint/Stationary/StationaryProjection.lean`.
3. **`QICLean/Channel/FixedPoint/Weighted/MaximalRank.lean` (deleted):**
   Compatibility specializations superseded by `IsPositiveMap.exists_maximalSupport_fixedPoint`,
   `IsPositiveMap.maximalSupport_of_maximalRank`, and
   `IsPositiveMap.exists_weightedCorner_sqrt_eq_of_maximalRank`.
   - Retired: `Kraus.exists_maximalSupport_fixedPoint`,
     `Kraus.exists_maximalSupport_weightedCorner_sqrt_eq`,
     `Kraus.maximalSupport_of_maximalRank`,
     `Kraus.exists_weightedCorner_sqrt_eq_of_maximalRank`.
   - Relocated (same names): `Kraus.rank_stationaryProj` and `Kraus.trace_stationaryProj` are
     moved into `StationaryProjection.lean` (eliminating the private copies in
     `MaximalSupportBasic.lean`).
4. **`QICLean/Channel/FixedPoint/Weighted/CornerFixedPoints.lean` (trimmed):**
   Retains the active corner-compression Kraus helpers (`cornerCompressionKraus*`,
   `stationaryProj_lowerZero`) used by `CornerBlockForm.lean`.
   - Retired onto `IsPositiveMap.stationaryCornerAdjointFixedPointsStarSubalgebra`
     (`AbstractCornerFixedPoints.lean`): `Kraus.cornerFixed_one`, `Kraus.cornerFixed_mul`,
     `Kraus.cornerFixedPointsStarSubalgebra`, `Kraus.mem_cornerFixedPointsStarSubalgebra`.
5. **`QICLean/Channel/FixedPoint/Algebra/Algebra.lean` (delegated onto `AbstractAlgebra.lean`):**
   - Retired: `Kraus.fixedPoints_in_multiplicativeDomain` (superseded by
     `SchwarzMap.mem_multiplicativeDomain_of_mem_fixedPoints`, to which blueprint
     `thm:fixedPoints_in_multiplicativeDomain` now points) and
     `Kraus.commute_with_kraus_of_mem_adjointFixedPoints_of_mul_self_mem_adjointFixedPoints`
     (exact duplicate of `Kraus.fixedPoint_commutes_kraus`).
   - Delegated: `Kraus.ks_equality_of_mem_fixedPoints`,
     `Kraus.mem_multiplicativeDomain_of_mem_fixedPoints` (generalized from `Fin d` to
     `{ι : Type*} [Fintype ι]`), `Kraus.mul_mem_fixedPoints`, and
     `Kraus.fixedPointsStarSubalgebra` now delegate directly to `SchwarzMap.*` in
     `AbstractAlgebra.lean` via `Kraus.traceAdjointMap_mapLM`.
6. **Hoisted trace-adjoint identification (`QICLean/Channel/KrausMap/KrausMap.lean`):**
   - `Kraus.traceAdjointMap_mapLM` is moved from
     `QICLean/Channel/KoashiImoto/MeanErgodicProjection.lean` into `KrausMap.lean` (same name)
     and shared by `Algebra.lean`, `AdjointFamily.lean`, and `MeanErgodicProjection.lean`.
