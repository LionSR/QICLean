# Audit Note: Wave PR-L4b — Retire `KadisonSchwarz.lean` and `StationaryProjection.lean`

Date: 2026-12-15

## Summary

Retires two remaining `Fin D`-only compatibility wrapper modules in QICLean in favor of the
canonical polymorphic APIs:

1. **`QICLean/Channel/Schwarz/KadisonSchwarz.lean` (deleted; `Channel` small-module ceiling `16 → 15`):**
   * `KadisonSchwarz.mapLM_isSchwarzMap` → `Kraus.mapLM_isSchwarzMap` (moved to
     `QICLean/Channel/Schwarz/Basic.lean`).
   * `KadisonSchwarz.kraus_commute_of_ks_equality` → `Kraus.kraus_commute_of_ks_equality`
     (already present polymorphically in `QICLean/Channel/Schwarz/Basic.lean`).
2. **`QICLean/Channel/FixedPoint/Stationary/StationaryProjection.lean` (deleted):**
   * `Kraus.stationaryProj` → `Matrix.PosSemidef.supportProj` (`QICLean/Analysis/Projection/PosSemidefSupport.lean`).
   * `Kraus.isOrthogonalProjection_stationaryProj` → `Matrix.PosSemidef.isOrthogonalProjection_supportProj`.
   * `Kraus.stationaryProj_mul` / `Kraus.mul_stationaryProj` → `Matrix.PosSemidef.supportProj_mul_self` / `mul_supportProj_self`.
   * `Kraus.trace_stationaryProj` → `Matrix.PosSemidef.supportProj_trace`.
   * `Kraus.rank_stationaryProj` → `Matrix.PosSemidef.supportProj_rank` (generalized to arbitrary
     `[Fintype n] [DecidableEq n]` in `QICLean/Analysis/Projection/PosSemidefSupport.lean`).
   * `Kraus.{stationaryProj_mul_cfc_sqrt, cfc_sqrt_mul_stationaryProj, sqrt_conj_supported, cfc_sqrt_compression}` →
     `Matrix.PosSemidef.{supportProj_mul_sqrt, sqrt_mul_supportProj, sqrt_conj_supported, cfc_sqrt_compression}`
     (generalized to arbitrary `[Fintype n] [DecidableEq n]` in `QICLean/Analysis/FunctionalCalculus/MatrixSqrt.lean`).

## Policy Note

Per `docs/project_conventions.md`, retired duplicate wrapper declarations are removed without
retaining `@[deprecated]` aliases. Downstream TNLean callers are migrated in the paired TNLean
`PR-L4b` pin-bump PR once this PR merges to `QICLean/main`.

## Verification

* Blueprint tags updated in `ch05_schwarz_abstract_domains_and_order.tex`,
  `ch05_schwarz_ft_core.tex`, and
  `ch09_channel_asymptotics_fixed_point_structure_and_cycles.tex`.
* Import aggregators regenerated (`QICLean/Channel/Schwarz.lean`,
  `QICLean/Channel/FixedPoint/Stationary.lean`) and `Channel` small-module ceiling lowered
  `16 → 15` (`103 → 102` total).
* Targeted Lake build and strict `-DwarningAsError=true` verification on all modified modules.
