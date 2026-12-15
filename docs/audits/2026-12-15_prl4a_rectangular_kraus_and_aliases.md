# Audit: Unify `Matrix.rectangularKrausMap` onto `Kraus.mapLM` and Retire Final Lockstep Aliases

Date: 2026-12-15

## Summary

Completes the rectangular Kraus-map unification (`PR-L4a`) and retires the final two
cross-repo compatibility aliases (`Kraus.fixedPoints_starSubalgebra` and
`Entropy.mutualInformation`):

1. **Generalize `Kraus.map` / `Kraus.mapLM` / `Kraus.adjointMap` / `Kraus.adjointMapLM` and
   CP/channel lemmas to rectangular families `{ι m n : Type*}`**:
   - Generalized `Kraus.map`, `Kraus.map_apply`, `Kraus.mapLM`, `Kraus.mapLM_apply`,
     `Kraus.adjointMap`, `Kraus.adjointMap_apply`,
     `Kraus.adjointMap_conjTranspose_eq_map`, `Kraus.adjointMapLM`,
     `Kraus.adjointMapLM_apply`, `Kraus.map_conjTranspose`,
     `Kraus.adjointMap_conjTranspose`, `Kraus.map_smul`,
     `Kraus.trace_mul_map_eq_trace_adjointMap_mul`, and `Kraus.trace_map_of_isTP` in
     `QICLean/Channel/KrausMap/KrausAction.lean`, keeping minimal typeclasses
     (`[Fintype ι] [Fintype n]` for `map`/`mapLM`, matching `Matrix.rectangularKrausMap`)
     and leaving `Kraus.IsUnital` square on `n`.
   - Added `Kraus.mapLM_equiv` in `KrausAction.lean`.
   - Generalized `Kraus.isCPMap_mapLM`, `Kraus.isPositiveMap_mapLM`,
     `Kraus.isPositiveMap_adjointMapLM`, `Kraus.isTracePreservingMap_mapLM_of_isTP`, and
     `Kraus.isChannel_mapLM` in `QICLean/Channel/KrausMap/KrausMap.lean`.

2. **Retire `Matrix.rectangularKrausMap` and rename rectangular composition/helper lemmas**:
   - Deleted from `QICLean/Channel/KrausMap/KrausCPTP.lean`:
     - `Matrix.rectangularKrausMap` → `Kraus.mapLM`
     - `Matrix.rectangularKrausMap_equiv` → `Kraus.mapLM_equiv`
     - `Matrix.rectangularKrausMap_isChannel` → `Kraus.isChannel_mapLM`
     - `Matrix.rectangularKrausMap_isCPMap` → `Kraus.isCPMap_mapLM`
   - Renamed in `QICLean/Kraus/Wielandt/KrausRectangularComposition.lean`:
     - `Matrix.rectangularKrausMap_comp` → `Kraus.mapLM_comp`
     - `Matrix.rectangularKrausMap_evalWord_ofFn` → `Kraus.mapLM_evalWord_ofFn`
     - `Matrix.linearMap_trace_rectangularKrausMap` → `Kraus.linearMap_trace_mapLM`
   - Renamed helper theorems whose statements now refer to `Kraus.mapLM`:
     - `Matrix.rectangularKrausMap_preparationKraus_eq` → `Matrix.mapLM_preparationKraus_eq` (`KrausCPTP.lean`)
     - `Matrix.isChannel_rectangularKrausMap_finCast` → `Matrix.isChannel_mapLM_finCast` (`RectangularChain.lean`)
     - `Kraus.Chain.rectangularKrausMap_eval` → `Kraus.Chain.mapLM_eval` (`RectangularChain.lean`)
     - `MarkovDilation.partialTraceRight_rectangularKrausMap_eq_slices` → `MarkovDilation.partialTraceRight_mapLM_eq_slices` (`MarkovDilation/Basic.lean`)
     - `MarkovDilation.pureAncillaRecovery_eq_rectangularKrausMap_on_support` → `MarkovDilation.pureAncillaRecovery_eq_mapLM_on_support` (`MarkovDilation/Basic.lean`)
     - `MarkovDilation.rectangularKrausMap_apply_entry` → `MarkovDilation.mapLM_apply_entry` (`MarkovDilation/AmbientBlockAction.lean`)
     - `MarkovDilation.pureAncillaRecovery_eq_rectangularKrausMap` → `MarkovDilation.pureAncillaRecovery_eq_mapLM` (`MarkovDilation/AmbientBlockAction.lean`)
   - Collapsed duplicate blueprint entries `def:mpdo_rectangular_kraus_map`,
     `thm:mpdo_rectangular_kraus_map_cptp`, and `lem:mpdo_rectangular_kraus_map_cp` in
     `ch01_positive_maps.tex` onto `def:transfer_map`, `thm:transfer_channel` (`ch02`),
     and `thm:kraus_map_cp` (`ch07`), generalizing their statements to rectangular families.

3. **Retire the final two cross-repo compatibility aliases**:
   - Deleted `Kraus.fixedPoints_starSubalgebra` and `Kraus.mem_fixedPoints_starSubalgebra`
     from `QICLean/Channel/FixedPoint/Algebra/Algebra.lean` (superseded by
     `Kraus.adjointFixedPointsStarSubalgebra` and `Kraus.mem_adjointFixedPointsStarSubalgebra`)
     and removed the duplicate tag from `ch09_channel_asymptotics_fixed_point_algebras.tex`.
   - Deleted `Entropy.mutualInformation` and `QICLean/Entropy/MutualInformation/Basic.lean`
     (folding `Entropy.mutualInformation_congr` and
     `Entropy.mutualInformation_le_log_dim_add_log_dim` into
     `QICLean/Entropy/VonNeumann/Entropy.lean` and updating `QICLean/Entropy/MutualInformation.lean`
     and `docs/library_layers_inventory.md`), migrated all QICLean callers onto
     `_root_.mutualInformation`, and collapsed `def:entropy_mutual_information` onto
     `def:mutual_information` in `ch12_entropy_mutual_information.tex`.

No `@[deprecated]` aliases are retained; downstream TNLean callers are updated in the
paired TNLean lockstep PR.
