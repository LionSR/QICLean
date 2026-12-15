# Wave PR-L2b: Generalize `IsCPMap` to rectangular maps and retire `IsKrausCP`

**Date:** 2026-12-15  
**Scope:** Single-source-of-truth unification of the parallel square (`IsCPMap`) and rectangular (`IsKrausCP`) complete-positivity predicates in QICLean, with no deprecated compatibility aliases (per `docs/project_conventions.md`).  
**Coordinated companion:** TNLean companion PR (re-pinning QICLean and migrating all 22 TNLean callers).

## Summary

`IsCPMap` in `QICLean/Channel/Basic.lean` is generalized from square endomorphisms `Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ` to arbitrary finite rectangular maps `Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ` with minimal binders `{m n : Type*} [Fintype n]`. The duplicate predicate `IsKrausCP`, its square equivalence bridge `isKrausCP_iff_isCPMap`, and all duplicate algebraic/positivity/dilation wrappers are retired without deprecated aliases.

`IsKrausCPTP`, `IsKrausCPTP.isKrausCP`, and `isKrausCPTP_of_isKrausCP_trace_preserving` retain their names (with `IsCPMap` in their signatures) for the immediately following Wave PR-L2c (`IsChannel` ← `IsKrausCPTP`), which retires them directly to `IsChannel`, `IsChannel.cp`, and `IsChannel.mk` without double cross-repo churn.

## Retired declarations

| Retired declaration | Former location | Canonical replacement |
|---|---|---|
| `IsKrausCP` | `QICLean/Channel/Basic.lean` | `IsCPMap` (generalized to `{m n : Type*} [Fintype n]`) |
| `isKrausCP_iff_isCPMap` | `QICLean/Channel/KrausMap/KrausCPTP.lean` | Retired (definitional identity; callers use `IsCPMap` directly) |
| `IsKrausCP.isPositiveMap` | `QICLean/Channel/Basic.lean` | `IsCPMap.isPositiveMap` (generalized to rectangular maps) |
| `IsKrausCP.traceAdjointMap_isKrausCP` | `QICLean/Channel/Basic.lean` | `IsCPMap.traceAdjointMap` (in `Basic.lean`, generalized) |
| `IsKrausCP.traceAdjointMap` | `QICLean/Channel/KrausMap/KrausCPTP.lean` | `IsCPMap.traceAdjointMap` (unified in `Basic.lean`) |
| `IsKrausCP.add` | `QICLean/Channel/KrausMap/KrausCPTP.lean` | `IsCPMap.add` (unified in `Basic.lean`) |
| `IsKrausCP.nonneg_smul` | `QICLean/Channel/KrausMap/KrausCPTP.lean` | `IsCPMap.smul_nonneg` (unified in `Basic.lean`) |
| `isKrausCP_comp` | `QICLean/Channel/KrausMap/KrausCPTP.lean` | `IsCPMap.comp` (outer-first, unified in `Basic.lean`) |
| `ChoiRectangular.isKrausCP_zero` (private) | `QICLean/Channel/Choi/Jamiolkowski.lean` | `isCPMap_zero` (generalized in `Basic.lean`) |
| `IsKrausCP.isNPositiveMap` | `QICLean/Channel/ChoiTypeMap/Atomic.lean` | `IsCPMap.isNPositiveMap` (generalized in `TwoPositive.lean`) |
| `Matrix.isKrausCP_map_conjTranspose` | `QICLean/Channel/Choi/JamiolkowskiSpectrum.lean` | Dead (0 callers; square `IsCPMap.map_conjTranspose` in `SelfDual.lean`) |

## Renamed public declarations

All remaining public declarations with `IsKrausCP` or `isKrausCP` (excluding `IsKrausCPTP*` and `IsKrausCPTP.isKrausCP`) are renamed to `IsCPMap` / `isCPMap`, including:

- `IsKrausCP.map_posSemidef` → `IsCPMap.map_posSemidef`
- `IsKrausCP.map_le_map` → `IsCPMap.map_le_map`
- `IsKrausCP.kadison_schwarz_of_map_one_eq_one` → `IsCPMap.kadison_schwarz_of_map_one_eq_one`
- `IsKrausCP.norm_apply_le_of_map_one_eq_one` → `IsCPMap.norm_apply_le_of_map_one_eq_one`
- `IsKrausCP.eigenvalue_norm_le_one_of_map_one_eq_one` → `IsCPMap.eigenvalue_norm_le_one_of_map_one_eq_one`
- `IsKrausCP.spectralRadius_frobeniusEuclideanMap_le_one_of_map_one_eq_one` → `IsCPMap.spectralRadius_frobeniusEuclideanMap_le_one_of_map_one_eq_one`
- `IsKrausCP.channelDet_nonneg_of_choiRank_le_two` → `IsCPMap.channelDet_nonneg_of_choiRank_le_two`
- `IsKrausCP.radon_nikodym_of_stinespring` → `IsCPMap.radon_nikodym_of_stinespring`
- `IsKrausCP.map_vecMulVec_*` → `IsCPMap.map_vecMulVec_*`
- `singleKrausMap_isKrausCP` → `singleKrausMap_isCPMap`
- `Matrix.rectangularKrausMap_isKrausCP` → `Matrix.rectangularKrausMap_isCPMap`
- `Matrix.preparationMap_isKrausCP` → `Matrix.preparationMap_isCPMap`
- `Matrix.tracePrepareMap_isKrausCP` → `Matrix.tracePrepareMap_isCPMap`
- `Matrix.supportComplementMap_isKrausCP` → `Matrix.supportComplementMap_isCPMap`
- `Matrix.supportCompletion_isKrausCP` → `Matrix.supportCompletion_isCPMap`
- `Matrix.tensorMapIdLM_isKrausCP` → `Matrix.tensorMapIdLM_isCPMap`
- `Matrix.tensorMapId_posSemidef_of_isKrausCP` → `Matrix.tensorMapId_posSemidef_of_isCPMap`
- `Matrix.partialTraceRightPetzMap_isKrausCP` → `Matrix.partialTraceRightPetzMap_isCPMap`
- `Matrix.partialTraceRightPetzComplementMap_isKrausCP` → `Matrix.partialTraceRightPetzComplementMap_isCPMap`
- `Matrix.rightFactorConditionalExpectation_isKrausCP` → `Matrix.rightFactorConditionalExpectation_isCPMap`
- `Matrix.supportedMarginalMap_isKrausCP` → `Matrix.supportedMarginalMap_isCPMap`
- `Matrix.IsCPMapDirectSum.comp_isKrausCP` → `Matrix.IsCPMapDirectSum.comp_isCPMap`
- `Matrix.channelInterval_isKrausCP` → `Matrix.channelInterval_isCPMap`
- `Matrix.measurePrepareMap_isKrausCP` → `Matrix.measurePrepareMap_isCPMap`
- `Matrix.projectivePairNormalize_isKrausCP` → `Matrix.projectivePairNormalize_isCPMap`
- `Matrix.tracePrepareMap_comp_mulLeft_isKrausCP` → `Matrix.tracePrepareMap_comp_mulLeft_isCPMap`
- `Matrix.isKrausCP_choiMatrix_posSemidef` → `Matrix.isCPMap_choiMatrix_posSemidef`
- `Matrix.isKrausCP_iff_rectangularChoi_posSemidef` → `Matrix.isCPMap_iff_rectangularChoi_posSemidef`
- `Matrix.bipartiteChoi_posSemidef_iff_isKrausCP` → `Matrix.bipartiteChoi_posSemidef_iff_isCPMap`
- `Matrix.bipartiteChoiFin_posSemidef_iff_isKrausCP` → `Matrix.bipartiteChoiFin_posSemidef_iff_isCPMap`
- `Matrix.isKrausCP_localTensorCopies` → `Matrix.isCPMap_localTensorCopies`
- `Matrix.isKrausCP_piTensorMap` → `Matrix.isCPMap_piTensorMap`
- `Matrix.isKrausCP_piTensorMap_add_sub` → `Matrix.isCPMap_piTensorMap_add_sub`
- `Matrix.isKrausCP_sum_comp_singleKrausMap` → `Matrix.isCPMap_sum_comp_singleKrausMap`
- `Matrix.isKrausCP_tensorRightLM` → `Matrix.isCPMap_tensorRightLM`
- `Matrix.isKrausCP_sub_smul_tracePrepareMap_of_choi_domination` → `Matrix.isCPMap_sub_smul_tracePrepareMap_of_choi_domination`
- `Matrix.isKrausCP_antisymmetricTransposeDepolarizing_sq_residual` → `Matrix.isCPMap_antisymmetricTransposeDepolarizing_sq_residual`
- `Matrix.not_isKrausCP_amplitudeDamping_sub_tracePrepare` → `Matrix.not_isCPMap_amplitudeDamping_sub_tracePrepare`
- `Matrix.mem_stateMinorants_of_isKrausCP_residual` → `Matrix.mem_stateMinorants_of_isCPMap_residual`
- `Matrix.eq_zero_of_symmetricTransposeDepolarizing_isKrausCP_residual` → `Matrix.eq_zero_of_symmetricTransposeDepolarizing_isCPMap_residual`
- `Matrix.symmetricTransposeMinorant_not_isKrausCP_residual` → `Matrix.symmetricTransposeMinorant_not_isCPMap_residual`
- `Matrix.norm_linearMapMatrix_le_of_isKrausCP_scaledTrace` → `Matrix.norm_linearMapMatrix_le_of_isCPMap_scaledTrace`
- `Matrix.exists_isKrausCP_unital_map_smul_iff_conditionNumber_le` → `Matrix.exists_isCPMap_unital_map_smul_iff_conditionNumber_le`
- `Matrix.exists_isKrausCP_map_pair_smul_iff_projectiveEDist_le` → `Matrix.exists_isCPMap_map_pair_smul_iff_projectiveEDist_le`
- `Matrix.flaggedChannel_square_of_isKrausCP` → `Matrix.flaggedChannel_square_of_isCPMap`
- `Matrix.exists_flaggedChannel_of_isKrausCP` → `Matrix.exists_flaggedChannel_of_isCPMap`
- `Matrix.exists_flaggedChannel_of_isKrausCP_family` → `Matrix.exists_flaggedChannel_of_isCPMap_family`
- `Matrix.map_vecMulVec_eq_of_sub_isKrausCP` → `Matrix.map_vecMulVec_eq_of_sub_isCPMap`
- `ChoiRectangular.isKrausCP_iff_choiMatrix_posSemidef` → `ChoiRectangular.isCPMap_iff_choiMatrix_posSemidef`
- `ChoiRectangular.exists_isKrausCP_of_posSemidef` → `ChoiRectangular.exists_isCPMap_of_posSemidef`
- `ChoiRectangular.exists_four_isKrausCP_complexCombination` → `ChoiRectangular.exists_four_isCPMap_complexCombination`
- `ChoiRectangular.exists_two_isKrausCP_realCombination_of_hermiticityPreserving` → `ChoiRectangular.exists_two_isCPMap_realCombination_of_hermiticityPreserving`
- `ChoiRectangular.choiRank_isLeast_hasKrausCard_of_isKrausCP` → `ChoiRectangular.choiRank_isLeast_hasKrausCard_of_isCPMap`
- `ChoiRectangular.exists_kraus_orthogonal_of_isKrausCP` → `ChoiRectangular.exists_kraus_orthogonal_of_isCPMap`
- `ChoiRectangular.exists_stinespringV_of_isKrausCP` → `ChoiRectangular.exists_stinespringV_of_isCPMap`
- `ChoiRectangular.exists_stinespringV_schrodinger_of_isKrausCP` → `ChoiRectangular.exists_stinespringV_schrodinger_of_isCPMap`
- `ChoiRectangular.exists_stinespringV_choiRank_of_isKrausCP` → `ChoiRectangular.exists_stinespringV_choiRank_of_isCPMap`
- `ChoiRectangular.exists_stinespringV_pairing_of_isKrausCP` → `ChoiRectangular.exists_stinespringV_pairing_of_isCPMap`
- `ChoiRectangular.exists_stinespringV_pairing_choiRank_of_isKrausCP` → `ChoiRectangular.exists_stinespringV_pairing_choiRank_of_isCPMap`
- `Matrix.SeparableOperation.isKrausCP_map` → `Matrix.SeparableOperation.isCPMap_map`

## Collapsed blueprint labels

| Retired label | Canonical replacement |
|---|---|
| `def:is_kraus_cp` | `def:cp_map` (generalized to $E : M_n(\mathbb{C}) \to M_m(\mathbb{C})$) |
| `lem:is_kraus_cp_iff_is_cp_map` | Retired (no longer needed; removed from 3 `\uses{...}` lists in `ch01_positive_maps.tex`) |
