# Wave PR-L2c Audit Note: Generalizing `IsChannel` and Retiring `IsKrausCPTP`

**Date:** 2026-12-15
**PR:** Wave PR-L2c (`LionSR/QICLean#1540`, coordinated with open companion PR `LionSR/TNLean#11312`)
**Policy reference:** `docs/project_conventions.md` (no-deprecation-alias rule)

## Summary

`IsChannel` (`QICLean/Channel/Basic.lean`) has been generalized from square
endomorphisms `Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ` to arbitrary finite-dimensional
rectangular maps `Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ` (with minimal binders
`{m n : Type*} [Fintype n] [Fintype m]`, dropping `[DecidableEq]`), unifying the
two parallel CPTP predicates (`IsChannel` and `IsKrausCPTP`) into a single
canonical definition.

No `@[deprecated]` aliases are retained; every downstream caller in QICLean is
migrated here, and every TNLean caller is migrated in the open companion PR
`LionSR/TNLean#11312` landing together in the same lockstep wave (no release tag
is cut before both PRs merge).

## Retired Declarations and Replacements

| Retired Declaration | Previous Location | Canonical Replacement |
|---|---|---|
| `IsKrausCPTP` | `QICLean/Channel/KrausMap/KrausCPTP.lean` | `IsChannel` (`QICLean/Channel/Basic.lean`) |
| `IsKrausCPTP.isKrausCP` | `QICLean/Channel/KrausMap/KrausCPTP.lean` | `IsChannel.cp` (`QICLean/Channel/Basic.lean`) |
| `IsKrausCPTP.trace_map` | `QICLean/Channel/KrausMap/KrausCPTP.lean` | `IsChannel.tp` (`QICLean/Channel/Basic.lean`) |
| `isKrausCPTP_of_isKrausCP_trace_preserving` | `QICLean/Channel/KrausMap/KrausCPTP.lean` | `IsChannel.mk` / `⟨hCP, hTP⟩` |
| `private QuantumCircuit.isKrausCPTP_of_krausFamily` | `QICLean/Circuit/Compile/QCccAdaptiveLOCCBase.lean` | `KrausFamily.isChannel_map` (`QICLean/Channel/KrausMap/KrausFamily.lean`) |

## Moved / Generalized / Added Core Declarations

- `IsChannel`, `IsChannel.pos`, `IsChannel.map_posSemidef` (`QICLean/Channel/Basic.lean`): generalized to rectangular `{m n : Type*} [Fintype n] [Fintype m]` without `[DecidableEq]`.
- `isChannel_id`, `isChannel_comp` (`QICLean/Channel/Basic.lean`): moved from `KrausCPTP.lean` (replacing `isKrausCPTP_id`, `isKrausCPTP_comp`, keeping the chronological `(hT) (hS)` argument order of `isKrausCPTP_comp` and dropping `[DecidableEq]`).
- `isChannel_iff_exists_kraus_normalized`, `IsChannel.exists_kraus_normalized` (`QICLean/Channel/KrausMap/KrausCPTP.lean`): rectangular Kraus-resolution characterization of `IsChannel`, replacing direct existential destructuring/construction on `IsKrausCPTP`.
- `IsChannel.traceAdjointMap_one` (`QICLean/Channel/KrausMap/KrausCPTP.lean`): renamed from `IsKrausCPTP.traceAdjointMap_one`.

## Renamed Declarations (`*IsKrausCPTP*` / `*isKrausCPTP*` → `*IsChannel*` / `*isChannel*`)

All remaining public declarations naming `IsKrausCPTP` or `isKrausCPTP` across
`QICLean/` are renamed 1-for-1 to `IsChannel` / `isChannel`, including:

- `QICLean/Channel/KrausMap/KrausCPTP.lean`: `isChannel_of_singleKraus`, `singleKrausMap_isChannel`, `Matrix.equivReindexMap_isChannel`, `Matrix.rectangularKrausMap_isChannel`, `Matrix.controlledKrausMap_isChannel`, `Matrix.partialTraceRightLM_isChannel`, `Matrix.controlledPartialTraceRightLM_isChannel`, `Matrix.preparationMap_isChannel`
- `QICLean/Channel/KrausMap/KrausFamily.lean`: `KrausFamily.isChannel_map`
- `QICLean/Channel/KrausMap/KrausFamilyAncilla.lean`: `KrausFamily.IsTP.isChannel_sum_comp`
- `QICLean/Channel/KrausMap/LocalizedKrausCPTP.lean`: `Matrix.tensorMapIdLM_isChannel`, `Matrix.idTensorMapLM_isChannel`
- `QICLean/Channel/KrausMap/{FlaggedCompletion,OrderedRectangular,ProjectiveResolution,SupportCompletion}.lean`: `Matrix.flaggedOperations_isChannel`, `Matrix.flaggedDefectSquare_isChannel`, `Matrix.channelInterval_isChannel`, `isChannel_sum_comp_singleKrausMap_of_starProjectionResolution`, `isChannel_sum_comp_singleKrausMap_of_projectiveResolution`, `Matrix.tracePrepareMap_isChannel`, `Matrix.supportCompletion_isChannel`
- `QICLean/Channel/Dilation/{OpenSystemRectangular,StinespringRectangular}.lean`: `Channel.output_dimension_pos_of_isChannel`, `Channel.IsChannel.exists_openSystem_unitary`, `ChoiRectangular.exists_stinespringV_schrodinger_of_isChannel`
- `QICLean/Channel/ConditionalExpectation/`: `Matrix.coordinateDirectSumConditionalExpectation_isChannel`, `Matrix.coordinateDirectSumConditionalExpectation_isChannel_and_isConditionalExpectation`, `Matrix.rightFactorConditionalExpectation_isChannel`, `Matrix.rightFactorConditionalExpectation_isChannel_and_isConditionalExpectation`, `StarSubalgebra.exists_channel_conditionalExpectation` (from `exists_krausCPTP_conditionalExpectation`)
- `QICLean/Channel/Measurement/`: `Matrix.ReferenceReplacementBound.comp_channel` (from `comp_krausCPTP`)
- `QICLean/Channel/Positive/`, `QICLean/Channel/POVM/`, `QICLean/Channel/Recovery/`, `QICLean/Channel/Schwarz/`: `Matrix.amplitudeDamping_isChannel`, `Matrix.antisymmetricTransposeDepolarizing_isChannel`, `Matrix.basisMeasurePrepare_isChannel`, `Matrix.binaryMeasurePrepare_isChannel`, `Matrix.parallelSymmetricTransposeDepolarizing_isChannel`, `Matrix.unitaryReindexLinearEquiv_toLinearMap_isChannel`, `Matrix.unitaryReindexLinearEquiv_symm_toLinearMap_isChannel`, `Matrix.binaryPinchMap_isChannel`, `Matrix.qubitZDephasing_isChannel`, `Matrix.qubitXDephasing_isChannel`, `Matrix.qubitDephasedFlip_isChannel`, `Matrix.qubitResetFlip_isChannel`, `Matrix.symmetricTransposeDepolarizing_isChannel`, `Matrix.transposeDepolarizing_isChannel_iff`, `Matrix.transposeDepolarizing_isChannel_iff_mem_interval`, `Matrix.effectReadoutMap_isChannel_of_POVM`, `Matrix.isChannel_noisyBasisReadout`, `Matrix.partialTraceRightPetzChannel_isChannel`, `Matrix.partialTraceRightPetzChannel_maximallyMixedTensor_isChannel`, `Matrix.supportedMarginalMap_isChannel`, `Matrix.IsChannel.supportProj_mul_map`, `Matrix.IsChannel.map_mul_supportProj`, `Matrix.outputSupportCompressedMap_isChannel`
- `QICLean/Circuit/`, `QICLean/Entropy/`, `QICLean/Kraus/`, `QICLean/ManyBody/`: `QuantumCircuit.Circuit.isChannel_map`, `QuantumCircuit.IsAdaptiveProtocol.isChannel`, `QuantumCircuit.IsProtocol.isChannel`, `QuantumCircuit.IsQCccProtocol.isChannel`, `QuantumCircuit.IsSiteProductLOCC.isChannel`, `QuantumCircuit.isChannel_vecMulVec_diag`, `QuantumCircuit.eq_zero_of_sum_isChannel_vecMulVec_diag`, `Matrix.petzMiddleChannel_isChannel`, `Matrix.MarkovDilation.pureAncillaRecovery_isChannel`, `Matrix.partialTraceRightPetzChannel_traceA_ABC_isChannel`, `Matrix.spectralPinch_isChannel`, `IsChannel.tensorMapId_posSemidef`, `IsChannel.idTensorMap_posSemidef`, `IsChannel.tensorMapBoth_posSemidef`, `IsChannel.mutualInformation_tensorMapId_le`, `IsChannel.mutualInformation_idTensorMap_le`, `IsChannel.mutualInformation_tensorMapBoth_le`, `Matrix.isChannel_rectangularKrausMap_finCast`, `ManyBody.regionExpectationLM_isChannel`

## Blueprint and Documentation Updates

- Generalized `def:channel` (`blueprint/src/chapter/ch02_channels_positive_map_and_channel_foundations.tex`) to rectangular maps $\MN{n}\to\MN{m}$.
- Retired `def:is_kraus_cptp`, `thm:is_kraus_cptp_of_is_kraus_cp_trace_preserving`, and `thm:is_kraus_cptp_trace_map` in `blueprint/src/chapter/ch02_channels_rectangular_kraus_maps.tex`, replacing the last two with `thm:channel_iff_kraus_normalized` (`isChannel_iff_exists_kraus_normalized`, `IsChannel.exists_kraus_normalized`).
- Updated 18 blueprint `.tex` files, `docs/paper-gaps/wolf_choi_rectangular_scope.tex`, `docs/paper-gaps/wolf_prop1_5_one_factor_scope.tex`, `docs/paper-gaps/cpgsv17_mpdo_mutual_information_bound.tex`, `docs/circuit_models_and_resource_acceptance.md`, and `docs/library_layers_inventory.md`.
