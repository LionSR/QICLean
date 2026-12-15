# Cross-Repo Wave PR-L1a Pass-Through & Dual Retirement Audit (2026-12-15)

This audit note records every public QICLean declaration (and deleted wrapper
module) removed without a deprecated compatibility alias (per
`docs/project_conventions.md`) in QICLean PR `#1535` (coordinated with the
companion TNLean pin-bump and migration PR). This wave reduces QICLean's
`PASS_THROUGH` allowlist from `25` entries to `4` (retiring `21` pass-through
declarations) and eliminates `3` cross-repo duals plus `1` private duplicate.

All QICLean Lean call sites, blueprint `\lean{...}` / `\uses{...}` tags, and
documentation entries have been updated accordingly; all downstream TNLean
references are migrated in the coordinated companion TNLean PR.

## 1. Retired `PASS_THROUGH` declarations (21 allowlist entries + helpers)

| Removed declaration | Removed module / location | Canonical replacement |
|---|---|---|
| `TwoSidedIdeal.ringEquiv_pi_simple_permutes_blockIdeals` | `QICLean/Algebra/Ring/PiSimpleIdeal.lean` | `TwoSidedIdeal.exists_blockEquiv_of_ringEquiv_pi_simple` |
| `Matrix.gram_conj_eq_conjTranspose_of_dressed_adjoint` | `QICLean/Analysis/Gram/MatrixGramConjugation.lean` | `Matrix.gram_conj_eq_of_dressed_target` |
| `Matrix.gram_conj_eq_gram_conj_of_dressed_adjoint` | `QICLean/Analysis/Gram/MatrixGramConjugation.lean` | `Matrix.gram_conj_eq_gram_conj_of_common_dressed_target` |
| `unitInterval_eq_of_lowerSemicontinuous_nat_mul_eq` | `QICLean/Analysis/Topology/LowerSemicontinuousProduct.lean` | `eq_of_lowerSemicontinuous_nat_mul_eq` |
| `Matrix.traceNorm_eq_re_trace_sqrt` | `QICLean/Analysis/TraceNorm/Basic.lean` | `Matrix.traceNorm_eq_re_trace_abs` |
| `Matrix.trace_directSumDiagonalEmbedding` | `QICLean/Channel/FixedPoint/DirectSum/DirectSumExtension.lean` | `Matrix.directSumDiagonalEmbedding_apply` + `Matrix.trace_blockDiagonal'` |
| `kraus_same_map_of_unitary_combination` | `QICLean/Channel/Kraus/UnitaryFreedom.lean` | `kraus_same_map_of_isometry_combination` |
| `Kraus.posSemidef_eq_zero_of_posDef_trace_mul_eq_zero` | `QICLean/Channel/Positive/PositiveMap.lean` | `Matrix.posSemidef_eq_zero_of_posDef_trace_mul_eq_zero` |
| `Matrix.complementaryWeylTwirl_eq_partialTraceRight_kronecker` | `QICLean/Channel/Twirl/ComplementaryWeylTwirl.lean` | `Matrix.sum_kronecker_one_reindexedWeyl_conj` |
| `Entropy.strongSubadditivity` | `QICLean/Entropy/StrongSubadditivity/Basic.lean` | `strong_subadditivity_general` |
| `Entropy.QuantumMarkovDecomposition` | `QICLean/Entropy/StrongSubadditivity/MarkovChain.lean` | `HayashiMarkovDecomposition` |
| `Entropy.ssaEquality_iff_exists_quantumMarkovDecomposition` | `QICLean/Entropy/StrongSubadditivity/MarkovChain.lean` | `hayashi_ssa_equality_characterization` |
| `TripartiteDecorrelation.marginalXB` | `QICLean/Entropy/StrongSubadditivity/TripartiteDecorrelation.lean` | `Matrix.partialTraceLeft` |
| `Entropy.inner_toEuclideanLin_eq_trace` | `QICLean/Entropy/VonNeumann/Entropy.lean` | `Matrix.inner_toEuclideanLin_eq_trace` |
| `Kraus.gaugeTensor` | `QICLean/Kraus/MixedMap/GaugeConstruction.lean` | `Kraus.gaugeFamily` |
| `Kraus.gaugeTensor_apply` | `QICLean/Kraus/MixedMap/GaugeConstruction.lean` | `Kraus.gaugeFamily_apply` / `rfl` |
| `Kraus.mixedTransferSpectralRadius` | `QICLean/Kraus/MixedMap/TransferOperatorGapNormalized.lean` (module deleted) | `Kraus.mixedMapSpectralRadius` |
| `Kraus.mixedTransferSpectralRadius_eq` | `QICLean/Kraus/MixedMap/TransferOperatorGapNormalized.lean` (module deleted) | `rfl` (definitional via `Kraus.mixedMapSpectralRadius`) |
| `Kraus.mixedTransferSpectralRadius₂_same_dim` | `QICLean/Kraus/MixedMap/TransferOperatorGapNormalized.lean` (module deleted) | `rfl` (definitional via `Kraus.mixedMapSpectralRadius`) |
| `Kraus.eigenvalue_norm_le_one` | `QICLean/Kraus/MixedMap/TransferOperatorGapNormalized.lean` (module deleted) | `Kraus.eigenvalue_norm_le_one_mixedMapLM_of_isTP` |
| `Kraus.spectralRadius_mixedTransfer_le_one` | `QICLean/Kraus/MixedMap/TransferOperatorGapNormalized.lean` (module deleted) | `Kraus.mixedMapSpectralRadius_le_one_of_isTP` |
| `Kraus.mixedTransferSpectralRadius₂` | `QICLean/Kraus/MixedMap/TransferOperatorGapRectNormalized.lean` (module deleted) | `Kraus.mixedMapSpectralRadius` |
| `Kraus.mixedTransferSpectralRadius₂_eq` | `QICLean/Kraus/MixedMap/TransferOperatorGapRectNormalized.lean` (module deleted) | `rfl` (definitional via `Kraus.mixedMapSpectralRadius`) |
| `Kraus.eigenvalue_norm_le_one₂` | `QICLean/Kraus/MixedMap/TransferOperatorGapRectNormalized.lean` (module deleted) | `Kraus.eigenvalue_norm_le_one_mixedMapLM_of_isTP` |
| `Kraus.spectralRadius_mixedTransfer₂_le_one` | `QICLean/Kraus/MixedMap/TransferOperatorGapRectNormalized.lean` (module deleted) | `Kraus.mixedMapSpectralRadius_le_one_of_isTP` |
| `Kraus.transferMap_isCPMap` | `QICLean/Kraus/Transfer.lean` | `Kraus.isCPMap_mapLM` |
| `Kraus.wordSpan_mono_succ_of_one_mem_wordSpan_one` | `QICLean/Kraus/Wielandt/SpanGrowth/CumulativeToWordSpan.lean` | `Kraus.wordSpan_mono_of_one_mem_wordSpan` |
| `Kraus.cumulativeSpan_eq_top` | `QICLean/Kraus/Wielandt/SpanGrowth/NonzeroTraceProduct.lean` | `Kraus.cumulativeSpan_eq_top_of_wordSpan_eq_top_bound` |

## 2. Retired cross-repo duals and private duplicates

| Removed declaration | Removed module / location | Canonical replacement |
|---|---|---|
| `Matrix.directSumMapExtension` | `QICLean/Channel/FixedPoint/DirectSum/DirectSumKraus.lean` | `Matrix.directSumExtension` (`DirectSumExtension.lean`) |
| `Matrix.directSumMapExtension_apply` | `QICLean/Channel/FixedPoint/DirectSum/DirectSumKraus.lean` | `Matrix.directSumExtension_apply` |
| `Matrix.directSumMapExtension_comp` | `QICLean/Channel/FixedPoint/DirectSum/DirectSumKraus.lean` | `Matrix.directSumExtension_comp` (renamed in place) |
| `Matrix.directSumMapExtension_self` | `QICLean/Channel/FixedPoint/DirectSum/DirectSumKraus.lean` | `rfl` (`Matrix.directSumExtension`) |
| `Matrix.IsTracePreservingBetweenDirectSums` | `QICLean/Channel/FixedPoint/DirectSum/TraceNonincreasingDirectSum.lean` | `Matrix.IsTracePreservingDirectSumMap` (`DirectSumExtension.lean`) |
| `Matrix.isTracePreservingBetweenDirectSums_iff_isTracePreservingDirectSumMap` | `QICLean/Channel/FixedPoint/DirectSum/TraceNonincreasingDirectSum.lean` | `Iff.rfl` (deleted after collapsing predicate) |
| `Matrix.IsTracePreservingBetweenDirectSums.directSumTraceAdjointMap_one` | `QICLean/Channel/FixedPoint/DirectSum/DirectSumTraceAdjoint.lean` | `Matrix.IsTracePreservingDirectSumMap.directSumTraceAdjointMap_one` (renamed in place) |
| `QuantumCircuit.cutSchmidtRank` | `QICLean/Circuit/Compile/PortEntanglementBound.lean` | `ManyBody.cutRank` (`QICLean/ManyBody/Sites/CutMatrix.lean`) |
| `UnitalChannelRank.posSemidef_of_hermitian_idempotent` (private) | `QICLean/Channel/PSDConeAutomorphism/UnitalChannelRank.lean` | `isOrthogonalProjection_posSemidef` |

## 3. Collapsed QICLean blueprint entries

| Removed blueprint label | Consolidated entry |
|---|---|
| `thm:direct_sum_map_extension_self` | `def:direct_sum_extension` |
| `thm:kraus_same_map_of_unitary_combination` | `thm:kraus_same_map_of_isometry_combination` |
| `lem:posSemidef_eq_zero_of_posDef_trace_mul_eq_zero` | `lem:posDef_weighted_trace_faithful` |
| `def:protocols_cut_schmidt_rank` | `def:sites_cut_matrix` |
| `thm:entropy_strong_subadditivity` | `thm:strong_subadditivity` |
| `def:entropy_quantum_markov_decomposition` | `def:hayashi_markov_decomposition` |
| `thm:entropy_ssa_equality_quantum_markov` | `thm:hayashi_ssa_equality_characterization` |
| `thm:transfer_cp` | `thm:kraus_map_cp` |
