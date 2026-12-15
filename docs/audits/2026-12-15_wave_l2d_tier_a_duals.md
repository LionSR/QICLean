# Wave L2d: Tier-A Dual-Definition and Dead-Alias Retirement

**Date:** 2026-12-15
**Scope:** Standalone QICLean cleanup (zero downstream TNLean callers).

## Summary

This audit records the public declarations and blueprint entries removed or
renamed without deprecated compatibility aliases during Wave L2d, per
`docs/project_conventions.md` (API stability and deprecation policy). Every
retired declaration had an exact canonical counterpart already present in
QICLean.

## Retired Declarations

| Removed declaration | Original module | Canonical replacement |
|---|---|---|
| `nPositiveAmpliation` | `QICLean/Channel/Schwarz/TwoPositive.lean` | `Matrix.tensorMapIdLM` (`QICLean/Algebra/Kronecker/TensorMap.lean`) |
| `isNPositiveMap_iff_isPositiveMap_nPositiveAmpliation` | `QICLean/Channel/Schwarz/TwoPositive.lean` | `isNPositiveMap_iff_isPositiveMap_tensorMapIdLM` |
| `nPositiveAmpliation_traceAdjointMap` | `QICLean/Channel/Schwarz/TwoPositive.lean` | `tensorMapIdLM_traceAdjointMap` |
| `ChoiJamiolkowski.nPositiveAmpliation_rankOne_eq_rightCompression` | `QICLean/Channel/Schwarz/ChoiCompression.lean` | `ChoiJamiolkowski.tensorMapIdLM_rankOne_eq_rightCompression` |
| `Matrix.tensorMapId_eq_nPositiveAmpliation` | `QICLean/Channel/Entanglement/SchmidtNumber.lean` | Definitionally `rfl` once `nPositiveAmpliation` is retired |
| `Matrix.traceLeftA` | `QICLean/Analysis/Support/MarginalSupport.lean` | `Matrix.partialTraceLeft` (`QICLean/Algebra/PartialTrace.lean`) |
| `Matrix.traceLeftA_posDef` | `QICLean/Analysis/Support/MarginalSupport.lean` | `Matrix.PosDef.partialTraceLeft` (`QICLean/Algebra/PartialTrace.lean`) |
| `Matrix.traceLeftA_posSemidef` | `QICLean/Analysis/Support/MarginalSupport.lean` | `Matrix.PosSemidef.partialTraceLeft` (`QICLean/Algebra/PartialTrace.lean`) |
| `Matrix.traceRight_posDef` | `QICLean/Analysis/Support/MarginalSupport.lean` | `Matrix.PosDef.partialTraceRight` (`QICLean/Algebra/PartialTrace.lean`) |
| `Matrix.traceRight_posSemidef` | `QICLean/Analysis/Support/MarginalSupport.lean` | `Matrix.PosSemidef.partialTraceRight` (`QICLean/Algebra/PartialTrace.lean`) |
| `Matrix.traceLeftA_lift_trace` | `QICLean/Analysis/Support/MarginalSupport.lean` | `Matrix.partialTraceLeft_lift_trace` |
| `Wolf.traceLeft_eq_traceLeftA` | `QICLean/Channel/LorentzNormalForm/Basic.lean` | Retired bridge (`Matrix.traceLeft` = `Matrix.partialTraceLeft`) |
| `Wolf.minkowskiMetric` | `QICLean/Channel/LorentzNormalForm/SpinorAction.lean` | `Matrix.minkowskiMetric` (`QICLean/Algebra/Matrix/MinkowskiCanonicalPair.lean`) |
| `Wolf.minkowskiMetric_mul_self` | `QICLean/Channel/LorentzNormalForm/SpinorAction.lean` | `Matrix.minkowskiMetric_mul_self` (`QICLean/Algebra/Matrix/MinkowskiCanonicalPair.lean`) |
| `Wolf.minkowskiMetric_transpose` | `QICLean/Channel/LorentzNormalForm/SpinorCover.lean` | `Matrix.minkowskiMetric_transpose` (`QICLean/Algebra/Matrix/MinkowskiCanonicalPair.lean`) |
| `Wolf.minkowskiBilinear` | `QICLean/Channel/LorentzNormalForm/SpinorAction.lean` | `Matrix.minkowskiForm` (`QICLean/Algebra/Matrix/MinkowskiForm.lean`) |
| `Wolf.minkowskiBilinear_eq_dotProduct_metric_mulVec` | `QICLean/Channel/LorentzNormalForm/SpinorAction.lean` | Definition of `Matrix.minkowskiForm` (`rfl`) |
| `Wolf.minkowskiQuadratic_eq_bilinear_self` | `QICLean/Channel/LorentzNormalForm/SpinorAction.lean` | `Wolf.minkowskiQuadratic_eq_minkowskiForm_self` |
| `Wolf.minkowskiBilinear_polarization` | `QICLean/Channel/LorentzNormalForm/SpinorAction.lean` | `Wolf.minkowskiForm_polarization` |
| `Wolf.spinorMatrix_preserves_minkowskiBilinear` | `QICLean/Channel/LorentzNormalForm/SpinorAction.lean` | `Wolf.spinorMatrix_preserves_minkowskiForm` |
| `Wolf.wolf_minkowskiMetric_eq` | `QICLean/Channel/LorentzNormalForm/LorentzFrame.lean` | Retired bridge (`Wolf.minkowskiMetric` unified with `Matrix.minkowskiMetric`) |
| `Wolf.wolf_minkowskiBilinear_eq` | `QICLean/Channel/LorentzNormalForm/LorentzFrame.lean` | Retired bridge (`Wolf.minkowskiBilinear` unified with `Matrix.minkowskiForm`) |
| `Wolf.wolf_minkowskiQuadratic_eq` | `QICLean/Channel/LorentzNormalForm/LorentzFrame.lean` | `Wolf.minkowskiQuadratic_eq_minkowskiForm_self` |
| `Wolf.isSpecialOrthochronousLorentz_iff_matrix` | `QICLean/Channel/LorentzNormalForm/LorentzFrame.lean` | Definition of `Wolf.IsSpecialOrthochronousLorentz` (`Iff.rfl`) |
| `ChannelDeterminant.Internal.MatrixAlg` | `QICLean/Channel/Determinant/Basic.lean` | `_root_.MatrixAlg` (`QICLean/Algebra/Hermitian/CornerCompression.lean`) |
| `ChannelDeterminant.Internal.MatrixEnd` | `QICLean/Channel/Determinant/Basic.lean` | `_root_.MatrixEnd` (`QICLean/Algebra/Hermitian/CornerCompression.lean`) |
| `sandwichMap` (deprecated) | `QICLean/Channel/KrausMap/KrausCPTP.lean` | `singleKrausMap` |
| `sandwichMap_apply` (deprecated) | `QICLean/Channel/KrausMap/KrausCPTP.lean` | `singleKrausMap_apply` |
| `sandwichMap_isKrausCPTP` (deprecated) | `QICLean/Channel/KrausMap/KrausCPTP.lean` | `singleKrausMap_isKrausCPTP` |
| `Matrix.conjTranspose_inv_cfc_sqrt_mul_self_of_posDef` (deprecated) | `QICLean/Channel/TransferMatrix/Basic.lean` | `Matrix.conjTranspose_inv_sqrt_mul_self_mul_inv_sqrt_eq_one_of_posDef` |
| `TensorPower.ReplicaTransport.realCoherentIntegral_nonneg` (deprecated) | `QICLean/ManyBody/Replica/BandMetric/Energy.lean` | `TensorPower.realCoherentIntegral_nonneg` (`QICLean/ManyBody/Replica/Symbol/CoherentMeasure.lean`) |

## Collapsed Blueprint Entries

| Removed label | Original file | Canonical replacement |
|---|---|---|
| `def:blockwise_ampliation` | `blueprint/src/chapter/ch04_positive_not_cp_two_positive_schmidt_and_choi.tex` | `def:tensor_map_id` (`blueprint/src/chapter/ch03_channel_representations_choi_foundations.tex`) |
