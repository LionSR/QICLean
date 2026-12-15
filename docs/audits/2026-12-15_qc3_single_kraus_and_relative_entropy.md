# Single Source of Truth Cleanup: Single-Kraus Unification and Relative-Entropy Deduplication

This note records the public declarations removed or relocated without `@[deprecated]` aliases
as part of Wave `Q-C3` of the QICLean single-source-of-truth campaign (following
`docs/project_conventions.md`, which specifies that QICLean does not retain otherwise dead
declarations solely as deprecated compatibility aliases). All removed declarations have zero
downstream callers in TNLean.

## 1. Unifying `unitaryConjLM` and `unitaryChannel` onto `singleKrausMap`

`unitaryConjLM` (`QICLean/Channel/TransferMatrix/Basic.lean`) and `unitaryChannel`
(`QICLean/Channel/Determinant/Basic.lean`) both duplicated the canonical rectangular
`singleKrausMap` (`QICLean/Channel/KrausMap/KrausCPTP.lean`), which already supplies
`singleKrausMap_apply`, `singleKrausMap_isCPMap`, and `singleKrausMap_isChannel`.

- **Retired from `QICLean/Channel/TransferMatrix/Basic.lean`:**
  - `unitaryConjLM` → `singleKrausMap`
  - `unitaryConjLM_apply` → `singleKrausMap_apply`
  - `unitaryConjLM_isCPMap` → `singleKrausMap_isCPMap`
  - `unitaryConjLM_isPositiveMap` → `(singleKrausMap_isCPMap _).isPositiveMap`
  - `IsPositiveMap.comp_unitaryConjLM` → direct composition with `(singleKrausMap_isCPMap _).isPositiveMap`
  - `unitaryConjLM_isTP_of_unitary` → `(singleKrausMap_isChannel _ _).tp`
  - `unitaryConjLM_isChannel_of_unitary` → `singleKrausMap_isChannel`
- **Retired from `QICLean/Channel/Determinant/Basic.lean`:**
  - `unitaryChannel` → `singleKrausMap (U : MatrixAlg d)`
  - `unitaryChannel_isPositiveMap` → `(singleKrausMap_isCPMap _).isPositiveMap`
  - `unitaryChannel_isCPMap` → `singleKrausMap_isCPMap`
  - `unitaryChannel_isTracePreserving` → `(singleKrausMap_isChannel _ _).tp`
  - `unitaryChannel_isChannel` → `singleKrausMap_isChannel`
- **Retired from `QICLean/Channel/LorentzNormalForm/InvertibleFilter.lean`:**
  - `Wolf.InvertibleFilter.map_eq_unitaryConjLM` (now definitional `rfl` since `InvertibleFilter.map`
    is `singleKrausMap`).
- **Retired square duplicates from `QICLean/Channel/LorentzNormalForm/Basic.lean`:**
  - `Wolf.unitaryConjLM_comp` (superseded by `singleKrausMap_comp` in `SingleKrausPositivity.lean`)
  - `Wolf.choiMatrix_unitaryConj_comp`, `Wolf.choiMatrix_comp_unitaryConj` (superseded by
    `Wolf.choiMatrixRect_unitaryConj_comp`, `Wolf.choiMatrixRect_comp_unitaryConj`)
  - `Wolf.traceRight_choiMatrix`, `Wolf.omega_coeff_ne_zero` (superseded by
    `ChoiRectangular.traceRight_choiMatrix`, used after collapsing `Wolf.exists_normal_form_generic`
    in `NormalForm.lean` onto `Wolf.exists_normal_form_generic_rect`).
- **Blueprint:** collapsed `thm:conjugation_filters_preserve_positivity` onto
  `lem:mpdo_single_kraus_map_cp` and `def:unitary_channel` onto `def:mpdo_single_kraus_map`
  (`ch01_positive_maps.tex`).

## 2. Relative-entropy double-sum, `posDefSet`, and partial-trace deduplication

- **Hoisted canonical spectral double-sum trace identities to `QICLean/Entropy/Relative/KleinInequality.lean`:**
  - Relocated `Matrix.IsHermitian.trace_cfc_mul_cfc_eq_double_sum` (from
    `RootFidelityRelativeEntropy.lean`) and `Matrix.re_trace_cfc_mul_cfc_eq_double_sum` (from
    `Relations.lean`, now a 1-line `.re` corollary) into `KleinInequality.lean`.
  - Retired the verbatim duplicate pair `TNLean.Klein.trace_cfc_mul_cfc_eq_double_sum` and
    `TNLean.Klein.re_trace_cfc_mul_cfc_eq_double_sum` from `RelativeEntropyConvexity.lean`.
- **Unified positive-definite domain set (`RelativeEntropyConvexity.lean`, `RelativeEntropyDataProcessing.lean`):**
  - Generalized `TNLean.RelativeEntropyConvexity.posDefSet` and `convex_posDefSet` from `Fin D` to
    arbitrary `{N : Type*} [Fintype N] [DecidableEq N]`.
  - Retired `TNLean.RelativeEntropyConvexity.posDefSetN` → `posDefSet`.
- **Retired `Matrix.partialTraceRight_posDef` (`RelativeEntropyDataProcessing.lean`):**
  - Replaced its calls in `RelativeEntropyDataProcessing.lean` and `WeylRelativeEntropyIntegral.lean`
    with the general `Matrix.PosDef.partialTraceRight` (`Algebra/PartialTrace.lean`).
