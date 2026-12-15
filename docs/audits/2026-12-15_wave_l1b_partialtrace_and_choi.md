# Wave L1b: Partial Trace and Choi Matrix Unification

**Date:** 2026-12-15
**Scope:** Cross-repo lockstep cleanup (coordinated companion PR in TNLean).

## Summary

This audit records the public declarations and blueprint entries removed without
deprecated compatibility aliases during Cross-Repo Lockstep Wave L1b, per
`docs/project_conventions.md` (API stability and deprecation policy). Every
retired declaration was definitionally equal (`rfl`) to its canonical general
counterpart in `QICLean/Algebra/PartialTrace.lean` or
`QICLean/Channel/Choi/Rectangular.lean`.

This wave also retires 3 of the final 4 entries in
`scripts/check_pass_through_declarations.py` (`Matrix.traceLeft`,
`Matrix.traceLeft_kronecker`, `Matrix.traceRight`), leaving only
`Kraus.transferMap`.

## Retired Declarations — Part 1: Partial Trace (`QICLean/Algebra/PartialTrace.lean`)

| Removed declaration | Original module | Canonical replacement |
|---|---|---|
| `Matrix.traceLeft` | `QICLean/Algebra/PartialTrace.lean` | `Matrix.partialTraceLeft` |
| `Matrix.traceRight` | `QICLean/Algebra/PartialTrace.lean` | `Matrix.partialTraceRight` |
| `Matrix.traceLeft_apply` | `QICLean/Algebra/PartialTrace.lean` | `Matrix.partialTraceLeft_apply` |
| `Matrix.traceRight_apply` | `QICLean/Algebra/PartialTrace.lean` | `Matrix.partialTraceRight_apply` |
| `Matrix.trace_eq_trace_traceLeft` | `QICLean/Algebra/PartialTrace.lean` | `(Matrix.trace_partialTraceLeft _).symm` |
| `Matrix.traceLeft_add` | `QICLean/Algebra/PartialTrace.lean` | `Matrix.partialTraceLeft_add` (promoted) |
| `Matrix.traceLeft_smul` | `QICLean/Algebra/PartialTrace.lean` | `Matrix.partialTraceLeft_smul` (promoted) |
| `Matrix.traceLeft_kronecker` | `QICLean/Algebra/PartialTrace.lean` | `Matrix.partialTraceLeft_kronecker` |
| `Matrix.traceRight_kronecker` | `QICLean/Algebra/PartialTrace.lean` | `Matrix.partialTraceRight_kronecker` |
| `Matrix.traceLeft_one` | `QICLean/Algebra/PartialTrace.lean` | `Matrix.partialTraceLeft_one` (promoted) |
| `Matrix.traceRight_one` | `QICLean/Algebra/PartialTrace.lean` | `Matrix.partialTraceRight_one` |
| `Matrix.traceLeft_isHermitian` | `QICLean/Algebra/PartialTrace.lean` | `Matrix.partialTraceLeft_isHermitian` |
| `Matrix.traceRight_isHermitian` | `QICLean/Algebra/PartialTrace.lean` | `Matrix.partialTraceRight_isHermitian` |
| `Matrix.PosSemidef.traceLeft` | `QICLean/Algebra/PartialTrace.lean` | `Matrix.PosSemidef.partialTraceLeft` |
| `Matrix.PosSemidef.traceRight` | `QICLean/Algebra/PartialTrace.lean` | `Matrix.PosSemidef.partialTraceRight` |
| `Wolf.trace_eq_trace_traceRight` | `QICLean/Channel/LorentzNormalForm/Basic.lean` | `(Matrix.trace_partialTraceRight _).symm` |

## Retired Declarations — Part 2: Choi Matrix & Square Compression Wrappers

| Removed declaration | Original module | Canonical replacement |
|---|---|---|
| `ChoiJamiolkowski.choiMatrix` | `QICLean/Channel/Choi/Rectangular.lean` | `ChoiRectangular.choiMatrix` |
| `ChoiRectangular.choiMatrix_eq_choiJamiolkowski` | `QICLean/Channel/Choi/Rectangular.lean` | Retired bridge (`rfl` after unification) |
| `ChoiJamiolkowski.choiMatrix_apply` | `QICLean/Channel/Choi/Jamiolkowski.lean` | `ChoiRectangular.choiMatrix_apply` |
| `ChoiJamiolkowski.choiMatrix_add` | `QICLean/Channel/Choi/Jamiolkowski.lean` | `ChoiRectangular.choiMatrix_add` |
| `ChoiJamiolkowski.choiMatrix_smul` | `QICLean/Channel/Choi/Jamiolkowski.lean` | `ChoiRectangular.choiMatrix_smul` |
| `ChoiJamiolkowski.choiMatrix_neg` | `QICLean/Channel/Choi/Jamiolkowski.lean` | `ChoiRectangular.choiMatrix_neg` (promoted) |
| `ChoiJamiolkowski.rightTensorMatrix_mul_choiMatrix_mul_conjTranspose` | `QICLean/Channel/Schwarz/ChoiCompression.lean` | `ChoiJamiolkowski.rightTensorMatrix_mul_choiMatrix_mul_conjTranspose_rectangular` |
| `ChoiJamiolkowski.rightTensor_choiMatrix_quadraticForm_eq` | `QICLean/Channel/Schwarz/ChoiCompression.lean` | `ChoiJamiolkowski.rightTensor_choiMatrix_quadraticForm_eq_rectangular` |
| `ChoiJamiolkowski.rightCompression_quadraticForm_eq_choiMatrix_quadraticForm` | `QICLean/Channel/Schwarz/ChoiCompression.lean` | `ChoiJamiolkowski.rightCompression_quadraticForm_eq_choiMatrix_quadraticForm_rectangular` |
| `ChoiJamiolkowski.isNPositiveMap_of_forall_hasSchmidtRankLE_choiMatrix_quadraticForm_nonneg` | `QICLean/Channel/Schwarz/ChoiCompression.lean` | `ChoiJamiolkowski.isNPositiveMap_of_forall_hasSchmidtRankLE_choiMatrix_quadraticForm_nonneg_rectangular` |
| `ChoiJamiolkowski.IsNPositiveMap.rightTensor_choiMatrix_sandwich_posSemidef` | `QICLean/Channel/Schwarz/ChoiCompression.lean` | `ChoiJamiolkowski.IsNPositiveMap.rightTensor_choiMatrix_sandwich_posSemidef_rectangular` |
| `ChoiJamiolkowski.rightTensorMatrix_mul_conjTranspose_choi_sandwich_eq` | `QICLean/Channel/Schwarz/ChoiCompression.lean` | `ChoiJamiolkowski.rightTensorMatrix_mul_conjTranspose_choi_sandwich_eq_rectangular` |
| `ChoiJamiolkowski.IsNPositiveMap.rightTensor_choiMatrix_sandwich_posSemidef_of_mul_conjTranspose` | `QICLean/Channel/Schwarz/ChoiCompression.lean` | `ChoiJamiolkowski.IsNPositiveMap.rightTensor_choiMatrix_sandwich_posSemidef_of_mul_conjTranspose_rectangular` |
| `ChoiJamiolkowski.IsNPositiveMap.rightTensor_choiMatrix_sandwich_posSemidef_of_isHermitian_idempotent_rank` | `QICLean/Channel/Schwarz/ChoiCompression.lean` | `ChoiJamiolkowski.IsNPositiveMap.rightProjection_choiMatrix_sandwich_posSemidef_rectangular` |
| `ChoiJamiolkowski.rightCompression_posSemidef_of_rightTensorMatrix_sandwich_posSemidef_of_mul_eq_self` | `QICLean/Channel/Schwarz/ChoiCompression.lean` | `ChoiJamiolkowski.rightCompression_posSemidef_of_projection_sandwich_of_mul_eq_self_rectangular` |
| `ChoiJamiolkowski.isNPositiveMap_of_forall_rankProjection_rightTensor_choiMatrix_sandwich_posSemidef` | `QICLean/Channel/Schwarz/ChoiCompression.lean` | `ChoiJamiolkowski.isNPositiveMap_of_forall_rankProjection_choiMatrix_sandwich_posSemidef_rectangular` |
| `ChoiJamiolkowski.isNPositiveMap_iff_forall_rankProjection_rightTensor_choiMatrix_sandwich_posSemidef` | `QICLean/Channel/Schwarz/ChoiCompression.lean` | `ChoiJamiolkowski.isNPositiveMap_iff_forall_rankProjection_choiMatrix_sandwich_posSemidef_rectangular` |
| `ChoiJamiolkowski.IsNPositiveMap.choiMatrix_quadraticForm_nonneg_of_hasSchmidtRankLE` | `QICLean/Channel/Schwarz/ChoiCompression.lean` | `ChoiJamiolkowski.IsNPositiveMap.choiMatrix_quadraticForm_nonneg_of_hasSchmidtRankLE_rectangular` |
| `ChoiJamiolkowski.isNPositiveMap_iff_forall_hasSchmidtRankLE_choiMatrix_quadraticForm_nonneg` | `QICLean/Channel/Schwarz/ChoiCompression.lean` | `ChoiJamiolkowski.isNPositiveMap_iff_forall_hasSchmidtRankLE_choiMatrix_quadraticForm_nonneg_rectangular` |

## Collapsed Blueprint Entries

| Removed label | Original file | Canonical replacement |
|---|---|---|
| `def:choi_matrix` | `blueprint/src/chapter/ch03_channel_representations_choi_foundations.tex` | `def:choi_matrix_rect` (`blueprint/src/chapter/ch02_channels_rectangular_kraus_maps.tex`) |
