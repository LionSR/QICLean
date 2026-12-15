# Audit: Retire Superseded Schmidt-Number Padding, Wedderburn Stub, and Duplicate Nonnegative Spectral Projection

Date: 2026-12-15

## Summary

Retires three pure-QICLean dual systems (zero TNLean callers or importers, zero
internal QICLean callers) onto their canonical, source-general definitions:

1. **Generalize Wolf's reduction criterion in `SchmidtNumber.lean` and delete
   `SchmidtNumberFactors.lean`**:
   - Generalized `Matrix.tensorMapId_tEta_posSemidef_of_hasSchmidtRankLE`,
     `Matrix.HasSchmidtNumberLE.tensorMapId_tEta_posSemidef`,
     `Matrix.reductionCriterion_left_of_hasSchmidtNumberLE`, and
     `Matrix.reductionCriterion_right_of_hasSchmidtNumberLE` in
     `QICLean/Channel/Entanglement/SchmidtNumber.lean` from square `Fin D × Fin D`
     to arbitrary bipartite dimensions `Fin d × Fin d'` using the already rectangular
     `Matrix.HasSchmidtNumberLE.tensorMapId_posSemidef`.
   - Deleted `QICLean/Channel/Entanglement/SchmidtNumberFactors.lean` (zero QICLean
     or TNLean importers), retiring its superseded zero-padding helpers and
     `_general` duplicate theorems:
     - `Matrix.padSecondFactor`, `Matrix.cornerEmbed`,
       `Matrix.padSecondFactor_cornerEmbed`, `Matrix.hasSchmidtRankLE_padSecondFactor`,
       `Matrix.tensorMapId_padSecondFactor_submatrix`,
       `Matrix.tensorMapId_posSemidef_of_hasSchmidtRankLE'`,
       `Matrix.HasSchmidtNumberLE.tensorMapId_posSemidef'`,
       `Matrix.posSemidef_of_submatrix_corner`, `Matrix.padFirstFactor`,
       `Matrix.cornerEmbedFirst`, `Matrix.padFirstFactor_cornerEmbedFirst`,
       `Matrix.hasSchmidtRankLE_padFirstFactor`, `Matrix.cornerCompress`,
       `Matrix.cornerPad`, `Matrix.cornerExtendMap`, `Matrix.cornerExtendMap_apply`,
       `Matrix.isNPositiveMap_cornerExtendMap`,
       `Matrix.tensorMapId_padFirstFactor_submatrix`,
       `Matrix.tensorMapId_posSemidef_of_hasSchmidtRankLE''`,
       `Matrix.HasSchmidtNumberLE.tensorMapId_posSemidef''`,
       `Matrix.reductionCriterion_left_of_hasSchmidtNumberLE_general`,
       `Matrix.reductionCriterion_right_of_hasSchmidtNumberLE_general`.
   - Updated `blueprint/src/chapter/ch04_positive_not_cp_schmidt_number_and_entanglement.tex`
     and `docs/paper-gaps/wolf_reduction_criterion_schmidt_premise.tex`.

2. **Delete superseded `QICLean/Channel/FixedPoint/Algebra/WedderburnDecomp.lean`**:
   - Zero QICLean or TNLean importers; duplicated `StarSubalgebra.isSemisimpleRing`
     and `StarSubalgebra.exists_algEquiv_pi_matrix` (`Algebra/StarSubalgebra/Semisimple.lean`)
     and carried a stub `IsWedderburnBlockDecomp` superseded by
     `Algebra/StarSubalgebra/BlockForm.lean`, `FiniteCStarStructure.lean`, and
     `Channel/FixedPoint/Algebra/{BlockForm,FullRankFixedPointAlgebra}.lean`.
   - Retired declarations:
     - `Kraus.FixedPointAlgebra`, `Kraus.starSubalgebra_isSemisimpleRing`,
       `Kraus.fixedPointAlgebra_isSemisimpleRing`,
       `Kraus.fixedPointAlgebra_wedderburnArtin`,
       `Kraus.fixedPointsStarSubalgebra_exists_algEquiv_pi_matrix`,
       `Kraus.IsWedderburnBlockDecomp`, `Kraus.starSubalgebra_hasWedderburnBlockDecomp`,
       `Kraus.adjointFixedPoints_wedderburnDecomp`.
   - Removed the duplicate blueprint entries in
     `blueprint/src/chapter/ch09_channel_asymptotics_wedderburn_ii.tex` (referencing
     the canonical `thm:starSubalgebra_wedderburnArtin`) and removed the deleted
     strict-check-failing entry from `docs/library_layers_inventory.md`.

3. **Retire `Matrix.nonnegSpectralProj` onto `Matrix.spectralProjectionGE _ 0`**:
   - In `QICLean/Spectral/Projection/TwoForms.lean`, replaced the duplicate
     `Matrix.nonnegSpectralProj` (definitionally identical to
     `Matrix.spectralProjectionGE D 0` in `ShiftedDensityTruncation.lean`) and its
     five duplicate wrapper lemmas (`Matrix.isStarProjection_nonnegSpectralProj`,
     `Matrix.nonnegSpectralProj_isHermitian`, `Matrix.nonnegSpectralProj_mul_self`,
     `Matrix.nonnegSpectralProj_commute_self`,
     `Matrix.nonnegSpectralProj_commute_of_commute`) with direct calls to
     `Matrix.spectralProjectionGE` and
     `Matrix.IsHermitian.isStarProjection_spectralProjectionGE`, and renamed the
     remaining eight local helper lemmas (`nonnegSpectralProj_*` →
     `spectralProjectionGE_zero_*`) to match `spectralProjectionGE`.

No `@[deprecated]` aliases are retained because QICLean does not keep dead
compatibility wrappers and none of the retired declarations have any remaining
callers in QICLean or TNLean.
