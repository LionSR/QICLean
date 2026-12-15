# Audit: Wave Q-C2 — FixedPoint Corner Block Form, Kadison–Schwarz Kraus Duplicates, and Dead Compatibility Wrappers

Date: 2026-12-15  
Scope: Pure-QICLean Single Source of Truth cleanup (zero TNLean symbol callers or direct importers broken).

Per `CLAUDE.md` and `docs/project_conventions.md`, QICLean does not retain dead declarations solely as `@[deprecated]` compatibility aliases; every retired declaration below is superseded by a strictly more general or already-canonical declaration.

## 1. FixedPoint Corner & Algebra Block Forms (Deleted 3 Modules)

1. **`QICLean/Channel/FixedPoint/Weighted/AbstractCornerFixedPoints.lean` (added):**
   - Added `IsPositiveMap.stationaryCornerAdjointFixedPoints_blockDiagonal_iff`: proves the support-sector block form (Wolf Corollary 6.6 + Equation (1.39)) for any positive trace-preserving map whose trace-pairing adjoint satisfies `IsSchwarzMap`, removing the Kraus/CP restriction.
2. **`QICLean/Channel/FixedPoint/Weighted/CornerBlockForm.lean` (deleted):**
   - Retired `Kraus.cornerFixedPoints_blockDiagonal_iff` (superseded by `IsPositiveMap.stationaryCornerAdjointFixedPoints_blockDiagonal_iff`).
3. **`QICLean/Channel/FixedPoint/Weighted/CornerFixedPoints.lean` (deleted):**
   - Retired `Kraus.stationaryProj_lowerZero`, `Kraus.cornerCompressionKraus`, `Kraus.cornerCompressionKraus_supported`, `Kraus.cornerCompressionKraus_isTP`, `Kraus.map_cornerCompressionKraus_eq`, `Kraus.adjointMap_cornerCompressionKraus_eq`, and `Kraus.map_compressed_fixedPoint` (sole remaining caller was `CornerBlockForm.lean`).
4. **`QICLean/Channel/FixedPoint/Algebra/BlockForm.lean` (deleted):**
   - Retired `Kraus.adjointFixedPoints_blockDiagonal_iff` and `Kraus.fixedPoints_blockDiagonal_iff` (superseded by `SchwarzMap.exists_unitary_conj_blockDiagonal_iff_fixedPoint_of_isUnit` in `FullRankFixedPointAlgebra.lean` and `StarSubalgebra.exists_unitary_conj_blockDiagonal_iff`).

## 2. `Fin D` `KadisonSchwarz` Kraus Duplicates (Deleted 2 Modules, Trimmed 2 Modules)

1. **`QICLean/Channel/Schwarz/MultiplicativeDomainPowers.lean` (deleted):**
   - Retired `KadisonSchwarz.multiplicative_domain_right`, `KadisonSchwarz.map_pow_of_ks_equality`, and `KadisonSchwarz.map_pow_of_peripheral_eigenvector` (superseded by `SchwarzMap.mem_rightMultiplicativeDomain_iff` and `SchwarzMap.map_powers_of_peripheral_unitary`).
2. **`QICLean/Channel/Schwarz/MultiplicativeDomain.lean` (deleted):**
   - Retired `KadisonSchwarz.ks_equality_of_peripheral_eigenvector`, `KadisonSchwarz.ks_gap_eq_sum_squares`, and `KadisonSchwarz.multiplicative_domain_left` (superseded by `Kraus.ks_equality_of_peripheral_eigenvector_of_fixedPoint`, `Kraus.ks_gap_eq_sum_squares`, and `SchwarzMap.mem_leftMultiplicativeDomain_iff`).
   - Moved `KadisonSchwarz.kraus_commute_of_ks_equality` into `QICLean/Channel/Schwarz/KadisonSchwarz.lean` (retained for downstream TNLean callers).
3. **`QICLean/Channel/Schwarz/KadisonSchwarz.lean` (trimmed):**
   - Retired `KadisonSchwarz.kadison_schwarz`, `KadisonSchwarz.kadison_schwarz_adjoint`, and `KadisonSchwarz.hilbertSchmidt_contraction` (superseded by polymorphic `Kraus.kadison_schwarz` in `QICLean/Channel/Schwarz/Basic.lean`).
   - Retained `KadisonSchwarz.mapLM_isSchwarzMap` and `KadisonSchwarz.kraus_commute_of_ks_equality` (called by TNLean).
4. **`QICLean/Channel/Schwarz/TwoPositive.lean` (trimmed):**
   - Retired `kadison_schwarz_from_2positive` (0 callers; superseded by `Kraus.kadison_schwarz` and `kadison_schwarz_2positive`).

## 3. Dead Compatibility Wrappers & Small-Module Merge (Deleted 1 Module, Trimmed 4 Modules)

1. **`QICLean/Channel/Peripheral/Irreducible/PeripheralUnitary.lean` (trimmed):**
   - Retired `Kraus.exists_peripheral_unitary_of_irreducible_schwarz`, `Kraus.map_powers_of_peripheral_unitary`, and `Kraus.exists_normalized_peripheral_unitary_of_irreducible_schwarz` (unused-weight wrappers delegating to `SchwarzMap.exists_peripheral_unitary`, `SchwarzMap.map_powers_of_peripheral_unitary`, and `SchwarzMap.exists_normalized_peripheral_unitary`).
   - Retained `Kraus.fixed_eq_scalar_of_irreducible_unital` and `Kraus.exists_cyclic_decomposition_of_irreducible_schwarz` (called by TNLean).
2. **`QICLean/Channel/Entanglement/PositiveMapDetection.lean` (trimmed):**
   - Retired `ChoiJamiolkowski.exists_choiMatrix_eq` (0 callers; superseded by `ChoiRectangular.choiMatrix_mapOfChoiMatrix`).
3. **`QICLean/Channel/Schmidt/FilterConjugation.lean` & `QICLean/Entropy/Surprisal/FilterEnergy.lean` (trimmed):**
   - Retired the coarse compatibility wrappers `Entropy.abs_re_inner_sub_inner_conj_le` and `Entropy.abs_re_inner_sub_conj_le_of_common_basis` (0 callers; superseded by `*_sharp`).
4. **`QICLean/Channel/Dilation/KrausFamilyTraceNorm.lean` (merged into `Stinespring.lean` and deleted):**
   - Moved `KrausFamily.IsTP.traceNorm_map_le` unchanged into `QICLean/Channel/Dilation/Stinespring.lean`, lowering the `Channel` small-module ceiling (`17 → 16`).
