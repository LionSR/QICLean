# Audit: Wave Q-C5a — Circuit-Compile Deduplication, Helper Retirements, and Small-Module Merges

Date: 2026-12-15

## Summary

This wave removes duplicated private and local helper families across `Circuit/Compile/`, `Analysis/`, `Channel/`, `Entropy/`, `ManyBody/`, `Algebra/`, and `Probability/`, retires the one-line unital-map wrapper `KadisonSchwarz.IsUnitalMap`, and folds three small single-purpose modules into their direct siblings. No `@[deprecated]` aliases are retained (QICLean does not promise a stable public Lean API).

## Retired Public Declarations and Relocated Modules

| Old declaration / module | Canonical replacement / location | Reason |
| --- | --- | --- |
| `KadisonSchwarz.IsUnitalMap` (`QICLean/Channel/Schwarz/TwoPositive.lean`) | Direct equation `E 1 = 1` (blueprint `ch04_positive_not_cp_two_positive_schmidt_and_choi.tex`) | One-line duplicate predicate wrapping `E 1 = 1` with only one downstream caller (`DirectSumKraus.lean`). |
| `Entropy.ConditionalSkew.norm_toLp_mulVec_of_unitary` (`QICLean/Entropy/Conditional/SkewPhase.lean`) | `Matrix.norm_toLp_mulVec_of_isometry` (`QICLean/Analysis/Isometry/IsometricDomainExtension.lean`) | Exact specialization of the rectangular isometry norm-preservation lemma. |
| `TNLean.hermitianPart`, `hermitianPart_isHermitian`, `hermitianPart_eq_self_of_isHermitian`, `hermitianPart_add`, `hermitianPart_smul`, `hermitianPart_sub` (`QICLean/Analysis/FixedPoint/DensityRetract.lean`) | Mathlib `(selfAdjointPart ℝ A : Matrix (Fin D) (Fin D) ℂ)` | Redundant local copy of Mathlib's `selfAdjointPart` on complex matrices. |
| `QICLean.Channel.Schwarz.PositiveOnAbelian.Internal.toEuclideanLin_mul` (`QICLean/Channel/Schwarz/PositiveOnAbelian/Basic.lean`) | `Matrix.toEuclideanLin_mul` | Duplicate of Mathlib's `Matrix.toEuclideanLin_mul`. |
| `QICLean.Algebra.Polynomial.CommutingPolynomialGaps` (module deleted) | Merged into `QICLean.Algebra.Polynomial.OrderedPolynomialGaps` | Small sibling module; also deletes three duplicated `gapCoeff_*` helper lemmas (`Algebra` ceiling `14 → 13`). |
| `QICLean.Circuit.Core.Substitute` (module deleted) | Merged into `QICLean.Circuit.Core.Map` | Small single-theorem module (`Circuit/Core` ceiling `1 → 0`). |
| `QICLean.Probability.Gaussian.SchmidtSource` (module deleted) | Merged into `QICLean.Probability.Gaussian.ProductSourceTransport` | Small single-theorem module (`Probability` ceiling `1 → 0`). |

## Promoted Shared Helpers (Deduplicating Private Copies)

- `UnblockPort.cost_inrCell`, `UnblockPort.dataWire_ne_zero`, `UnblockPort.scratchWire_ne_zero`, `UnblockPort.dataWire_ne_scratchWire`, `UnblockPort.dataWire_inj`, `UnblockPort.scratchWire_inj`, `UnblockPort.pairwiseDisjoint_inr`, `UnblockPort.flipFin`, `UnblockPort.finRotate_blockSite_of_lt`, `UnblockPort.Anchored`, and `UnblockPort.gateCount_ofLayer`: deduplicated across `Port.lean`, `BlockedGateCompile.lean`, `UnblockPortRouting.lean`, and `UnblockPort.lean`.
- `QuantumCircuit.Circuit.map_ofLayer_single` (`QICLean/Circuit/Core/Parallel.lean`): replaces private copies in `BlockedGateCompile.lean` and `UnblockPortGate.lean`.
- `ManyBody.cutRank_single_le_one` (`QICLean/ManyBody/Sites/CutMatrix.lean`) and `portEncodedPure_eq` (`QICLean/Circuit/Compile/PortDepthLowerBound.lean`): replace private copies in `PortDepthLowerBound.lean` and `QCccDepthLowerBound.lean`.
- `Matrix.norm_toLp_mulVec_of_isometry` and `Matrix.frobeniusEquivEuclidean`: replace private duplicates in `DilationOutput.lean`, `QCccDepthLowerBound.lean`, `PureInputIsometryDiscrimination.lean`, `WeightedSupertrace.lean`, and `FrobeniusHilbert.lean`.
- `TNLean.isClosed_setOf_nonneg_sum_eq_one` / `TNLean.isCompact_setOf_nonneg_sum_eq_one` (`QICLean/Analysis/Convexity/ConvexHullCompact.lean`): promoted for reuse in `YamagamiPositivity.lean` (removing `ConvexHullCompact.lean` from the `Analysis` small-module list, `Analysis` ceiling `-1`).
- `contraction_mul_conjTranspose_le_one` (`QICLean/Channel/Convexity/OperatorMonotoneJensen.lean`) and `Matrix.excitation_reindex` (`QICLean/ManyBody/Replica/Configuration/GoodPairMarginal.lean`): promoted to eliminate duplicate private copies in `OperatorConvexIntegral.lean` and `GoodConfigurationMergeMoment.lean`.
