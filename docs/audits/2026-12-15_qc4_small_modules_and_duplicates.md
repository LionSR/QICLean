# Audit: Wave Q-C4 — Zero-TNLean Small-Module Merges & Exact-Duplicate Retirements

Date: 2026-12-15  
Scope: Pure-QICLean Single Source of Truth cleanup (Tier-C Ranks #7 + #8, zero TNLean symbol callers or direct importers broken).

Per `CLAUDE.md` and `docs/project_conventions.md`, QICLean does not retain dead declarations solely as `@[deprecated]` compatibility aliases; every retired declaration below is superseded by a strictly more general or already-canonical declaration.

## 1. Eight Small-Module Merges (−8 Small-Module Ceilings Across 5 Directories)

Declaration names are preserved unchanged except for the retired duplicate `Matrix.vonNeumannEntropy_eq_re_trace_cfc`:

1. `QICLean/Kraus/TraceFactorGauge.lean` → merged into `QICLean/Channel/KrausMap/KrausGauge.lean` (`Kraus` ceiling `−1`).
2. `QICLean/Spectral/Projection/ProjectionIntertwiner.lean` → merged into `QICLean/Spectral/Projection/ShiftedDensityTruncation.lean` (`Spectral` ceiling `−1`).
3. `QICLean/Entropy/VonNeumann/EntropyContinuity.lean` → merged `Matrix.continuousOn_vonNeumannEntropy` into `QICLean/Entropy/VonNeumann/EntropySubadditivity.lean` (`Entropy` ceiling `−1`), retiring duplicate `Matrix.vonNeumannEntropy_eq_re_trace_cfc` onto `_root_.vonNeumannEntropy_eq_re_trace_cfc` (updating `ch13_replica_metrics.tex:957`).
4. `QICLean/Analysis/Order/HermitianTracePower.lean` → merged into `QICLean/Analysis/FunctionalCalculus/TraceCFC.lean` (`Analysis` ceiling `−1`).
5. `QICLean/Analysis/Topology/MatrixTracePowerContinuity.lean` → merged into `QICLean/Spectral/Perturbation/HermitianSpectrumPerturbation.lean` (`Analysis` ceiling `−1`).
6. `QICLean/Analysis/Real/EnergyWeightedPowerDecay.lean` → merged into `QICLean/Spectral/Filter/EnergyTruncation.lean` (`Analysis` ceiling `−1`).
7. `QICLean/Analysis/Calculus/DifferentiableInnerAction.lean` → merged into `QICLean/Analysis/Calculus/MatrixEntrywiseDeriv.lean` (`Analysis` ceiling `−1`).
8. `QICLean/ManyBody/Replica/Metric/CutoffNorm.lean` → merged into `QICLean/ManyBody/Replica/Metric/Similarity.lean` (`ManyBody/Replica` ceiling `−1`).

## 2. Exact-Duplicate Lemma Retirements

1. **`QICLean/Analysis/TraceNorm/KroneckerTraceNorm.lean`:** Retired `Matrix.sqrt_kronecker` onto `Matrix.PosSemidef.sqrt_kronecker` (`QICLean/Analysis/FunctionalCalculus/MatrixSqrt.lean`), updating `KroneckerTraceNorm.lean`, `TraceNormCoherence.lean`, and `ch12_entropy_trace_norm.tex`.
2. **`QICLean/Channel/TransferMatrix/SelfDual.lean`:** Retired `map_conjTranspose_of_kraus` and `IsCPMap.map_conjTranspose` (0 Lean callers; superseded by `Kraus.map_conjTranspose` and `IsPositiveMap.map_conjTranspose`), updating `ch03_channel_representations_self_dual.tex`.
3. **`QICLean/Channel/Entanglement/FiniteCopyDistillability.lean`:** Generalized `Matrix.partialTransposeLeft_product_sandwich` (`QICLean/Algebra/Kronecker/PartialTranspose.lean`) from `Fin` to arbitrary `[Fintype X] [Fintype Y]` and retired duplicate `QuantumInfo.partialTransposeLeft_product_sandwich`.
4. **`QICLean/Entropy/Conditional/ConditionalEntropy.lean`:** Retired duplicate `partialTraceLeft_real_smul` (already defined identically in `QICLean/Algebra/PartialTrace.lean`).
5. **`QICLean/Representation/TensorPower/MergeMoment.lean`:** Made local orthogonal-projection helper `re_trace_mul_nonneg` `private` and backed it by `Matrix.PosSemidef.re_trace_mul_nonneg` (`QICLean/Analysis/TraceNorm/JordanSupport.lean`).
