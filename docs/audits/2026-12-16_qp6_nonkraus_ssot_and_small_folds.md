# Audit: Wave Q-P6-NonKraus — Unify `IdempotentTracePerturbation` and Fold 10 Non-Kraus Small Modules

Date: 2026-12-16  
Scope: `Algebra/`, `Analysis/`, and `Channel/` (`Q-P6f` + the 10 non-Kraus small-module folds of `Q-P6i`). Zero blueprint changes required (`100%` of public declaration names and exact signatures preserved across all 128 declarations in the 8 destination modules).

## 1. Retired Modules and Destinations (11 Files Retired)

### Part A: `Q-P6f` — Unify Ordered & Constant-Factor Idempotent Trace Perturbation

1. **Retired `QICLean/Analysis/Norm/OrderedIdempotentTracePerturbation.lean` (`476 → 0` LOC) into `QICLean/Analysis/Norm/IdempotentTracePerturbation.lean` (`461 → 710` LOC; net `−227` LOC across the pair):**
   - Consolidated the ordered-product block-norm engine (`perturbedProduct`, `complementProduct`, `norm_self_mul_product_le`, `norm_one_sub_mul_product_le`, `norm_trace_product_add_sub_le`, `norm_trace_prod_add_sub_le_of_le`, `exists_norm_trace_prod_sub_one_le_sq`) into `QICLean/Analysis/Norm/IdempotentTracePerturbation.lean`.
   - Re-derived all constant-factor `(e + Z)^M` / `T^M` theorems (`norm_mul_pow_le`, `norm_self_mul_add_pow_le`, `norm_one_sub_mul_add_pow_le`, `norm_trace_add_pow_sub_le`, `norm_trace_add_pow_sub_le_of_le`, `exists_norm_trace_pow_sub_one_le_sq`) as short corollaries of the ordered-product engine at the constant sequence `fun _ => Z` (with `C := max C₀ 1` for the real-`α` specialization).
   - Preserved all 11 public declarations and exact signatures (`IsIdempotentElem.mul_add_pow_succ_mul_self`, `mul_add_pow_succ_mul_one_sub`, `norm_mul_pow_le`, `norm_self_mul_add_pow_le`, `norm_one_sub_mul_add_pow_le`, `trace_eq_add`, `norm_trace_add_pow_sub_le`, `norm_trace_prod_add_sub_le_of_le`, `norm_trace_add_pow_sub_le_of_le`, `exists_norm_trace_prod_sub_one_le_sq`, `exists_norm_trace_pow_sub_one_le_sq`).

### Part B: `Q-P6i (Non-Kraus)` — Fold All 10 Remaining Non-Kraus Small Modules

| # | Retired Small Module (LOC) | Destination Module (Before → After LOC) | Preserved Public Declarations |
|---|---|---|---|
| 2 | `QICLean/Algebra/Combinatorics/NatSquarePlusOne.lean` (26L) | `QICLean/Algebra/Combinatorics/NatPolynomialBound.lean` (78 → 92L) | `Nat.mul_self_ne_add_one` |
| 3 | `QICLean/Algebra/Module/DirectSumBlockDiagonal.lean` (61L) | `QICLean/Algebra/Module/FinSpanOfFinrank.lean` (185 → 229L) | `LinearMap.toMatrix_ofEquivFun`, `exists_linearEquiv_blockDiagonal_of_isInternal` |
| 4 | `QICLean/Analysis/Norm/HermitianPartNorm.lean` (48L) | `QICLean/Analysis/Norm/MatrixOperatorSpace.lean` (382 → 519L) | `Matrix.norm_selfAdjointPart_le`, `Matrix.IsHermitian.norm_sub_selfAdjointPart_le` |
| 5 | `QICLean/Analysis/Norm/OperatorNormConvergence.lean` (103L) | `QICLean/Analysis/Norm/MatrixOperatorSpace.lean` (382 → 519L) | `ContinuousLinearMap.tendsto_of_tendsto_apply_of_finiteDimensional`, `ContinuousLinearMap.tendsto_trace_pow_of_tendsto_zero` |
| 6 | `QICLean/Analysis/Norm/SquaredTriangle.lean` (22L) | `QICLean/Analysis/Norm/ExpectationOverlap.lean` (148 → 157L) | `norm_sub_sq_le_two_mul_add` |
| 7 | `QICLean/Analysis/Norm/WeightedSupertrace.lean` (428L) | `QICLean/Analysis/Norm/FrobeniusHilbert.lean` (449 → 864L) | `Matrix.norm_trace_comp_two_sided_mul_le_weighted` |
| 8 | `QICLean/Analysis/Topology/CompactUniformBounds.lean` (108L) | `QICLean/Analysis/Topology/MatrixRankClosed.lean` (136 → 331L) | `IsCompact.exists_uniform_pos_nat_bounds`, `Filter.eventually_forall_le_of_tendsto_all_selections` |
| 9 | `QICLean/Analysis/Topology/ConvexWeightsCompactness.lean` (63L) | `QICLean/Analysis/Topology/MatrixRankClosed.lean` (136 → 331L) | `exists_convex_weights_subsequence`, `exists_convex_weights_of_approximate_evaluations` |
| 10 | `QICLean/Analysis/Topology/GramMatrixLI.lean` (82L) | `QICLean/Analysis/Topology/MatrixRankClosed.lean` (136 → 331L) | `Matrix.eventually_linearIndependent_of_gram_tendsto_nondegenerate`, `Matrix.eventually_linearIndependent_of_gram_tendsto_id` |
| 11 | `QICLean/Channel/Choi/MatrixSylvesterBound.lean` (195L) | `QICLean/Channel/Choi/OperatorNormFrobenius.lean` (187 → 355L) | `Matrix.norm_le_of_mul_add_mul_eq_mul` |

Notes on instance hygiene during folding:
- In `QICLean/Analysis/Norm/MatrixOperatorSpace.lean`, `HermitianPartNorm` (which uses `Matrix.Norms.L2Operator`) and `OperatorNormConvergence` are scoped in dedicated sections ahead of `MatrixOperatorSpaceSection` (`Matrix.Norms.Operator`), and the three `UniformSpace`-dependent instances on `TNLean.MatrixCLM n` (`instIsUniformAddGroupMatrixCLM`, `instContinuousSMulComplexMatrixCLM`, `instCompleteSpaceMatrixCLM`) explicitly pin `(instNormedRingMatrixCLM n).toSeminormedRing.toPseudoMetricSpace.toUniformSpace` so importing `Mathlib.Analysis.Matrix.Order` does not divert them to `ContinuousLinearMap.uniformSpace`.

## 2. Internal QICLean Updates, Aggregators & Ceilings

- **Internal QICLean imports updated (5 files):**
  - `QICLean/Spectral/Gap/EigenvalueGap.lean`: `CompactUniformBounds` → `MatrixRankClosed`
  - `QICLean/ManyBody/Hamiltonian/KernelGap.lean`: `CompactUniformBounds` → `MatrixRankClosed`
  - `QICLean/Channel/FixedPoint/MeanErgodic/MeanErgodicProjection.lean`: `OperatorNormConvergence` → `MatrixOperatorSpace` (plus strict cleanup of deprecated `Module.End.coe_pow`, `Module.End.pow_apply`, `Matrix.posSemidef_is_closed`)
  - `QICLean/Channel/FixedPoint/MeanErgodic/FixedPointProjection.lean`: `OperatorNormConvergence` → `MatrixOperatorSpace` (plus strict cleanup of deprecated `Module.End.mul_apply`, `FiniteDimensional.complete`)
  - `QICLean/Channel/Peripheral/Projection/CesaroRecurrence.lean`: `OperatorNormConvergence` → `MatrixOperatorSpace` (plus strict cleanup of deprecated `Module.End.mul_apply`, `Module.End.natCast_apply`, `Module.End.coe_pow`, `Matrix.posSemidef_is_closed`, and subtype numeric projections)
- **Aggregators regenerated (5 files):** `QICLean/Algebra/Combinatorics.lean`, `QICLean/Algebra/Module.lean`, `QICLean/Analysis/Norm.lean`, `QICLean/Analysis/Topology.lean`, `QICLean/Channel/Choi.lean`.
- **Small-module ceilings (`scripts/small_lean_module_ceilings.txt`):** dropped from `17 → 6`:
  - `Algebra`: `3 → 1`
  - `Analysis`: `8 → 0` (removed)
  - `Channel`: `1 → 0` (removed)
  - `Kraus`: `4` (unchanged)
  - `ManyBody/Hamiltonian`: `1` (unchanged)

## 3. Exact TNLean Companion Pin-Bump Import Mapping (15 Import Lines)

Because 100% of public declaration names and signatures are preserved, the companion TNLean pin-bump PR requires only the following 15 single-line import migrations (zero call-site changes):

| TNLean File | Old QICLean Import | New QICLean Import |
|---|---|---|
| `TNLean/MPS/Preparation/Normal/BlockApproximationError.lean` | `QICLean.Analysis.Norm.OrderedIdempotentTracePerturbation` | `QICLean.Analysis.Norm.IdempotentTracePerturbation` |
| `TNLean/MPS/Examples/Fibonacci/FibonacciAnomaly.lean` | `QICLean.Algebra.Combinatorics.NatSquarePlusOne` | `QICLean.Algebra.Combinatorics.NatPolynomialBound` |
| `TNLean/MPS/FundamentalTheorem/Compression/Splitting.lean` | `QICLean.Algebra.Module.DirectSumBlockDiagonal` | `QICLean.Algebra.Module.FinSpanOfFinrank` |
| `TNLean/PEPS/Injectivity/Multiplicity/SemiRegularBondIsometry.lean` | `QICLean.Algebra.Module.DirectSumBlockDiagonal` | `QICLean.Algebra.Module.FinSpanOfFinrank` |
| `TNLean/MPS/Operator/Periodic/TraceChainHermitian.lean` | `QICLean.Analysis.Norm.HermitianPartNorm` | `QICLean.Analysis.Norm.MatrixOperatorSpace` |
| `TNLean/MPS/Transfer/Spectrum/MPVOverlapTrace.lean` | `QICLean.Analysis.Norm.OperatorNormConvergence` | `QICLean.Analysis.Norm.MatrixOperatorSpace` |
| `TNLean/MPS/ParentHamiltonian/Uncle/UncleTrialTransferNorm.lean` | `QICLean.Analysis.Norm.OperatorNormConvergence` | `QICLean.Analysis.Norm.MatrixOperatorSpace` |
| `TNLean/MPS/ParentHamiltonian/LocalExpectation/MixedObservableInsertion.lean` | `QICLean.Analysis.Norm.OperatorNormConvergence` | `QICLean.Analysis.Norm.MatrixOperatorSpace` |
| `TNLean/MPS/AreaLaw/ChebyshevAGSP/ClippedFilter.lean` | `QICLean.Analysis.Norm.SquaredTriangle` | `QICLean.Analysis.Norm.ExpectationOverlap` |
| `TNLean/MPS/ParentHamiltonian/ProjectorDefect/FNWBoundaryEstimate.lean` | `QICLean.Analysis.Norm.WeightedSupertrace` | `QICLean.Analysis.Norm.FrobeniusHilbert` |
| `TNLean/MPS/ParentHamiltonian/Blocking/ResidueCoverGapCriterion.lean` | `QICLean.Analysis.Topology.CompactUniformBounds` | `QICLean.Analysis.Topology.MatrixRankClosed` |
| `TNLean/MPS/ParentHamiltonian/QuasiLocalState/MultiblockQuasiLocalSupport.lean` | `QICLean.Analysis.Topology.ConvexWeightsCompactness` | `QICLean.Analysis.Topology.MatrixRankClosed` |
| `TNLean/MPS/CanonicalForm/BNT/Basic.lean` | `QICLean.Analysis.Topology.GramMatrixLI` | `QICLean.Analysis.Topology.MatrixRankClosed` |
| `TNLean/MPS/CanonicalForm/Periodic/CyclicSectors/PeriodicSectorDecomposition.lean` | `QICLean.Analysis.Topology.GramMatrixLI` | `QICLean.Analysis.Topology.MatrixRankClosed` |
| `TNLean/MPS/Preparation/BlockSum/RelativePositivePart.lean` | `QICLean.Channel.Choi.MatrixSylvesterBound` | `QICLean.Channel.Choi.OperatorNormFrobenius` |

## 4. Verification Summary

- **Strict compilation (`-DwarningAsError=true -Dlinter.mathlibStandardSet=true`) in isolated overlay:** All 18 modified modules (`1.60s–9.01s`, all `< 30s`), all 32 direct QICLean importers, and all 40 bridge modules (`90 / 90` total) compiled with `0` errors and `0` warnings.
- **Exact public declaration preservation:** Automated elaboration comparison verified `128 / 128` public declarations across the 8 destination modules match the pre-fold union with `0` missing, `0` extra, and `0` type diffs.
- **File & style budgets:** All modified files `≤ 864L` (`≤ 950L` and `≤ 1,000L`), every declaration `≤ 130L` (`≤ 200L`), `0` lines `> 100` chars, `0` trailing whitespace, `0` `sorry`/`axiom`, `0` disallowed numeric projections.
- **Policy & blueprint checks:** All checks pass (`generate_import_aggregators.py --check`, `check_small_lean_modules.py --base-ref origin/main`, `check_oversized_lean_files.py`, `check_import_layers.py --base-ref origin/main`, `check_pass_through_declarations.py --base-ref origin/main`, `check_numbered_lean_files.py --base-ref origin/main`, `check_reader_facing_prose.py --diff-base origin/main --ci`, `blueprint_lean_sync.py --ci --report-duplicate-tags`, and `blueprint_lean_sync.py --warn-missing-blueprint --diff-base origin/main`).
