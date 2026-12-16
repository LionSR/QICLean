# Audit: Wave Q-P6bcde — Standalone SSOT Retirement and `Factor` Deduplication

Date: 2026-12-16  
Scope: Pure-QICLean Single Source of Truth cleanup combining Waves `Q-P6b`, `Q-P6c`, `Q-P6d`, and `Q-P6e` with **zero active TNLean breakage** (zero deleted TNLean imports or declarations; all 9 public declarations originally exposed through `QICLean.Algebra.StarSubalgebra.Factor` preserved under their exact qualified names, namespaces, universe variables, binders, and types).

## 1. Summary of Changes

### A. Wave Q-P6b — Retire `Channel/Peripheral/Cycles/` Placeholder Scaffolding (`-499` Lean LOC, `-83` blueprint LOC)

- Deleted `QICLean/Channel/Peripheral/Cycles/Cycles.lean` (167 LOC) and `QICLean/Channel/Peripheral/Cycles/MultiCycleDecomposition.lean` (332 LOC). Both were early Wolf Theorem 6.16 placeholder structures (`CycleStructure`, `MultiCycleDecomposition`) with zero QICLean callers and zero TNLean callers, superseded by the complete density-block proof `IsPositiveMap.exists_wolfTheorem616` in `QICLean/Channel/Peripheral/Cycles/DensityBlockSchwarz.lean`.
- Regenerated `QICLean/Channel/Peripheral/Cycles.lean` via `scripts/generate_import_aggregators.py`.
- Removed the trailing 5-node placeholder block (`def:cycle_structure`, `def:multi_cycle_decomposition`, `thm:multi_cycle_preserves_corner_pow_period`, `thm:multi_cycle_preserves_corner_pow_of_dvd`, `def:multi_cycle_to_cycle_structure`) from `blueprint/src/chapter/ch09_channel_asymptotics_fixed_point_structure_and_cycles.tex` and formatted the chapter against `blueprint/latexindent.yaml`.

### B. Wave Q-P6c — Retire `Analysis/Logarithm/LogCompression.lean` (`-417` LOC)

- Deleted `QICLean/Analysis/Logarithm/LogCompression.lean` (417 LOC), an unused `openai/math` engine with zero TNLean callers and zero blueprint tags, after migrating all five QICLean importers:
  - `QICLean/Entropy/Conditional/UnitaryCovariance.lean`: replaced `import QICLean.Analysis.Logarithm.LogCompression` with `import QICLean.Algebra.Matrix.KroneckerEmbed` and migrated `tensorLeftHom` / `tensorRightHom` to the canonical SSOT `Matrix.leftKroneckerEmbed` / `Matrix.rightKroneckerEmbed`.
  - `QICLean/Entropy/Conditional/MovementEstimate.lean`: replaced `tensorRightHom` with `Matrix.rightKroneckerEmbed`.
  - `QICLean/Entropy/Conditional/RelativeLogMoments.lean`: replaced `ConditionalMovement.QuantumSSA.tensorRightHom` with `Matrix.rightKroneckerEmbed` (and `Matrix.rightKroneckerEmbed_apply`).
  - `QICLean/Analysis/Isometry/IsometricCompression.lean`: removed `import QICLean.Analysis.Logarithm.LogCompression` and replaced the single call to `ConditionalMovement.QuantumSSA.isometry_mulVec_injective Z hZ` with an inline `Function.LeftInverse.injective` proof.
  - `QICLean/Spectral/Projection/ShiftedDensityTruncation.lean`: replaced `import QICLean.Analysis.Logarithm.LogCompression` with a direct `import QICLean.Analysis.FunctionalCalculus.CfcConjugation` (for `ConditionalMovement.QuantumSSA.cfc_intertwine`).
- Regenerated `QICLean/Analysis/Logarithm.lean`.

### C. Wave Q-P6d — Deduplicate `Algebra/StarSubalgebra/Factor.lean` onto `FiniteCStarStructure.lean` (`437 → 140` LOC, `-252` net LOC)

- Moved the concrete matrix helpers `Matrix.innerAlgEquiv`, `Matrix.innerAlgEquiv_apply`, and `Matrix.conjTranspose_vecMulVec_mul_mul_vecMulVec` (plus `import Mathlib.Analysis.Complex.Polynomial.Basic` for `IsAlgClosed ℂ`) from `QICLean/Algebra/StarSubalgebra/Factor.lean` into `QICLean/Algebra/StarSubalgebra/FiniteCStarStructure.lean` (`838 → 883` LOC, well below the 1,000-line ceiling).
- Inverted the dependency so `Factor.lean` imports `FiniteCStarStructure.lean` and derives the concrete `StarSubalgebra ℂ (Matrix n n ℂ)` results directly from the abstract finite-dimensional proper ⋆-algebra theorems `StarAlgebra.exists_starAlgEquiv_of_algEquiv_matrix` and `StarAlgebra.exists_starAlgEquiv_matrix_of_isCentral` via a private `IsProperStar ↥S` instance.
- Kept `Factor.lean` at **6 public non-pass-through declarations** (`Matrix.star_dotProduct_conjTranspose_mulVec`, `StarSubalgebra.exists_starAlgEquiv_of_algEquiv_matrix`, `StarSubalgebra.exists_starAlgEquiv_matrix_of_isCentral`, `StarSubalgebra.isSimpleRing_of_isCentral`, `StarSubalgebra.finrank_eq_mul_self_of_starAlgEquiv_matrix`, `StarSubalgebra.exists_starAlgEquiv_matrix_and_finrank_of_isCentral`), creating zero new small modules and zero pass-through declarations.
- Verified character-for-character equality of `#check @...` signatures for all 9 declarations exported through `QICLean.Algebra.StarSubalgebra.Factor` before and after the refactor.

### D. Wave Q-P6e — Retire `Analysis/TensorProduct/TensorProductRegrouping.lean` (`-218` LOC)

- Deleted `QICLean/Analysis/TensorProduct/TensorProductRegrouping.lean` (218 LOC), which had zero QICLean callers, zero TNLean callers, and zero blueprint tags.
- Regenerated `QICLean/Analysis/TensorProduct.lean`.

## 2. Cross-Repo TNLean Compatibility Check

Checked every modified and deleted module and symbol across `/Users/siruilu/Local/agentFormalization/TNLean/TNLean/`:
- `QICLean.Channel.Peripheral.Cycles.{Cycles,MultiCycleDecomposition}`, `QICLean.Analysis.Logarithm.LogCompression`, and `QICLean.Analysis.TensorProduct.TensorProductRegrouping`: **0** TNLean imports and **0** TNLean symbol callers.
- `QICLean.Algebra.StarSubalgebra.Factor`: sole TNLean importer `TNLean/QCA/SupportAlgebra/SiteChainSupportAlgebra.lean` calls `StarSubalgebra.exists_starAlgEquiv_matrix_of_isCentral` (and TNLean's blueprint tags `StarSubalgebra.exists_starAlgEquiv_matrix_and_finrank_of_isCentral`); all 9 exported declarations retain exact qualified names, module reachability, and signatures.
- `QICLean.Analysis.Isometry.IsometricCompression`: sole TNLean importer `TNLean/MPS/ParentHamiltonian/ParentInteraction/PhysicalEmbedding.lean` uses only `LinearIsometry.starProjection_map_eq_comp_adjoint` (unchanged).

## 3. Verification Summary

- **Isolated symlink-overlay compilation**: compiled all `65/65` modules in topological order (all 7 modified modules + 5 regenerated/enclosing aggregators under strict `-DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true -Dweak.linter.mathlibStandardSet=true -DmaxSynthPendingDepth=3 -DwarningAsError=true`, plus all 53 direct/intermediate callers) — **0 errors**, **0 warnings** on strict targets, max compile time **7.43s** (`UnitaryCovariance.lean`).
- **Blueprint & policy checks**:
  - `generate_import_aggregators.py --check` (203 generated files covering 2,146 production modules)
  - `check_small_lean_modules.py --root . --base-ref origin/main` (17 small modules in 5 directories; 0 new)
  - `check_oversized_lean_files.py --root . --import-only-aggregator QICLean.lean` (0 > 1,000 lines)
  - `check_import_layers.py --base-ref origin/main` (0 violations)
  - `check_pass_through_declarations.py --base-ref origin/main` (0 pass-throughs)
  - `check_numbered_lean_files.py --root . --base-ref origin/main` (0 violations)
  - `check_reader_facing_prose.py --root . --diff-base origin/main --ci` (0 violations)
  - `texra-blueprint paper-gaps check` (134/134 slugs resolve)
  - `latexindent -k -s -l blueprint/latexindent.yaml` and `chktex` on modified blueprint chapter (0 warnings/errors)
  - `blueprint_lean_sync.py --root . --ci --report-duplicate-tags` (`15,908 / 15,908`, 100.0%, 0 duplicates)
  - `blueprint_lean_sync.py --root . --warn-missing-blueprint --diff-base origin/main` (0 missing)
  - Unit tests: `test_architecture_policies.py` (55/55), `test_lean_file_policies.py` (25/25), `test_generate_import_aggregators.py` (9/9), `test_blueprint_lean_sync.py` (15/15).
