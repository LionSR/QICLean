# Audit: Wave Q-P6a — Retire Positive-Definite Weyl/Resolvent Petz-Recovery Stepping Stones

Date: 2026-12-16  
Scope: Pure-QICLean SSOT cleanup (zero active TNLean module imports or declaration callers across `TNLean/TNLean/`).

The general support-domain Petz-recovery pipeline (`QICLean/Entropy/Relative/SupportIntegral.lean`, `SupportLeftRightQuadratic.lean`, `SupportSourceDefect.lean`, `SupportRelativeEntropyGap.lean`, `QICLean/Entropy/Recovery/WeylSupportRelativeEntropyEquality.lean`, and `WeylSupportPetzRecovery.lean`) strictly supersedes the earlier positive-definite finite-Weyl/resolvent stepping-stone route. Every retired declaration below was verified to have zero callers in `TNLean/TNLean/` and zero callers outside the retired route in `QICLean/QICLean/` (save the single `quantumRelativeEntropy_smul_posDef` call in `LiebTraceExponential.lean`, migrated to `quantumRelativeEntropy_smul_support`).

## 1. Retired Module & Trimmed Stepping-Stone Blocks

1. **Deleted `QICLean/Entropy/Recovery/WeylRelativeEntropyIntegral.lean` (`891 → 0` LOC, `-891`):**
   - Retired the positive-definite finite-Weyl relative-entropy gap and Petz-recovery stepping stones (`weightedWeylConjugate`, `weightedWeylAverage`, `weylSourceAResolventDefect`, `weylSourceBResolventDefect`, `weylRelativeEntropyGap`, `weightedWeylAverage_eq_partialTraceRight_kronecker`, `weylRelativeEntropyGap_eq_zero_of_partialTraceRight_eq`, `weyl_relativeEntropy_gap_integral`, `weylSourceAResolventDefect_continuousOn`, `weylSourceBResolventDefect_continuousOn`, `weylSourceAResolventDefect_nonneg`, `weylSourceBResolventDefect_nonneg`, `weylRelativeEntropyGapIntegrand_integrableOn`, `weylRelativeEntropyGapIntegrand_continuousOn`, `weylRelativeEntropyGapIntegrand_nonneg`, `weyl_sourceB_defect_eq_zero_of_gap_eq_zero`, `weyl_resolvent_eq_of_relativeEntropy_gap_eq_zero`, `weyl_resolvent_eq_of_partialTraceRight_eq`, `weyl_sqrt_ratio_eq_of_partialTraceRight_eq`, `weyl_identity_sandwich_of_partialTraceRight_eq`, `partialTraceRightPetzMap_eq_of_relativeEntropy_eq_posDef`).
   - Strictly superseded by `QICLean/Entropy/Recovery/WeylSupportRelativeEntropyEquality.lean` and `QICLean/Entropy/Recovery/WeylSupportPetzRecovery.lean`.

2. **Trimmed `QICLean/Entropy/Recovery/PetzEqualityPrerequisites.lean` (`921 → 389` LOC, `-532`):**
   - Retired the positive-definite fixed-`t` resolvent defect helpers and public theorems `Matrix.weyl_resolvent_defect_identity`, `Matrix.weyl_sourceA_resolvent_defect_identity`, and `Matrix.weyl_resolvent_eq_of_defect_eq_zero` (sole caller: deleted `WeylRelativeEntropyIntegral.lean`; superseded by `QICLean/Entropy/Relative/SupportSourceDefect.lean`).
   - Dropped now-unused imports (`QICLean.Analysis.Order.SuperoperatorResolvent`, `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic`, `Mathlib.Basic.Complex.BigOperators`, `Mathlib.LinearAlgebra.Matrix.Vec`).
   - Retained all 8 live support-domain declarations used by `WeylSupportRelativeEntropyEquality.lean` and `WeylSupportPetzRecovery.lean`.

3. **Trimmed `QICLean/Entropy/Relative/ResolventIntegral.lean` (`999 → 267` LOC, `-732`):**
   - Retained the live shared core (`Matrix.relativeEntropyScalar`, `Matrix.relativeEntropyScalar_integrableOn`, `Matrix.integral_relativeEntropyScalar`, `Matrix.leftRight_mulVec_vec_transpose`, `Matrix.quantumRelativeEntropy_spectral`), replacing `.1`/`.2` projections on the scalar pair with `.left`/`.right`.
   - Retired the positive-definite resolvent quadratic/integrand/integral stepping-stone block (`sourceAResolventQuadratic`, `sourceBResolventQuadratic`, `sourceA_resolvent_quadratic_spectral`, `sourceB_resolvent_quadratic_spectral`, `sourceAResolventQuadratic_continuousOn`, `sourceBResolventQuadratic_continuousOn`, `quantumRelativeEntropy_posDef_spectral`, `quantumRelativeEntropy_smul_posDef`, `relativeEntropyResolventIntegrand`, `relativeEntropyResolventIntegrand_integrableOn`, `relativeEntropyResolventIntegrand_continuousOn`, `quantumRelativeEntropy_resolvent_integral`, plus private spectral helpers).
   - Dropped unused `QICLean.Analysis.Order.SuperoperatorResolvent` import.

4. **Migrated `QICLean/Entropy/Relative/LiebTraceExponential.lean` (`213 → 217` LOC):**
   - Replaced the single external call to `Matrix.quantumRelativeEntropy_smul_posDef` with `Matrix.quantumRelativeEntropy_smul_support` (swapping `import QICLean.Entropy.Relative.ResolventIntegral` for `import QICLean.Entropy.Relative.SupportIntegral`).
   - Cleaned up `.1`/`.2` numeric projections to `.left`/`.right`.

5. **Aggregators & Blueprint:**
   - Regenerated `QICLean/Entropy/Recovery.lean` via `python3 scripts/generate_import_aggregators.py` (dropping `WeylRelativeEntropyIntegral`).
   - Removed the 8 retired positive-definite stepping-stone blueprint entries from `blueprint/src/chapter/ch12_entropy_tripartite_and_ssa_i.tex` and `ch12_entropy_tripartite_and_ssa_ii.tex` (replacing `thm:relative_entropy_resolvent_integral` with `lem:left_right_transposed_vectorization` for the retained `Matrix.leftRight_mulVec_vec_transpose`), formatted both modified chapters with `latexindent -l blueprint/latexindent.yaml`, and verified zero dangling `\uses`/`\ref` labels.

## 2. Verification Summary

- **Cross-repo safety:** `rg` over `TNLean/TNLean/` confirmed `0` references to any retired module or declaration.
- **Strict compilation (`-DwarningAsError=true`):** Compiled all 19 affected modules, direct/transitive callers (`SupportIntegral`, `SupportLeftRightQuadratic`, `SupportRelativeModular`, `SupportLeftRightRelativeModular`, `SupportSourceDefect`, `SupportRelativeEntropyGap`, `WeylSupportRelativeEntropyEquality`, `WeylSupportPetzRecovery`, `SSAEqualityPetzRecovery`, `MatrixCumulantSubadditivity`), and aggregators (`Entropy.Relative`, `Entropy.Recovery`, `Entropy`, `Probability.Concentration`, `Probability`, `QICLean`) in an isolated overlay with `0` errors and `0` warnings (all individual modules `1.6s–2.9s`; root `QICLean` `15.6s`).
- **Policy & blueprint checks:** All checks pass (`generate_import_aggregators.py --check`, `check_small_lean_modules.py --base-revision origin/main`, `check_oversized_lean_files.py`, `check_import_layers.py --base-revision origin/main`, `check_pass_through_declarations.py --base-revision origin/main`, `check_numbered_lean_files.py --base-ref origin/main`, `texra-blueprint paper-gaps check`, `check_reader_facing_prose.py --diff-base origin/main --ci`, `chktex`, `latexindent -k`, and `blueprint_lean_sync.py --ci --report-duplicate-tags` at `15878 / 15878 = 100.0%`).
