# Wave PR-L2a Audit Note: Rectangular `Matrix.traceNorm` Unification (`Matrix.rectangularTraceNorm` Retirement)

Date: 2026-12-15
Coordinated wave: **PR-L2a** (QICLean + Companion TNLean PR).

## Summary

`Matrix.traceNorm` (`QICLean/Analysis/Norm/SchattenNorm.lean`) previously specialized to square `Fin D × Fin D` matrices, while `Matrix.rectangularTraceNorm` (`QICLean/Analysis/TraceNorm/RectangularTraceNorm.lean`) defined the identical singular-value sum `(toEuclideanLin A).singularValues.sum fun _ s ↦ s` on arbitrary finite rectangular matrices `Matrix m n ℂ` (`rectangularTraceNorm_square` was `rfl`). This split duplicated 14 core trace-norm theorems, forced 26 bridge rewrites via `rectangularTraceNorm_square`, and split blueprint coverage across `ch12_entropy_trace_norm.tex`, `ch13_random_sources.tex`, `ch13_source_error.tex`, `ch12_spectral_tail.tex`, and `ch04_boundary_gluing.tex`.

In accordance with `docs/project_conventions.md` (no dead deprecated compatibility aliases), `Matrix.traceNorm` and its core algebraic, spectral, Jordan, duality, and trace-distance lemmas have been generalized directly to `{m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]` (or square `{n : Type*}` where `CFC.abs` / `unitaryGroup` requires square matrices), and `Matrix.rectangularTraceNorm` and its duplicate lemma family have been retired.

## Retired / Collapsed Declarations

| Removed declaration | Previous module | Canonical replacement |
|---|---|---|
| `Matrix.rectangularTraceNorm` | `QICLean/Analysis/TraceNorm/RectangularTraceNorm.lean` | `Matrix.traceNorm` (`QICLean/Analysis/Norm/SchattenNorm.lean`, generalized to `{m n}`) |
| `Matrix.rectangularTraceNorm_square` | `QICLean/Analysis/TraceNorm/RectangularTraceNorm.lean` | Eliminated (`rfl` identity once `Matrix.traceNorm` is rectangular) |
| `Matrix.rectangularTraceNorm_nonneg` | `QICLean/Analysis/TraceNorm/RectangularTraceNorm.lean` | `Matrix.traceNorm_nonneg` (`SchattenNorm.lean`, generalized to `{m n}`) |
| `Matrix.rectangularTraceNorm_eq_sum_fin` | `QICLean/Analysis/TraceNorm/RectangularTraceNorm.lean` | `Matrix.traceNorm_eq_sum_fin` (`SchattenNorm.lean`, generalized to `{m n}`) |
| `Matrix.rectangularTraceNorm_eq_sum_sqrt_eigenvalues` | `QICLean/Analysis/TraceNorm/RectangularTraceNorm.lean` | `Matrix.traceNorm_eq_sum_sqrt_eigenvalues` (`TraceNormAbs.lean`, generalized to `{m n}`) |
| `Matrix.rectangularTraceNorm_eq_re_trace_abs` | `QICLean/Analysis/TraceNorm/RectangularTraceNorm.lean` | `Matrix.traceNorm_eq_re_trace_abs` (`TraceNormAbs.lean`, generalized to `{n}`) |
| `Matrix.rectangularTraceNorm_zero` | `QICLean/Analysis/TraceNorm/RectangularTraceNormAlgebra.lean` | `Matrix.traceNorm_zero` (`SchattenNorm.lean`, generalized to `{m n}`) |
| `Matrix.rectangularTraceNorm_add_le` | `QICLean/Analysis/TraceNorm/RectangularTraceNormAlgebra.lean` | `Matrix.traceNorm_add_le` (`RectangularTraceNorm.lean`, generalized to `{m n}`) |
| `Matrix.rectangularTraceNorm_smul` | `QICLean/Analysis/TraceNorm/RectangularTraceNormAlgebra.lean` | `Matrix.traceNorm_smul` (`TraceNormAbs.lean`, generalized to `{m n}`) |
| `Matrix.rectangularTraceNorm_sum_le` | `QICLean/Analysis/TraceNorm/RectangularTraceNormAlgebra.lean` | `Matrix.traceNorm_sum_le` (`RectangularTraceNorm.lean`, `Finset` rectangular form) |
| `Matrix.rectangularTraceNorm_sum_smul_le` | `QICLean/Analysis/TraceNorm/RectangularTraceNormAlgebra.lean` | `Matrix.traceNorm_sum_smul_le` (`RectangularTraceNorm.lean`, `Finset` complex-scalar rectangular form) |
| `Matrix.rectangularTraceNorm_eq_zero_iff` | `QICLean/Analysis/TraceNorm/RectangularTraceNormAlgebra.lean` | `Matrix.traceNorm_eq_zero_iff` (`SchattenNorm.lean`, generalized to `{m n}`) |
| `Matrix.IsHermitian.rectangularTraceNorm_eq_re_trace_posPart_add_negPart` | `QICLean/Analysis/TraceNorm/RectangularTraceNormAlgebra.lean` | `Matrix.IsHermitian.traceNorm_eq_re_trace_posPart_add_negPart` (`JordanSupport.lean`, generalized to `{n}`) |
| `Matrix.traceDistance_eq_rectangularTraceNorm` | `QICLean/Spectral/Eigenvalue/TailTraceNorm.lean` | `Matrix.traceDistance_eq_traceNorm` (`TraceDistance.lean`, generalized to `{n}` without Hermiticity) |
| `Matrix.conjTranspose_mul_apply_self_eq_inner` | `QICLean/Analysis/TraceNorm/Variational.lean` | `Matrix.conjTranspose_mul_apply_self_eq_inner_rectangular` (`RectangularTraceNorm.lean`) |
| `Matrix.norm_trace_conjTranspose_mul_le` | `QICLean/Analysis/TraceNorm/Variational.lean` | `Matrix.norm_trace_conjTranspose_mul_rectangular_le` (`RectangularTraceNorm.lean`) |
| `Matrix.star_eigenvectorUnitary_conjTranspose_mul_self_mul` | `QICLean/Analysis/TraceNorm/Variational.lean` | Absorbed into `Matrix.norm_trace_conjTranspose_mul_le_traceNorm` (`RectangularTraceNorm.lean`) |
| `Matrix.rectangularTraceNorm_eq_re_trace_sqrt_gram` | `QICLean/Analysis/TraceNorm/KroneckerTraceNorm.lean` | Promoted to `Matrix.traceNorm_eq_re_trace_sqrt_gram` (`TraceNormAbs.lean`) |
| `Matrix.rectangularTraceNorm_sub_le_two_of_density` | `QICLean/Analysis/TraceNorm/RectangularTraceNormAlgebra.lean` | Renamed `Matrix.traceNorm_sub_le_two_of_posSemidef` (disambiguated from `TraceMemoryCoefficient.lean`'s `densityMatrices` lemma `Matrix.traceNorm_sub_le_two_of_density`) |
| All remaining 192 `*rectangularTraceNorm*` declarations | Across `QICLean/{Analysis,Channel,Circuit,Entropy,ManyBody,Probability}/` | Renamed uniformly `*rectangularTraceNorm*` → `*traceNorm*` |

## Blueprint Deduplications

- `ch12_entropy_trace_norm.tex`: generalized `def:trace_norm`, `thm:trace_norm_elementary`, `thm:trace_norm_abs` (dropped duplicate tag `Matrix.rectangularTraceNorm_eq_re_trace_abs`), `thm:trace_norm_homogeneous`, `thm:trace_norm_unitary_invariance`, `lem:trace_norm_sqrt_eigenvalues`, `lem:trace_norm_sqrt_matrix_eigenvalues`, `thm:trace_norm_frobenius_comparison`, `thm:trace_norm_variational`, `thm:trace_norm_duality_any_index`, `thm:trace_norm_triangle`, and `lem:trace_norm_jordan` to rectangular / general finite index sets.
- `ch13_random_sources.tex`: removed duplicate `\lean{Matrix.rectangularTraceNorm}`, `Matrix.rectangularTraceNorm_square`, and `Matrix.rectangularTraceNorm_eq_sum_sqrt_eigenvalues` from `thm:random_trace_duality`, referencing `def:trace_norm` and `lem:trace_norm_sqrt_matrix_eigenvalues`.
- `ch13_source_error.tex`: removed duplicate zero/triangle/homogeneity/definiteness tags from `thm:source_branch_sum`, referencing Chapter 12.
- `ch12_spectral_tail.tex`: removed duplicate `Matrix.traceDistance_eq_rectangularTraceNorm` from `thm:spectral_tail_stability`.
- `ch04_boundary_gluing.tex`: removed duplicate `Matrix.IsHermitian.rectangularTraceNorm_eq_re_trace_posPart_add_negPart` from `lem:boundary_trace_norm_algebra` (added `\uses{lem:trace_norm_jordan}`) and updated `Matrix.traceNorm_sub_le_two_of_posSemidef`.
