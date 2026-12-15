# Audit: Wave Q-C5b — Deduplicate Shared `Confusability*` Helpers into `ConfusabilitySpan`

Date: 2026-12-15  
Scope: Pure-QICLean Single Source of Truth cleanup across 24 files in `QICLean/Kraus/Wielandt/Confusability*.lean` (zero TNLean callers/importers, zero blueprint tag renames).

## Summary of Relocated & Promoted Declarations

All public `Kraus.*` declaration names referenced in the blueprint (`ch10_wielandt_cumulative_bound.tex`) and paper-gap notes (`docs/paper-gaps/spwc10_zero_error_capacity.tex`) are preserved verbatim with unchanged qualified names; they are now centrally housed in `QICLean/Kraus/Wielandt/ConfusabilitySpan.lean` instead of duplicated across 23 downstream `Confusability*` modules:

1. **Promoted in `ConfusabilitySpan.lean` (`private` → public):**
   - `Kraus.traceBilinForm_isRefl` (retired 3 private copies)
   - `Kraus.conjTranspose_mem_orthogonal_confusabilitySpan` (retired 13 private copies + 1 duplicate public copy in `ConfusabilityGramCompression.lean`)
   - `Kraus.dotProduct_star_self_eq_sum_norm_sq` (retired 5 private copies)
2. **Relocated unchanged public `Kraus.*` lemmas into `ConfusabilitySpan.lean`:**
   - `Kraus.one_le_rank_of_ne_zero` (from `ConfusabilityGramCompression.lean`; retired 16 private copies)
   - `Kraus.conjTranspose_mul_mem_confusabilitySpan` (from `ConfusabilityGramCompression.lean`; retired 5 private copies)
   - `Kraus.finrank_orthogonal_confusabilitySpan_add_finrank` (from `ConfusabilityGramCompression.lean`) + squared-RHS corollary `Kraus.finrank_orthogonal_confusabilitySpan_add_finrank_sq` (retired 11 private copies)
   - `Kraus.twoShot_trace_eq` (from `ConfusabilityHigherCodim.lean`)
3. **Promoted shared private multi-shot / reshaping helpers into `ConfusabilitySpan.lean`:**
   - `Kraus.trace_conjTranspose_mul_mul_vecMulVec` (retired 2 copies)
   - `Kraus.not_hasKShotZeroErrorBit_zero` (retired 7 copies)
   - `Kraus.exists_reshaped_twoShot_ortho` (retired 9 copies)
   - `Kraus.succShot_trace_eq` (retired 5 copies)
   - `Kraus.vecMulVec_trace_transpose_eq` (retired 5 copies)

Total: 85 duplicated helper declarations removed across 23 files (~870 net lines eliminated).
