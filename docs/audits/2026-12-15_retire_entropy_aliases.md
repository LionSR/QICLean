# Single Source of Truth Cleanup: Retiring `Entropy/VonNeumann/Aliases.lean`

This note records the public alias declarations removed without `@[deprecated]` aliases as part of
the QICLean single-source-of-truth campaign (following `docs/project_conventions.md`, which
specifies that QICLean does not retain otherwise dead declarations solely as deprecated
compatibility aliases). All removed aliases have zero downstream callers in TNLean.

## Deleted module and retired aliases

1. **`QICLean/Entropy/VonNeumann/Aliases.lean` (deleted):**
   Contained 10 pure `alias` declarations mirroring `_root_` declarations in
   `QICLean/Entropy/VonNeumann/Entropy.lean`:
   - `Entropy.vonNeumannEntropy` → `_root_.vonNeumannEntropy`
   - `Entropy.vonNeumannEntropy_congr` → `_root_.vonNeumannEntropy_congr`
   - `Entropy.vonNeumannEntropy_zero` → `_root_.vonNeumannEntropy_zero`
   - `Entropy.vonNeumannEntropy_nonneg` → `_root_.vonNeumannEntropy_nonneg`
   - `Entropy.vonNeumannEntropy_le_log_dim` → `_root_.vonNeumannEntropy_le_log_dim`
   - `Entropy.quantumRelativeEntropy` → `_root_.quantumRelativeEntropy`
   - `Entropy.quantumRelativeEntropy_eq_trace_mul_log_sub` → `_root_.quantumRelativeEntropy_eq_trace_mul_log_sub`
   - `Entropy.quantumRelativeEntropy_self` → `_root_.quantumRelativeEntropy_self`
   - `Entropy.quantumRelativeEntropy_zero_left` → `_root_.quantumRelativeEntropy_zero_left`
   - `Entropy.quantumRelativeEntropy_eq_neg_entropy_sub_trace_mul_log` → `_root_.quantumRelativeEntropy_eq_neg_entropy_sub_trace_mul_log`
   All call sites in `StrongSubadditivity/Basic.lean`,
   `StrongSubadditivity/MutualInformationDataProcessing.lean`, and `README.md` now reference
   `vonNeumannEntropy` directly, and blueprint `def:entropy_von_neumann_entropy` is collapsed
   onto `def:von_neumann_entropy`.
2. **`QICLean/Entropy/MutualInformation/Basic.lean`:**
   - Retired `Entropy.vonNeumannEntropy_nonneg_of_posSemidef_trace_one` →
     `_root_.vonNeumannEntropy_nonneg_of_posSemidef_trace_one` (updating blueprint
     `thm:entropy_nonneg_finite_index`).
   - `Entropy.mutualInformation` is temporarily retained pending the coordinated TNLean migration
     of its three callers.
