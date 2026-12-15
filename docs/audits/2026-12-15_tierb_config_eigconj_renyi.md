# Single Source of Truth Cleanup: Configuration Aliases, Spectral Conjugation, and Sandwiched Rényi Index Generalization

This note records the public declarations removed, renamed, or relocated without `@[deprecated]`
aliases as part of the QICLean single-source-of-truth campaign (following
`docs/project_conventions.md`, which specifies that QICLean does not retain otherwise dead
declarations solely as deprecated compatibility aliases).

## Retired declarations

### 1. Replica configuration aliases (`QICLean/ManyBody/Replica/Label/SubsystemTransport.lean`)

`TensorPower.SubConfig` and `TensorPower.ComplConfig` were duplicate abbreviations for
`ManyBody.RegionConfig` and `ManyBody.ComplConfig` (defined in `QICLean/ManyBody/Sites/Config.lean`),
with identical definitions up to argument order.

- `TensorPower.SubConfig` → `ManyBody.RegionConfig`
- `TensorPower.ComplConfig` → `ManyBody.ComplConfig`

All call sites in `SubsystemTransport.lean`, `Metric/Integral.lean`, and
`RelativePinCompensator.lean` now use `ManyBody.RegionConfig` and `ManyBody.ComplConfig` directly.

### 2. Trace-norm composition lemma (`QICLean/Circuit/Model/Approximate.lean` → `QICLean/Analysis/TraceNorm/RectangularTraceNorm.lean`)

`QuantumCircuit.traceNorm_comp_sub_le` had no circuit-specific hypotheses and belongs alongside
`Matrix.traceNorm_add_le` in the trace-norm layer (closing `#1534`).

- `QuantumCircuit.traceNorm_comp_sub_le` → `Matrix.traceNorm_comp_sub_le`

### 3. Duplicate spectral-conjugation helpers (`QICLean/Channel/OperatorMean/`)

`ErrorFourier.lean` and `NormDerivative.lean` each introduced a private family of eigenvector-unitary
conjugation wrappers around `Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) h.eigenvectorUnitary`,
`Matrix.IsHermitian.cfc_eq`, `Unitary.coe_star_mul_self`, and `Unitary.coe_mul_star_self`, as well
as two copies of the spectral decomposition of `Matrix.Transport.imagPow`.

The single shared spectral identity `Matrix.Transport.imagPow_eq_conjStarAlgAut` now lives in
`QICLean/Channel/OperatorMean/Defs.lean`, and the redundant file-local wrappers are removed:

- From `QICLean/Channel/OperatorMean/ErrorFourier.lean`:
  - `Matrix.Transport.eigConj` → `Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary`
  - `Matrix.Transport.star_eigU_mul_eigU` → `Unitary.coe_star_mul_self`
  - `Matrix.Transport.eigU_mul_star_eigU` → `Unitary.coe_mul_star_self`
  - `Matrix.Transport.eigConj_mul_eigConj` → `map_mul` on `Unitary.conjStarAlgAut`
  - `Matrix.Transport.eigConj_unconj` → `Unitary.conjStarAlgAut_apply` + `Unitary.coe_mul_star_self`
  - `Matrix.Transport.conjTranspose_eigConj` → `map_star` on `Unitary.conjStarAlgAut`
  - `Matrix.Transport.eigConj_sub` → `map_sub` on `Unitary.conjStarAlgAut`
  - `Matrix.Transport.cfc_eq_eigConj` → `Matrix.IsHermitian.cfc_eq`
  - `Matrix.Transport.rpow_eq_eigConj` → `CFC.rpow_eq_cfc_real` + `Matrix.IsHermitian.cfc_eq`
  - `Matrix.Transport.imagPow_eq_eigConj` → `Matrix.Transport.imagPow_eq_conjStarAlgAut`
  - `Matrix.Transport.star_dotProduct_eigConj_mulVec` → `Matrix.Transport.star_dotProduct_conjStarAlgAut_mulVec`
- From `QICLean/Channel/OperatorMean/NormDerivative.lean`:
  - `Matrix.Transport.eigU` → `(hM.eigenvectorUnitary : Matrix n n ℂ)`
  - `Matrix.Transport.star_eigU_mul` → `Unitary.coe_star_mul_self`
  - `Matrix.Transport.eigU_mul_star` → `Unitary.coe_mul_star_self`
  - `Matrix.Transport.cfc_eq_eigen` → `Matrix.IsHermitian.cfc_eq`
  - `Matrix.Transport.rpow_eq_eigen` → `CFC.rpow_eq_cfc_real` + `Matrix.IsHermitian.cfc_eq`
  - `Matrix.Transport.log_eq_eigen` → `Matrix.IsHermitian.cfc_eq`
  - `Matrix.Transport.imagPow_eq_eigen` → `Matrix.Transport.imagPow_eq_conjStarAlgAut`

## Index-type generalizations and module moves (names preserved)

- `Matrix.PosSemidef.rpow_mul_mul_rpow` is moved from `SandwichedRenyiTwo.lean` to
  `SandwichedRenyi.lean` and generalized from `Fin D` to `{n : Type*} [Fintype n] [DecidableEq n]`.
- `TNLean.sandwichedRenyiTrace`, `TNLean.sandwichedRenyiTrace_nonneg`,
  `TNLean.sandwichedRenyiTrace_one`, `TNLean.sandwichedRenyiTwoTrace_nonneg`, and
  `TNLean.sandwichedRenyiTrace_two` are generalized from `Fin D` to
  `{n : Type*} [Fintype n] [DecidableEq n]`.
- `TNLean.sandwichedRenyiTrace_two` is moved from `SandwichedRenyi.lean` to
  `SandwichedRenyiTwo.lean` so that `SandwichedRenyiTwo` imports `SandwichedRenyi` rather than
  vice versa, and `Entropy.mutualInformation_le_log_operatorSchmidtRank` now invokes
  `TNLean.sandwichedRenyiTwoTrace_nonneg` directly without reindexing.
- `docs/library_layers_inventory.md` is updated to move
  `Representation.Replica.GoodAuxiliaryLabelBound` from `Not merged` to `Merged` (closing `#1522`).
