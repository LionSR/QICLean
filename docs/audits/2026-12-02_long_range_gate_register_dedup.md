# Audit: Deduplicating `LongRangeGate` onto `RegisterGate` at width `s = 1`

Date: 2026-12-02
Scope: `QICLean/Circuit/Protocol/Teleportation/{Chains,RegisterGates,LongRangeGates}.lean`,
`blueprint/src/chapter/ch22_teleportation.tex`

## Summary

`QuantumCircuit.LongRangeGate` (two-site unitaries at odd separation `2L + 1` on pairwise disjoint
stretches of `Geometry.ring N`) is the width-one (`s = 1`), local-depth-one (`K = 1`) instance of
`QuantumCircuit.RegisterGate`. Previously `LongRangeGates.lean` carried an independent 300-line
copy of the parallel-chain teleportation construction (`there`, `back`, `cleared`, `localLayer`,
and the accompanying validity, support, zero-preservation, permutation-inversion, and conjugation
lemmas).

To eliminate the duplication:

1. The geometry-general parallel-chain lemmas (`Equiv.Perm.apply_mem_of_forall_notMem`,
   `List.mul_prod_mul_of_mul_eq_one`, and `QuantumCircuit.TeleportHop` section `Parallel`) moved
   unchanged from `LongRangeGates.lean` to `Chains.lean`.
2. `RegisterGates.lean` now imports `Chains.lean` instead of `LongRangeGates.lean`, and
   `RegisterGate.sitePerm_backAll_eq_inv` directly applies
   `TeleportHop.sitePerm_flatMap_there_eq_symm`.
3. `LongRangeGates.lean` now imports `RegisterGates.lean`, identifies each `LongRangeGate` with a
   width-one `RegisterGate` via `LongRangeGate.toRegisterGate`, `LongRangeGate.toRegisterGate_op`,
   and `LongRangeGate.pairwise_disjoint_toRegisterGate`, and obtains `LongRangeGate.rounds`,
   `depth_rounds_le`, `forall_rounds`, and `isImplementationOn_rounds` directly from
   `RegisterGate.rounds` and `RegisterGate.isUnitaryCircuit_localProd` at `s = 1`, `K = 1`.
4. All externally consumed declarations of `LongRangeGate` retain compatible signatures; no
   downstream QICLean module (`GeneralLongRangeGates.lean`, `BridgedChains.lean`,
   `OverlappingLongRangeGates.lean`) or downstream TNLean Lean module
   (`TNLean/MPS/Preparation/Circuit/TreeMeasurement.lean`, which uses only `LongRangeGate` fields
   and `far`, `span`, `interior`, `mem_span`, `mem_interior`, `op`, `op_mem_supportedOperators`,
   `interior_subset_span`, `rounds`, `depth_rounds_le`, `forall_rounds`,
   `isImplementationOn_rounds`) requires any Lean modification.
5. **Downstream TNLean compatibility (already landed in `LionSR/TNLean#11158`):**
   `LionSR/TNLean#11158` (merged to TNLean `main` at `5fb4983569b3b70a3b8ed3dde5c50242f52f293f`)
   removed all 27 obsolete internal `LongRangeGate.*` tags from TNLean's active blueprint chapter
   `blueprint/src/chapter/ch33_local_quantum_circuits_teleportation.tex` (`thm:qc_long_range_layer`),
   leaving the 14 retained public `LongRangeGate` API tags and **zero** remaining Lean or blueprint
   references on TNLean `main` to any of the 27 declarations removed here. When TNLean's QICLean
   pin is bumped past this PR in the immediate follow-up lockstep PR, that same commit will delete
   TNLean's temporary `TNLean/Algebra/CoordinateRangeProjector.lean` (added in `LionSR/TNLean#11151`
   on an earlier QICLean pin) and switch its callers directly to
   `QICLean.Analysis.Projection.CoordinateRangeProjector` so no duplicate-declaration conflict ever
   occurs, and may optionally add `toRegisterGate`, `toRegisterGate_op`, and
   `pairwise_disjoint_toRegisterGate` to `thm:qc_long_range_layer`.

## Removed public declarations

Per `docs/project_conventions.md` (pass-through and internal proof-step removal policy), the 27
internal proof-step public declarations below have zero Lean or blueprint references outside
`LongRangeGates.lean` across both QICLean and TNLean `main` (QICLean's `ch22_teleportation.tex` is
updated here; TNLean's `ch33_local_quantum_circuits_teleportation.tex` was already cleaned up in
merged `LionSR/TNLean#11158`), and were removed in favor of their `RegisterGate` / `Chains`
equivalents:

| Removed declaration (`QuantumCircuit.LongRangeGate.*`) | Replacement |
|---|---|
| `near` | `g.toRegisterGate.localSites 0` (`RegisterGates.lean`) |
| `cleared` | `g.toRegisterGate.zone 0` (`RegisterGates.lean`) |
| `near_ne_far` | `g.toRegisterGate.localSites_injective.ne` (`RegisterGates.lean`) |
| `localGate` | `g.toRegisterGate.localOp` (`RegisterGates.lean`) |
| `there` | `g.toRegisterGate.there 0` (`RegisterGates.lean`) |
| `back` | `g.toRegisterGate.back 0` (`RegisterGates.lean`) |
| `localGate_mem_unitaryGroup` | `ManyBody.placeAlong_mem_unitaryGroup` (subsumed by `RegisterGate.isUnitaryCircuit_localProd`) |
| `near_add_one` | `g.toRegisterGate.localSites_succ 0 1 rfl` (`RegisterGates.lean`) |
| `localGate_mem_supportedOperators` | `ManyBody.placeAlong_mem_supportedOperators` (subsumed by `RegisterGate.isUnitaryCircuit_localProd`) |
| `cell_near_subset_span` | `g.toRegisterGate.localSites_mem_span` (`RegisterGates.lean`) |
| `cleared_subset_span` | `g.toRegisterGate.zone_subset_span (Nat.zero_le 1)` (`RegisterGates.lean`) |
| `allSites_there_subset_span` | `g.toRegisterGate.allSites_there_subset_span (t := 0) Nat.zero_lt_one` (`RegisterGates.lean`) |
| `allSites_back_subset_span` | `g.toRegisterGate.allSites_back_subset_span (t := 0) Nat.zero_lt_one` (`RegisterGates.lean`) |
| `disjoint_cleared_cell_near` | Subsumed by `RegisterGate.isZeroOn_localProd_mulVec` (`RegisterGates.lean`) |
| `sitePerm_back_near` | `g.toRegisterGate.sitePerm_back_apply_self 0` (`RegisterGates.lean`) |
| `sitePerm_back_far` | `g.toRegisterGate.sitePerm_back_apply_of_lt` (`RegisterGates.lean`) |
| `sitePerm_back_sitePerm_there` | `g.toRegisterGate.sitePerm_back_eq_inv 0` (`RegisterGates.lean`) |
| `pairwise_disjoint_cell` | Subsumed by `RegisterGate.isUnitaryCircuit_localProd` (`RegisterGates.lean`) |
| `localLayer` | Replaced by `RegisterGate.isUnitaryCircuit_localProd` at `K = 1` (`RegisterGates.lean`) |
| `kraus_localLayer` | Replaced by `(RegisterGate.isUnitaryCircuit_localProd ...).choose_spec.2` (`RegisterGates.lean`) |
| `forall_isUnitary_localLayer` | Replaced by `UnitaryCircuit.forall_isUnitary` inside `RegisterGate.forall_rounds` (`RegisterGates.lean`) |
| `valid_there` | `RegisterGate.valid_thereAll (pairwise_disjoint_toRegisterGate hgs) Nat.zero_lt_one` (`RegisterGates.lean`) |
| `valid_back` | `RegisterGate.valid_backAll (pairwise_disjoint_toRegisterGate hgs) Nat.zero_lt_one` (`RegisterGates.lean`) |
| `isZeroOn_sitePermOp_there` | `RegisterGate.isZeroOn_sitePermOp_therePerm` (`RegisterGates.lean`) |
| `isZeroOn_localGates` | `RegisterGate.isZeroOn_localProd_mulVec` (`RegisterGates.lean`) |
| `sitePerm_there_eq_symm` | `RegisterGate.sitePerm_backAll_eq_inv` / `TeleportHop.sitePerm_flatMap_there_eq_symm` (`RegisterGates.lean`, `Chains.lean`) |
| `sitePermOp_back_mul_localGates_mul_sitePermOp_there` | `RegisterGate.sitePermOp_inv_mul_localProd_mul_sitePermOp` / `TeleportHop.sitePermOp_flatMap_back_mul_localGates_mul_there` (`RegisterGates.lean`, `Chains.lean`) |

In addition, the private auxiliary lemma `LongRangeGate.image_subset_span` was removed as unused.

## Relocated declarations (names and signatures unchanged)

The following 11 declarations moved verbatim from `LongRangeGates.lean` to `Chains.lean`:

- `Equiv.Perm.apply_mem_of_forall_notMem`
- `List.mul_prod_mul_of_mul_eq_one`
- `QuantumCircuit.TeleportHop.mem_allSites_flatMap`
- `QuantumCircuit.TeleportHop.mem_pairSites_flatMap`
- `QuantumCircuit.TeleportHop.after_of_disjoint`
- `QuantumCircuit.TeleportHop.sites_subset_allSites`
- `QuantumCircuit.TeleportHop.valid_flatMap`
- `QuantumCircuit.TeleportHop.sitePerm_flatMap_apply`
- `QuantumCircuit.TeleportHop.sitePerm_flatMap_apply_of_notMem`
- `QuantumCircuit.TeleportHop.sitePerm_flatMap_there_eq_symm`
- `QuantumCircuit.TeleportHop.sitePermOp_flatMap_back_mul_localGates_mul_there`
