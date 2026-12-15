# Wave PR-L3 Audit Note: Retiring `Kraus.transferMap` (`PASS_THROUGH` `1 → 0`) and `KadisonSchwarz` Kraus Duplicates

**Date:** 2026-12-15
**PR:** Wave PR-L3 (coordinated with companion TNLean PR-L3 landing in the same lockstep wave)
**Policy reference:** `docs/project_conventions.md` (no-deprecation-alias rule)

## Summary

Retires the **final** pass-through declaration in QICLean (`Kraus.transferMap` → `Kraus.mapLM`), driving `PASS_THROUGH` in `scripts/check_pass_through_declarations.py` from `1 → 0` (**zero pass-through debt in both QICLean and TNLean**), and retires the `Fin D`-specialized `KadisonSchwarz` Kraus duplicates (`krausMap`, `krausAdjointMap`, `IsUnitalKraus`, and their 6 helper lemmas) onto the type-generic canonical `Kraus.*` declarations in `QICLean/Channel/KrausMap/KrausAction.lean`.

No `@[deprecated]` aliases are retained; every QICLean caller is migrated here, and every TNLean caller will be migrated in the coordinated companion TNLean PR-L3 landing together in the same wave (no release tag is cut before both PRs merge).

## Retired Declarations and Canonical Replacements

| Retired Declaration | Previous Location | Canonical Replacement |
|---|---|---|
| `Kraus.transferMap` (`PASS_THROUGH` #1/1) | `QICLean/Kraus/Transfer.lean` | `Kraus.mapLM` (`QICLean/Channel/KrausMap/KrausAction.lean`) |
| `KadisonSchwarz.krausMap` | `QICLean/Channel/Schwarz/KadisonSchwarz.lean` | `Kraus.map` (`QICLean/Channel/KrausMap/KrausAction.lean`) |
| `KadisonSchwarz.krausAdjointMap` | `QICLean/Channel/Schwarz/KadisonSchwarz.lean` | `Kraus.adjointMap` (`QICLean/Channel/KrausMap/KrausAction.lean`) |
| `KadisonSchwarz.IsUnitalKraus` | `QICLean/Channel/Schwarz/KadisonSchwarz.lean` | `Kraus.IsUnital` (`QICLean/Channel/KrausMap/KrausAction.lean`) |
| `KadisonSchwarz.isUnitalKraus_iff` | `QICLean/Channel/Schwarz/KadisonSchwarz.lean` | `Kraus.IsUnital` (definitional) |
| `KadisonSchwarz.krausMap_one_of_unital` | `QICLean/Channel/Schwarz/KadisonSchwarz.lean` | `Kraus.map_one_of_isUnital` (`KrausAction.lean`) |
| `KadisonSchwarz.trace_krausMap_of_tp` | `QICLean/Channel/Schwarz/KadisonSchwarz.lean` | `Kraus.trace_map_of_isTP` (generalized to `{n : Type*}` in `KrausAction.lean`) |
| `KadisonSchwarz.krausMap_conjTranspose` | `QICLean/Channel/Schwarz/KadisonSchwarz.lean` | `(Kraus.map_conjTranspose _ _).symm` (`KrausAction.lean`) |
| `KadisonSchwarz.conjTranspose_krausMap` | `QICLean/Channel/Schwarz/KadisonSchwarz.lean` | `Kraus.map_conjTranspose` (`KrausAction.lean`) |
| `KadisonSchwarz.isUnitalKraus_conjTranspose` | `QICLean/Channel/Schwarz/KadisonSchwarz.lean` | `Kraus.isUnital_conjTranspose` (generalized to `{n : Type*}` in `KrausAction.lean`) |
| `KadisonSchwarz.IsUnitalKraus.toIsUnital` | `QICLean/Channel/Peripheral/Irreducible/ClosureFixedPointKraus.lean` | Retired (tautological bridge once `IsUnitalKraus` is unified with `Kraus.IsUnital`) |
| `KadisonSchwarz.krausAdjointMapLinear` | `QICLean/Channel/Schwarz/SchwarzSubnormal.lean` | `Kraus.adjointMapLM` (`QICLean/Channel/KrausMap/KrausAction.lean`) + `Kraus.isPositiveMap_adjointMapLM` (`KrausMap.lean`) |
| `KadisonSchwarz.krausAdjointMap_conjTranspose` (and `Fin D`-only `Kraus.adjointMap_conjTranspose` in `Algebra.lean`) | `QICLean/Channel/Schwarz/SchwarzNormal.lean`, `QICLean/Channel/FixedPoint/Algebra/Algebra.lean` | `Kraus.adjointMap_conjTranspose` (generalized to `{n : Type*}` in `QICLean/Channel/KrausMap/KrausAction.lean`; non-`@[simp]`, since `@[simp] Kraus.adjointMap_apply` already unfolds `Kraus.adjointMap`) |
| `KadisonSchwarz.krausMap_isSchwarzMap` | `QICLean/Channel/Schwarz/KadisonSchwarz.lean` | Renamed to `KadisonSchwarz.mapLM_isSchwarzMap` |
| `KadisonSchwarz.krausMap_pow_of_ks_equality` | `QICLean/Channel/Schwarz/MultiplicativeDomainPowers.lean` | Renamed to `KadisonSchwarz.map_pow_of_ks_equality` |
| `KadisonSchwarz.krausMap_pow_of_peripheral_eigenvector` | `QICLean/Channel/Schwarz/MultiplicativeDomainPowers.lean` | Renamed to `KadisonSchwarz.map_pow_of_peripheral_eigenvector` |

### Retained Transfer-Lemma Names

The six transfer-lemma names in `QICLean/Kraus/` (`Kraus.transferMap_apply`, `Kraus.transferMap_block`, `Kraus.transferMap_gauge_conj`, `Kraus.transferMap_pos`, `Kraus.transferMap_reindexPhysical_equiv`, `Kraus.transferMap_pow_tendsto_fixedPointProj`) are intentionally retained for compatibility with `@[kraus_transfer]` / `transfer_simp` and 150+ downstream call sites across QICLean and TNLean; their statements now refer directly to `Kraus.mapLM`.

## Blueprint and Proof-Sketch Updates

- `blueprint/src/chapter/ch02_channels_transfer_map_foundations.tex`: updated `def:transfer_map` `\lean{Kraus.transferMap}` → `\lean{Kraus.mapLM}`.
- `blueprint/src/chapter/ch05_schwarz_ft_core.tex`: updated `def:kraus_map`, `def:kraus_adjoint_map`, and `def:unital_kraus` to `\lean{Kraus.map}`, `\lean{Kraus.adjointMap}`, and `\lean{Kraus.IsUnital}` (and generalized prose from `Fin d` / `Fin D` / MPS-tensor phrasing to general finite index sets $I$ and matrix dimension $n$).
- `blueprint/src/chapter/ch05_schwarz_abstract_domains_and_order.tex`: updated `thm:kraus_abstract_schwarz` `\lean{KadisonSchwarz.krausMap_isSchwarzMap}` → `\lean{KadisonSchwarz.mapLM_isSchwarzMap}`.
- `blueprint/src/chapter/ch02_channels_peripheral_spectrum_and_primitivity.tex`: updated `thm:unital_conjtranspose_tp` `\lean{KadisonSchwarz.isUnitalKraus_conjTranspose}` → `\lean{Kraus.isUnital_conjTranspose}`.
- `blueprint/src/chapter/ch01_positive_maps.tex`: aligned `lem:is_kraus_cptp_comp` proof sketch with the structural `isChannel_comp` proof (`\uses{lem:is_kraus_cp_comp}` + trace preservation, addressing follow-up review feedback from `#1540`).
