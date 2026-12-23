# Trial: QICLean in the module system

A trial, not a change to merge. Every module and the root file use `module`, `public import` and
`@[expose] public section`. The scripts keep the paths of the machine they ran on.

Measured on 4 cores; "before" is `main` at the start of the trial.

| | before | converted | converted, imports narrowed |
|---|---|---|---|
| clean build of `Algebra` and `Analysis` (584 modules), CPU, two runs | 38.2, 35.8 min | 34.0, 32.5 min | 32.5, 32.6 min |
| the same, wall time | 9:46, 9:09 | 8:40, 8:16 | 8:17, 8:18 |
| start and import, mean of 40 random modules | 1.19 s | 0.86 s | |
| total CPU, mean of the same 40 modules | 3.89 s | 3.66 s | |
| modules rebuilt after editing a proof or a docstring (17 dependents) | 18 | 1 | |
| modules rebuilt after editing a definition body or adding a lemma | 18 | 18 | |
| mean / largest number of dependents in the 584 modules | 5.5 / 136 | 5.5 / 136 | 2.2 / 55 |
| public `.olean` files of the 584 modules | 403 MB | 51 MB (+348 MB private) | 51 MB (+348 MB private) |

The narrowed state (`lake shake --fix` on `Algebra` and `Analysis`) is the side commit merged into
this branch without its changes; the modules above those two layers were not built on it.

Order of use: `convert.py`, `Missing.lean` with `addimp.py`, `Priv.lean` with `depriv.py`, a build,
`unpriv.py` on its log, hand repairs, `Sig.lean` on both builds to compare the statements.

Open points: about 200 declarations lost `private`; three files now exceed 1000 lines by their
header; a file outside the module system that imports all of Mathlib and all of the converted
library exceeds the default `vm.max_map_count` of 65530.
