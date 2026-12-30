# Run III archive · Spin-wave thresholds and bond response

This branch preserves the original source history and its verification records.
**It is an archive, with no proposed merge.** For the maintained version use
[the interval criterion in #1740](https://github.com/LionSR/QICLean/pull/1740)
and [the spectral and response results in #1746](https://github.com/LionSR/QICLean/pull/1746).
The latter entered main at
[05603b6f](https://github.com/LionSR/QICLean/commit/05603b6fd47d5feeefd5f82699c3a42106f94f7f).

## Original artifacts

The research history ends at
[852751acd3c470fb7f5a539ff51a299a1b5e462c](https://github.com/LionSR/QICLean/tree/852751acd3c470fb7f5a539ff51a299a1b5e462c).
That commit added documentation to
[7bf57e5e](https://github.com/LionSR/QICLean/commit/7bf57e5e269c51e11b4e94547ae0fefeb0ab0c66).
The Lean source is identical at the two revisions. The archive index, probes and
check records are confined to this directory. File links below refer to the historical source.

| Material | Where to look |
| --- | --- |
| Original proof note, including the affine comparisons, slope obstruction and finite range | [TeX source](../../paper-gaps/gm16_spin_wave_threshold.tex) |
| Early blueprint | [Partial chapter](../../../blueprint/src/chapter/ch17_spin_wave.tex) |
| Centered-window mass recurrence and the three gap bounds | [WindowMass](../../../QICLean/Spectral/Gap/SpinWave/WindowMass.lean), [CyclicCriterion](../../../QICLean/Spectral/Gap/SpinWave/CyclicCriterion.lean) |
| Comparison for interaction range $r$ using aligned blocks | [Blocking](../../../QICLean/Spectral/Gap/SpinWave/Blocking.lean) |
| Exchange projections on any nontrivial finite local alphabet | [Braid overlap](../../../QICLean/Analysis/Projection/BraidOverlap.lean), [exchange chain](../../../QICLean/ManyBody/Hamiltonian/ExchangeChain), [one-magnon identities](../../../QICLean/ManyBody/Sites/OneMagnon.lean) |
| Earlier finite-packet method, superseded in the next revision | [Packet at 93da64ed](https://github.com/LionSR/QICLean/blob/93da64ed2b9632cabc86a2ada0e62bf4e9de4e08/QICLean/Spectral/Gap/SpinWave/Packet.lean) |
| Full-ring mode argument and growing windows | [3ac544fa](https://github.com/LionSR/QICLean/commit/3ac544fa20d41e10d3dd79de6bd20cc1ddfc673b), [97bc1663](https://github.com/LionSR/QICLean/commit/97bc16630c5349138a898e2eaecb84a6e48aa816) |
| Magnetic twist, alternating projections and the lifted slope example | [MagneticTwist](../../../QICLean/Spectral/Gap/SpinWave/MagneticTwist.lean), [AlternatingHole](../../../QICLean/Spectral/Gap/SpinWave/AlternatingHole.lean), [LiftedCycle](../../../QICLean/Spectral/Gap/SpinWave/LiftedCycle.lean) |
| Bond response and autocorrelation | [Response](../../../QICLean/Spectral/Gap/SpinWave/Response.lean), [Autocorrelation](../../../QICLean/Spectral/Gap/SpinWave/Autocorrelation.lean) |

## Scope and unfinished work

The original comparison assumes $k\ge2$, $N\ge2k$ and positive contractions
on one finite-dimensional complex Hilbert space which commute at cyclic distance
at least two. Put $H=\sum_i h_i$ and $g=1-\cos(\pi/(k+1))$.
If every $k$-bond window satisfies $A^2\ge\gamma A$, the archived
`Chain.gap` includes $H^2\ge(\gamma-g)H/2$. At interaction range $r$,
the block theorem assumes $N=Jr$, $J\ge2k$, and requires the gap on
$kr$-bond windows starting at multiples of $r$. Its conclusion is
$H^2\ge(\gamma-rg)H/2$.

* The original proof note leaves the optimal general slope for $k>2$
  and the sharpness of the aligned-block threshold for $r>1$ open.
  The lifted example gives an upper bound $1/(1-g)$ on a universal
  slope. It does not prove that this bound can be attained in general.
* The early blueprint stops at the definition of the orthogonal increments.
  Its references `thm:spin_wave_moments_gap`, `thm:spin_wave_sharp` and
  `thm:spin_wave_band` have no entries in that draft. The archived Lean
  sources and proof note are available independently of those missing entries.
* [The six original numerical probes](experiments/) explore scalar penalties,
  sine weights and deformations. `deform.py` and `more.py` use NumPy.
  The other four scripts use the Python standard library. No saved numerical
  stdout was located. These experiments carry no proof or success claim.

## Recorded checks

| Snapshot | Build jobs | External examples | Named declarations audited |
| --- | ---: | ---: | ---: |
| [Original records](original/) at `7bf57e5e` | 14,759 | 10 | 256 |
| [Release records](release/) at [6d9746aa](https://github.com/LionSR/QICLean/commit/6d9746aa49e8967076e371e9e4f402116170d7f4) | 15,095 | 6 | 216 |

The records report only `propext`, `Classical.choice` and `Quot.sound`.
These counts describe the explicit declaration lists, excluding private helpers
and generated projections. The two revisions have different public names.
The Lean inputs have a `.txt` suffix here to keep them outside library builds.
Trailing blank lines are normalized. One machine-specific dependency path
in the release policy log is relative here.
[Intermediate build logs](intermediate/) are retained by their original stage
names with an added `.txt` suffix. They do not identify exact commit hashes.
[Release CI](https://github.com/LionSR/QICLean/actions/runs/52697942884)
applies only to the release head. No fresh proof run is claimed for this archive.

## Reproduction

In a full clone use a separate worktree for each revision. Run from the archive
root with the repository's pinned Lean toolchain available.

```bash
archive="$PWD/docs/research/astra-run-iii"
(cd "$archive" && sha256sum -c SHA256SUMS)
git fetch origin refs/pull/1746/head
runs=$(mktemp -d)
git worktree add --detach "$runs/history" 7bf57e5e269c51e11b4e94547ae0fefeb0ab0c66
git worktree add --detach "$runs/release" 6d9746aa49e8967076e371e9e4f402116170d7f4
(
  cd "$runs/history"
  lake exe cache get
  lake build
  lake env lean --stdin < "$archive/original/UserSmoke.lean.txt"
  lake env lean --stdin < "$archive/original/AllAxioms.lean.txt"
  python3 "$archive/tools/signatures.py" ad0c1087b8f423a7eb730964b54187715a84287e > "$runs/original.json"
)
(
  cd "$runs/release"
  lake exe cache get
  lake build
  lake env lean --stdin < "$archive/release/FinalSmoke.lean.txt"
  lake env lean --stdin < "$archive/release/FinalAxioms.lean.txt"
  python3 "$archive/tools/signatures.py" 9faf31745447de8b3f288127f37732d18628c352 > "$runs/release.json"
  python3 "$archive/tools/audit.py" "$runs/release.json"
)
```

The recovered helper scripts accept explicit comparison and input arguments
in place of machine-specific locations. The audit script checks the saved
release logs against the regenerated signature index. For the original proof
note run `latexmk -pdf gm16_spin_wave_threshold.tex` in `docs/paper-gaps`
at `852751ac` or at the archive tip.
