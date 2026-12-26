# The Rényi-4 genuine multi-entropy of the toric code

**Status.** Numerical check only; no Lean. The printed values hold on every lattice and geometry
tested.

## The source

S. Akella, N. Iizuka, A. Miyata, arXiv:2607.06050, `eq:KPn4q4relation` (lines 388–398): for
Kitaev–Preskill partitions of the toric-code stabilizer ground states at `a = 1/3`,
`GM_4^{(4)} = 3/16 log 2` if `n_• ≠ n_∘` and `11/48 log 2` if `n_• = n_∘ = 2`, where `n_•` and
`n_∘` count the junctions at vertices and at plaquette centres. The source checked lattices
`L ≤ 7` and about `3 × 10^4` single-edge deformations. Line 470 gives `7/16 log 2` with
`I_3 = -3 log 2` for one partition of the `3 × 3` lattice that is not of Kitaev–Preskill type.

## The check

* The toric-code stabilizer ground state is the uniform superposition over a binary subspace `C`
  (the span of the plaquette operators, with or without non-contractible loops).
* Hence `Z_n^{(q)} = |C|^{-K} #{x ∈ C^K : Tx ∈ C^K}`, a rank over `F_2`, computed exactly for every
  term of `eq:GM4_definition`.
* The evaluator reproduces `I_3 = -log 2`, `GM_2 = -I_3/4` and `GM_3 = -2 I_3/9` on
  Kitaev–Preskill partitions, as proved in Lean for every stabilizer state.
* Partitions: a disk cut into three sectors `A, B, C` (random centre, radius and angles), with `D`
  the rest. Junctions are classified automatically, keeping `n_• + n_∘ = 4` and no point where all
  four regions meet.

## Results

`GM_4^{(4)}(1/3)` in units of `log 2`; `I_3 = -1` in every case listed.

| Lattice | Partitions | `n_• = n_∘ = 2` | `n_• ≠ n_∘` (including `4, 0` and `0, 4`) |
|---|---|---|---|
| `L = 4, 5, 6, 8` | about 130 | always `11/48` | always `9/48 = 3/16` |
| `L = 11` | 6 | `11/48` | `3/16` |
| `L = 5`, with one or two logical loops in `C` | 40 | `11/48` | `3/16` |

* There is no dependence on the lattice size or on the stabilizer ground state.
* A few generated partitions satisfy the junction count but have `I_3 = 0` and `GM = 0`. They are
  not Kitaev–Preskill partitions (a sector misses the centre).
* The relation needs the full Kitaev–Preskill condition: one random `3 × 3` partition has
  `I_3 = -log 2` and `GM = 5/48`.
* Line 470: among random four-partitions of the `3 × 3` lattice with `I_3 = -3 log 2`, the value
  `21/48 = 7/16` occurs (11 of 83). Other values occur too, from `18/48` to `33/48`, so the ratio
  `GM/I_3` is not constant, as the source says.
