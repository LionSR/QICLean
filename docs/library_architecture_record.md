# Architecture record of the single-system layers

Adopted 2026-11-26 (QICLean #1060). The layers and the objects of each directory are in
[`library_layers.md`](library_layers.md), the many-body and circuit layers in
[`import_structure.md`](import_structure.md). `scripts/check_import_layers.py` checks that no import
points upward, that no two directories import each other, and the order inside each layer. This
record keeps what the check cannot see, and the decision on a separate many-body library.

## What the check cannot see

- **Modules filed above their objects.** A module can sit above the objects of its statements when
  one lemma of its proof needs a higher layer. Finding one needs a reading of its statements; it is
  then split or moved down.
- **Small modules.** A module with one or two public declarations is merged into the module of its
  object, unless it is a definition that other modules extend.

## A separate many-body library

**Decision: `ManyBody` and `Circuit` stay inside QICLean.** The decision is to be
taken again once the criteria below hold.

The dependency direction allows a split: the single-system layers import
neither `ManyBody` nor `Circuit`, `ManyBody` does not import `Circuit`, and the
layers check enforces all three. The smallest boundary that builds on its own is
`ManyBody` together with `Circuit` above the eight single-system layers.
`ManyBody` uses all eight, `Representation`, `Analysis` and `Spectral` most of all. `Circuit` uses `ManyBody/Sites` and the matrix and
channel layers.

A split would cost a second package. TNLean would pin two libraries, which have
to move to a new Mathlib together. Each would need its own build and cache in
CI, and every pin move would be a pair of pull requests. Every move
of a module of `ManyBody` or `Circuit` is also a change in TNLean, whichever
package holds it.

The separation is reconsidered when all of the following hold:

1. no module of `ManyBody` or `Circuit` has moved down into a single-system
   layer, for two consecutive pin moves of TNLean;
2. no module of `ManyBody` or `Circuit` has been renamed for two
   consecutive pin moves, so that consumers no longer follow moves;
3. the small modules are merged, so that the split does not move files twice;
4. a second consumer besides TNLean imports `ManyBody` or `Circuit` without
   importing tensor networks, which is the reason a separate package would serve.

If the criteria hold and the library is split, the package takes `ManyBody` and
`Circuit` and keeps the module names. Until then, nothing is named or created for it.
