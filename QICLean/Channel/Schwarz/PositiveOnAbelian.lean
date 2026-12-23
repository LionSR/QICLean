/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Schwarz.PositiveOnAbelian.Basic
public import QICLean.Channel.Schwarz.PositiveOnAbelian.CompletePositivity

/-!
# Positive maps on commuting / abelian matrix domains

Thin module collecting the positive-on-abelian Schwarz development from three
focused sub-modules.

* `QICLean.Channel.Schwarz.PositiveOnAbelian.Basic` — core block-positivity
  definitions and the diagonal-family Schwarz inequality.
* `QICLean.Channel.Schwarz.PositiveOnAbelian.CompletePositivity` — complete positivity of
  positive maps with commutative range or commutative adjoint range.

## Main definitions

* `BlockPositive` — quadratic-form positivity for block matrices.
* `PairwiseCommuteImages` — pairwise commutativity of block images.
* `blockQuadraticForm` — the block quadratic form after applying a linear map.
* `IsPositiveOnCommuting` — positivity on commuting block families.

## Main statements

* `diagonal_family_schwarz_le` — the diagonal / finite-spectrum Schwarz
  inequality.
* `quadraticForm_nonneg_of_isPositiveMap_of_commuting_images` — positivity on
  commuting block families for positive maps.
* `map_conjTranspose_mul_map_le_of_normal_of_subunital` — the normal-input
  Schwarz inequality for positive subunital maps.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Proposition 1.6 and
  Proposition 5.1][Wolf2012QChannels]

## Tags

positive map, commuting family, Schwarz inequality, normal operator
-/
