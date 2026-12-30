/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Ring

/-!
# Commutator norm bounds

Shared by the product formula estimates and the local commutator recursion.
-/

@[expose] public section

/-- The norm of a commutator is bounded by twice the product of the norms.
This elementary inequality is used in the localization estimate of OpenAI,
*Polynomial PEPS approximation of gapped square-grid ground states*,
`02-information.tex`, `eq:info-operator-localization`. -/
theorem norm_commutator_le
    {R : Type*} [NormedRing R] (X A : R) :
    ‖X * A - A * X‖ ≤ 2 * ‖A‖ * ‖X‖ := by
  calc
    ‖X * A - A * X‖ ≤ ‖X * A‖ + ‖A * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖A‖ + ‖A‖ * ‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖A‖ * ‖X‖ := by ring
