/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import QICLean.Init.EmptyIndex

/-!
# The integers modulo two

Case analysis on a bit.
-/

@[expose] public section

/-- Every element of `ZMod 2` is zero or one. -/
theorem ZMod.eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide
