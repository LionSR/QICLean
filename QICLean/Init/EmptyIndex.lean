/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Basic.IsEmpty.Basic
public meta import Mathlib.Lean.Meta.Simp

/-!
# Empty index types as side conditions of `simp`

Several `simp` lemmas of Mathlib hold when an index type is empty: `Finset.univ_eq_empty`,
`IsEmpty.exists_iff`, `Matrix.trace_eq_zero_of_isEmpty`. So `simp` asks at every sum and every
trace whether the index type `α` is empty. When no instance of `IsEmpty α` exists, it simplifies
the proposition `IsEmpty α`, and the lemma `not_isEmpty_of_nonempty` then searches for an instance
of `Nonempty α`. For `Fin n` with a variable `n`, or a product of such types, this search fails
only after 10 to 100 milliseconds. Its success would not help either, since it refutes the side
condition.

The simplification procedure `isEmptySideCondition` stops at the first failure. It acts only on
side conditions, and only when `simp` cannot simplify `α` itself: with `h : r = 0` among the
rules, `Fin r` is still found to be empty. For a proposition `p`, the condition `IsEmpty p` is
still simplified to `¬p`. A goal or a hypothesis `IsEmpty α` is simplified as before.
-/

@[expose] public section

open Lean Meta Simp in
/-- As a side condition of `simp`, `IsEmpty α` is decided by instances alone once `α` is in simp
normal form. The search for an instance has failed before this procedure is called. -/
simproc ↓ isEmptySideCondition (IsEmpty _) := fun e => do
  if (← readThe Simp.Context).dischargeDepth == 0 then return .continue
  let α ← instantiateMVars e.appArg!
  if ← isProp α then return .continue
  unless (← instantiateMVars (← simp α).expr) == α do return .continue
  -- A hypothesis `IsEmpty α` may be among the simplification rules.
  if (← getLCtx).any fun decl => decl.type.isAppOf ``IsEmpty then return .continue
  return .done { expr := e }
