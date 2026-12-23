/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import QICLean.Init.EmptyIndex
public meta import Lean.Elab.Command
import all Mathlib.Basic.Real.Basic

/-!
# Irreducible definitions whose bodies Mathlib no longer hides

Since v4.37, Mathlib defines these with `@[no_expose] def` instead of
`irreducible_def`. The attribute `no_expose` hides the body of a definition only from files
that use the module system. Every module of QICLean uses it, but TNLean does not, so there
these definitions are ordinary definitions. The unifier then unfolds them, and elaboration
exhausts the recursion depth or the heartbeat budget.

This module makes irreducible again the definitions for which that happens in TNLean:

* the continuous functional calculus `cfc` and its non-unital version `cfcₙ`;
* the eigenvalues and the eigenbasis of a symmetric operator,
  `LinearMap.IsSymmetric.eigenvalues` and `LinearMap.IsSymmetric.eigenvectorBasis`, through
  which the eigenvalues and eigenbases of Hermitian matrices are defined;
* the private operations `zero`, `one`, `add`, `neg`, `mul`, `inv'`, `lt`, `le`, `sup` and
  `inf` that define the field and order of `ℝ`.

A reducibility attribute set on an imported declaration is kept in the environment of every
module that imports this one. Every QICLean module imports this module, directly or through
another QICLean module (`docs/import_structure.md`), and so also reaches
`QICLean.Init.EmptyIndex`. Remove it when TNLean adopts the module system.
-/

set_option allowUnsafeReducibility true in
attribute [irreducible] cfc cfcₙ LinearMap.IsSymmetric.eigenvalues
  LinearMap.IsSymmetric.eigenvectorBasis

/- The operations on `ℝ` are private to `Mathlib.Basic.Real.Basic`, so they cannot be named in
an `attribute` command. -/
open Lean in
run_cmd do
  let pre := Name.mkNum `_private.Mathlib.Basic.Real.Basic 0
  for n in [`zero, `one, `add, `neg, `mul, `inv', `lt, `le, `sup, `inf] do
    let declName := pre ++ `Real ++ n
    unless (← getEnv).contains declName do
      throwError "unknown private operation {declName} on the real numbers"
    setIrreducibleAttribute declName
