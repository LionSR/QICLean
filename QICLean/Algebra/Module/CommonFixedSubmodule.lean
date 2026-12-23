/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Common fixed submodule

This file defines the common fixed submodule of an arbitrary family of linear
endomorphisms and gives its elementary membership and dimension properties.
No commutativity assumption is needed.

Moved from TNLean, `TNLean/Algebra/CommonFixedSubmodule.lean` at commit `49b78ed821`
(Apache-2.0).
-/

@[expose] public section

namespace LinearMap

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- The intersection of the fixed submodules of a family of endomorphisms. -/
def commonFixedSubmodule {ι : Sort*} (f : ι → V →ₗ[R] V) : Submodule R V :=
  ⨅ i, (f i).fixedSubmodule

@[simp]
theorem mem_commonFixedSubmodule_iff {ι : Sort*} {f : ι → V →ₗ[R] V} {v : V} :
    v ∈ commonFixedSubmodule f ↔ ∀ i, f i v = v := by
  simp only [commonFixedSubmodule, Submodule.mem_iInf, mem_fixedSubmodule_iff]

variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
  [Module.Finite K W]

/-- A common nonzero fixed vector ensures that the common fixed submodule has
finrank at least one. -/
theorem one_le_finrank_commonFixedSubmodule {ι : Sort*} (f : ι → W →ₗ[K] W) {v : W}
    (hv : v ∈ commonFixedSubmodule f) (hv0 : v ≠ 0) :
    1 ≤ Module.finrank K (commonFixedSubmodule f) := by
  rw [Submodule.one_le_finrank_iff]
  exact (Submodule.ne_bot_iff _).mpr ⟨v, hv, hv0⟩

end LinearMap
