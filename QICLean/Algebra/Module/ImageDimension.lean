/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import QICLean.Init.EmptyIndex
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Dimension loss under a linear map

Passing two nested subspaces through the same linear map can only reduce
their relative codimension. The estimate also applies to a quotient map.
-/

@[expose] public section

namespace Submodule

open Module

variable {K E F : Type*} [Field K] [AddCommGroup E] [AddCommGroup F]
  [Module K E] [Module K F] [Module.Finite K E]

/-- Rank-nullity restricted to a subspace. -/
theorem finrank_map_add_inf_ker (S : Submodule K E) (f : E →ₗ[K] F) :
    finrank K (S.map f) + finrank K (S ⊓ LinearMap.ker f : Submodule K E) = finrank K S := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rwa [show LinearMap.range (f.domRestrict S) = S.map f by ext x; simp,
    ← finrank_map_subtype_eq S (LinearMap.ker (f.domRestrict S)),
    show (LinearMap.ker (f.domRestrict S)).map S.subtype =
      (S ⊓ LinearMap.ker f : Submodule K E) by ext x; simp [and_comm]] at h

/-- The relative codimension of nested subspaces cannot increase under a linear map. -/
theorem finrank_map_add_le_of_le {S T : Submodule K E} (h : S ≤ T) (f : E →ₗ[K] F) :
    finrank K (T.map f) + finrank K S ≤ finrank K T + finrank K (S.map f) := by
  have h₁ := S.finrank_map_add_inf_ker f
  have h₂ := T.finrank_map_add_inf_ker f
  have h₃ := finrank_mono (inf_le_inf_left (LinearMap.ker f) h)
  rw [inf_comm, inf_comm _ T] at h₃
  omega

/-- The image in a quotient measures exactly the new directions added to the denominator. -/
theorem finrank_map_mkQ_add (C S : Submodule K E) :
    finrank K (S.map C.mkQ) + finrank K C = finrank K ↥(C ⊔ S) := by
  have h := S.finrank_map_add_inf_ker C.mkQ
  rw [ker_mkQ, inf_comm] at h
  have := C.finrank_sup_add_finrank_inf_eq S
  omega

end Submodule
