/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import QICLean.Init.EmptyIndex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Order.Algebra
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Column spaces and left multiplication

A sum of spaces of left multiples is determined by the corresponding sum of
column spaces. We express the statement for linear maps, so it can be applied
after taking a quotient of the codomain.

Adapted from TNLean, `TNLean/Wielandt/Shitov/ColumnSpaces.lean` and
`TNLean/Wielandt/Shitov/OrbitQuotient.lean`, at commit
`314cfa264f6e8cb7ec1cc4d99526c266e83267fd` (Apache-2.0); moved the two basic
`postcomp` lemmas alongside the definition of `postcomp`.
-/

@[expose] public section

namespace Wielandt

variable {F U V W Z : Type*} [Field F]
variable [AddCommGroup U] [Module F U]
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

/-- Postcomposition with a fixed linear map. -/
abbrev postcomp (U : Type*) [AddCommGroup U] [Module F U] (a : V →ₗ[F] W) :
    (U →ₗ[F] V) →ₗ[F] (U →ₗ[F] W) :=
  LinearMap.llcomp F U V W a

/-- Two consecutive postcompositions can be combined. -/
theorem postcomp_comp (Q : W →ₗ[F] Z) (P : V →ₗ[F] W) :
    (postcomp V Q).comp (postcomp V P) = postcomp V (Q.comp P) := by
  ext f x
  rfl

/-- Further precomposition can only shrink the space of left multiples. -/
theorem range_postcomp_comp_le (P : V →ₗ[F] W) (R : Module.End F V) :
    LinearMap.range (postcomp V (P.comp R)) ≤ LinearMap.range (postcomp V P) := by
  rintro _ ⟨f, rfl⟩
  exact ⟨R.comp f, by ext x; rfl⟩

/-- A sum of spaces of left multiples consists of the maps with range in the
sum of the corresponding column spaces. -/
theorem mem_iSup_range_postcomp_iff [Module.Finite F U] {ι : Type*}
    (A : ι → V →ₗ[F] W) (g : U →ₗ[F] W) :
    g ∈ (⨆ i, LinearMap.range (postcomp U (A i))) ↔
      LinearMap.range g ≤ ⨆ i, LinearMap.range (A i) := by
  classical
  constructor
  · intro hg
    rintro _ ⟨x, rfl⟩
    let ev := LinearMap.applyₗ (R := F) (M₂ := W) x
    have hle :
        (⨆ i, LinearMap.range (postcomp U (A i))) ≤
          (⨆ i, LinearMap.range (A i)).comap ev := by
      apply iSup_le
      intro i
      rintro _ ⟨f, rfl⟩
      exact Submodule.mem_iSup_of_mem i ⟨f x, rfl⟩
    exact hle hg
  · intro hg
    let b := Module.finBasis F U
    let H := ⨆ i, LinearMap.range (postcomp U (A i))
    have hpiece (j : Fin (Module.finrank F U)) :
        (b.coord j).smulRight (g (b j)) ∈ H := by
      have hj : g (b j) ∈ ⨆ i, LinearMap.range (A i) :=
        hg (LinearMap.mem_range_self g (b j))
      refine Submodule.iSup_induction _ (motive := fun v => (b.coord j).smulRight v ∈ H)
        hj ?_ ?_ ?_
      · rintro i _ ⟨v, rfl⟩
        apply Submodule.mem_iSup_of_mem i
        refine ⟨(b.coord j).smulRight v, ?_⟩
        ext x
        simp
      · simp
      · intro x y hx hy
        have heq : (b.coord j).smulRight (x + y) =
            (b.coord j).smulRight x + (b.coord j).smulRight y := by
          ext z
          simp [smul_add]
        exact heq ▸ H.add_mem hx hy
    have hsum : (∑ j, (b.coord j).smulRight (g (b j))) = g := by
      ext x
      simpa only [LinearMap.sum_apply, LinearMap.smulRight_apply,
        Module.Basis.coord_apply, map_sum, map_smul] using congrArg g (b.sum_repr x)
    rw [← hsum]
    exact H.sum_mem fun j _ => hpiece j

end Wielandt
