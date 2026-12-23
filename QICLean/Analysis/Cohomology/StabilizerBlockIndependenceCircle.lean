/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Cohomology.CircleCohomology
public import QICLean.Algebra.Cohomology.LSymbolBlockIndependence
public import QICLean.Algebra.Cohomology.StabilizerCocycleLSymbol
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Tactic.TypeStar
import QICLean.Algebra.Cohomology.StabilizerBlockIndependence

/-!
# Block independence and extension of the stabilizer class with circle coefficients

arXiv:2502.20257, Proposition `prop:BI_psi` (lines 7042--7064), states
the block-independence criterion with coefficients `U(1)`: block independence holds exactly when
the stabilizer class `[ψ] ∈ H²(H, U(1))` extends to `G`. The scalar criterion of
`QICLean.Algebra.Cohomology.StabilizerBlockIndependence` uses coefficients `ℂˣ`. This file
transports it to circle coefficients.

Restriction along a group homomorphism commutes with the coefficient inclusion
`U(1) → ℂˣ` on `H²`. Coefficient inclusion is injective for every group and, by the finite-group
comparison of `QICLean.Analysis.Cohomology.CircleCohomology`, surjective for a finite group.
Hence, for a finite ambient group, a circle class lies in the image of restriction exactly when
its complex-unit image does. Applied to the stabilizer cocycle, scalar block independence of
the induced permutation two-cochain is equivalent to the `U(1)` class of the pointwise phase of
`ψ` lying in the image of `H²(G, U(1)) → H²(H, U(1))`. For a unit-modulus representative `ψ`
that phase is `ψ` itself.

The file also records that scalar block independence is invariant under joint scalar gauges,
which lets the criterion be applied to permutation two-cochains in an arbitrary gauge.

**Scope restriction (finite discrete group):** the comparison of coefficients uses algebraic
group cohomology of a finite discrete group, not the sheaf-cohomology comparison invoked at
arXiv:2502.20257, line 1931; see `docs/paper-gaps/fbc25_circle_complex_units_cohomology.tex`.

## Main definitions

* `ScalarCohomology.circleRepresentationRes`: restriction of the trivial circle representation
  along a group homomorphism, the coefficient map of Mathlib's restriction on `H²(-, U(1))`.

## Main results

* `ScalarCohomology.circleToComplexUnits_map_comp_map_res`: restriction commutes with
  coefficient inclusion.
* `ScalarCohomology.mem_range_map_circleRepresentationRes_iff`: for a finite ambient group, a
  circle class is a restriction exactly when its complex-unit image is.
* `PermutationCochains.isBlockIndependent_gauge_iff`: block independence is gauge invariant.
* `StabilizerRepresentatives.inducedLSymbol_isBlockIndependent_iff_circle`:
  `prop:BI_psi` with coefficients `U(1)` for the induced permutation two-cochain.
-/

@[expose] public section

noncomputable section

open CategoryTheory

open ScalarCohomology

/-! ### Restriction with circle coefficients -/

section Restriction

variable {G S : Type} [Group G] [Group S]

/-- Restriction of the trivial circle representation of `G` along `f : S →* G` to the trivial
circle representation of `S`. This is the identity on `Additive Circle`, and it is the
coefficient map of Mathlib's restriction `groupCohomology.map f` on `H²(-, U(1))`, as
`scalarRepresentationRes` is for `ℂˣ`. -/
def ScalarCohomology.circleRepresentationRes (f : S →* G) :
    Rep.res f (Rep.ofMulDistribMulAction G Circle) ⟶ Rep.ofMulDistribMulAction S Circle := by
  apply Rep.ofHom
  refine ⟨LinearMap.id, ?_⟩
  intro g
  rfl

/-- **Restriction commutes with coefficient inclusion.** Restricting a circle class along `f`
and then including the coefficients into `ℂˣ` is the same as including first and then
restricting. No finiteness is needed. -/
theorem ScalarCohomology.circleToComplexUnits_map_comp_map_res (f : S →* G) :
    groupCohomology.map f (circleRepresentationRes f) 2 ≫
        groupCohomology.map (MonoidHom.id S) (circleToComplexUnitsRepHom S) 2 =
      groupCohomology.map (MonoidHom.id G) (circleToComplexUnitsRepHom G) 2 ≫
        groupCohomology.map f (scalarRepresentationRes f) 2 := by
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
  exact groupCohomology.map_congr (by ext; rfl) (by ext; rfl) 2

/-- The elementwise form of `circleToComplexUnits_map_comp_map_res`. -/
theorem ScalarCohomology.circleToComplexUnits_map_res_apply (f : S →* G)
    (c : groupCohomology.H2 (Rep.ofMulDistribMulAction G Circle)) :
    groupCohomology.map (MonoidHom.id S) (circleToComplexUnitsRepHom S) 2
        (groupCohomology.map f (circleRepresentationRes f) 2 c) =
      groupCohomology.map f (scalarRepresentationRes f) 2
        (groupCohomology.map (MonoidHom.id G) (circleToComplexUnitsRepHom G) 2 c) :=
  ConcreteCategory.congr_hom (circleToComplexUnits_map_comp_map_res f) c

/-- **Extension of circle classes is detected with complex-unit coefficients.** For a finite
group `G` and any homomorphism `f : S →* G`, a class in `H²(S, U(1))` lies in the image of
restriction from `H²(G, U(1))` exactly when its image in `H²(S, ℂˣ)` lies in the image of
restriction from `H²(G, ℂˣ)`.

Finiteness of `G` gives surjectivity of coefficient inclusion on `G`
(arXiv:2502.20257, line 1931, in the algebraic form of
`docs/paper-gaps/fbc25_circle_complex_units_cohomology.tex`); injectivity on `S` holds for
every group. -/
theorem ScalarCohomology.mem_range_map_circleRepresentationRes_iff [Finite G] (f : S →* G)
    (c : groupCohomology.H2 (Rep.ofMulDistribMulAction S Circle)) :
    c ∈ Set.range (groupCohomology.map f (circleRepresentationRes f) 2) ↔
      groupCohomology.map (MonoidHom.id S) (circleToComplexUnitsRepHom S) 2 c ∈
        Set.range (groupCohomology.map f (scalarRepresentationRes f) 2) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, (circleToComplexUnits_map_res_apply f a).symm⟩
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := circleToComplexUnits_map_surjective G b
    refine ⟨a, circleToComplexUnits_map_injective S ?_⟩
    exact (circleToComplexUnits_map_res_apply f a).trans hb

end Restriction

/-! ### Gauge invariance of block independence -/

namespace PermutationCochains

variable {G : Type} {X : Type*} [Group G] [MulAction G X]

/-- **Scalar block independence is gauge invariant.** A joint scalar gauge of a permutation
two-cochain is block independent after a further gauge exactly when the two-cochain itself is,
since joint gauges compose and invert (arXiv:2502.20257, `eq:Lsymbgauge` and
`prop:technical01`). -/
theorem isBlockIndependent_gauge_iff (β : ScalarCocycle G) (c : G → representation G X ℂˣ)
    (F : G × G → representation G X ℂˣ) :
    IsBlockIndependent
        (F + constCochain (G := G) (X := X) β -
          groupCohomology.d₁₂ (representation G X ℂˣ) c) ↔
      IsBlockIndependent F := by
  constructor
  · rintro ⟨β', c', h⟩
    refine ⟨β * β', c + c', ?_⟩
    rw [constCochain_mul, map_add]
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
  · rintro ⟨β', c', h⟩
    refine ⟨β⁻¹ * β', -c + c', ?_⟩
    rw [constCochain_mul, constCochain_inv, map_add, map_neg]
    have heq :
        F + constCochain (G := G) (X := X) β -
            groupCohomology.d₁₂ (representation G X ℂˣ) c +
            (-constCochain (G := G) (X := X) β + constCochain (G := G) (X := X) β') -
            (-groupCohomology.d₁₂ (representation G X ℂˣ) c +
              groupCohomology.d₁₂ (representation G X ℂˣ) c') =
          F + constCochain (G := G) (X := X) β' -
            groupCohomology.d₁₂ (representation G X ℂˣ) c' := by abel
    rwa [heq]

end PermutationCochains

/-! ### Block independence with circle coefficients -/

namespace StabilizerRepresentatives

variable {G : Type} {X : Type*} [Group G] [MulAction G X] {x₀ : X}

/-- **Block independence and extension of the stabilizer class, with coefficients `U(1)`.**
For a finite group `G`, scalar block independence of the permutation two-cochain induced by a
stabilizer two-cocycle `ψ` is equivalent to the class in `H²(H, U(1))` of the pointwise phase
of `ψ` lying in the image of the restriction map `H²(G, U(1)) → H²(H, U(1))`, for `H` the
stabilizer of the basepoint. The class is never evaluated as a cochain, and `H` need not be
normal.

This is the class form of arXiv:2502.20257, Proposition `prop:BI_psi` (lines 7042--7064), with
the coefficients of the source. -/
theorem inducedLSymbol_isBlockIndependent_iff_circle [Finite G]
    (K : StabilizerRepresentatives G X x₀)
    {ψ : ScalarCocycle (MulAction.stabilizer G x₀)}
    (hψ : groupCohomology.IsMulCocycle₂ ψ) :
    PermutationCochains.IsBlockIndependent (K.inducedLSymbol ψ) ↔
      groupCohomology.H2π _
          (ScalarCocycle.circlePhaseMathlibCocycle
            (groupCohomology.cocyclesOfIsMulCocycle₂ hψ)) ∈
        Set.range (groupCohomology.map (MulAction.stabilizer G x₀).subtype
          (circleRepresentationRes (MulAction.stabilizer G x₀).subtype) 2) := by
  rw [mem_range_map_circleRepresentationRes_iff, groupCohomology.H2π_comp_map_apply,
    ScalarCocycle.H2π_map_circlePhaseMathlibCocycle hψ,
    K.inducedLSymbol_isBlockIndependent_iff_H2π_mem_range_map_subtype hψ]

end StabilizerRepresentatives
