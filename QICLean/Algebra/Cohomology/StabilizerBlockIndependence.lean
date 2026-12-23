/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Cohomology.LSymbolBlockIndependence
public import QICLean.Algebra.Cohomology.StabilizerCocycleLSymbol
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import QICLean.Algebra.Cohomology.CocycleRestriction
import QICLean.Algebra.Cohomology.LSymbol
import QICLean.Algebra.Cohomology.StabilizerCocycleExtension

/-!
# Scalar block independence and extension of the stabilizer class

The converse calculation in arXiv:2502.20257, Proposition `prop:BI_psi`
(lines 7042–7064), for the permutation two-cochain induced by a stabilizer cocycle. A
trivializing joint gauge forces its scalar two-cochain to be a genuine two-cocycle. Its
inverse, multiplied by the coboundary of the action gauge at the basepoint, extends the
stabilizer cocycle exactly. Together with the forward calculation and Mathlib's restriction
map, this gives the scalar block-independence criterion on actual cohomology classes.

The source uses forward gauges expressing the L-symbol as a gauge of one. Our witnesses
trivialize `F`, so both gauges must be inverted in the source's extension formula. No
normalization of either gauge or cocycle, and no normality or finiteness of the stabilizer, is
assumed.

**Scope restriction (coefficients):** The coefficients are `ℂˣ`; the source's coefficients
`U(1)` are treated in `QICLean.Analysis.Cohomology.StabilizerBlockIndependenceCircle`. See
https://sirui-lu.com/TNLean/paper-gaps/fbc25_mpu_action_stabilizer_source_audit.pdf.
-/

@[expose] public section

open ScalarCohomology

variable {G : Type} {X : Type*} [Group G] [MulAction G X] {x₀ : X}

namespace PermutationCochains

/-- The scalar two-cochain in an actual trivializing gauge of a permutation two-cocycle is a
scalar two-cocycle. This derives the assertion at arXiv:2502.20257, `prop:BI_psi`, line 7060,
from `F ∈ cocycles₂ (representation G X ℂˣ)`. -/
theorem isMulCocycle₂_of_add_constCochain_sub_d₁₂_eq_zero (x₀ : X)
    {F : G × G → representation G X ℂˣ}
    (hF : F ∈ groupCohomology.cocycles₂ (representation G X ℂˣ))
    {β : ScalarCocycle G} {c : G → representation G X ℂˣ}
    (htriv : F + constCochain (G := G) (X := X) β -
        groupCohomology.d₁₂ (representation G X ℂˣ) c = 0) :
    groupCohomology.IsMulCocycle₂ β := by
  have hcompat : groupCohomology.d₂₃ (representation G X ℂˣ) F =
      constCochain (G := G) (X := X) (1 : G × G × G → ℂˣ) := by
    rw [constCochain_one]
    exact hF
  have hd := d₂₃_add_constCochain_sub_d₁₂ hcompat β c
  rw [htriv] at hd
  apply (isMulCocycle₂_iff _).mpr
  intro g h k
  have hpt := (d₂₃_eq_constCochain_iff (0 : G × G → representation G X ℂˣ) _).1 hd x₀ g h k
  simp only [twoCochainEquiv_symm_zero, Pi.mul_apply, Pi.one_apply, mul_one] at hpt
  rw [d₂₃_toMul_apply] at hpt
  exact (div_eq_one.mp hpt.symm).symm

/-- The exact ambient extension cochain constructed from trivializing gauges, the
reciprocal-gauge version of arXiv:2502.20257, `prop:BI_psi`, line 7062:
`Ψ(g,h) = γ(g,x₀) γ(h,x₀) γ(gh,x₀)⁻¹ β(g,h)⁻¹`. -/
def basepointExtension (x₀ : X) (β : ScalarCocycle G) (c : G → representation G X ℂˣ) :
    ScalarCocycle G :=
  fun p ↦
    oneCochainEquiv.symm c p.1 x₀ * oneCochainEquiv.symm c p.2 x₀ *
      (oneCochainEquiv.symm c (p.1 * p.2) x₀)⁻¹ * (β p)⁻¹

/-- The cochain constructed from actual trivializing gauges is a cocycle, without any
normalization, as in arXiv:2502.20257, `prop:BI_psi`, line 7064. -/
theorem basepointExtension_isMulCocycle₂ (x₀ : X) {F : G × G → representation G X ℂˣ}
    (hF : F ∈ groupCohomology.cocycles₂ (representation G X ℂˣ))
    {β : ScalarCocycle G} {c : G → representation G X ℂˣ}
    (htriv : F + constCochain (G := G) (X := X) β -
        groupCohomology.d₁₂ (representation G X ℂˣ) c = 0) :
    groupCohomology.IsMulCocycle₂ (basepointExtension x₀ β c) := by
  have hβ := (isMulCocycle₂_iff _).mp
    (isMulCocycle₂_of_add_constCochain_sub_d₁₂_eq_zero x₀ hF htriv)
  have hi : groupCohomology.IsMulCocycle₂ β⁻¹ := by
    apply (isMulCocycle₂_iff _).mpr
    intro g h k
    simpa only [Pi.inv_apply, mul_inv] using congrArg Inv.inv (hβ g h k)
  exact ScalarCocycle.isMulCocycle₂_coboundary_mul hi (fun g ↦ oneCochainEquiv.symm c g x₀)

/-- On a stabilizer argument the extension cochain of a trivializing gauge is the L-symbol of
the basepoint: `Ψ(a, b) = L^{x₀}_{a,b}` whenever `b • x₀ = x₀`. This is the basepoint
calculation of arXiv:2502.20257, `prop:BI_psi`, line 7064, for an arbitrary permutation
two-cochain. -/
theorem basepointExtension_apply_of_add_constCochain_sub_d₁₂_eq_zero
    {F : G × G → representation G X ℂˣ} {β : ScalarCocycle G} {c : G → representation G X ℂˣ}
    (htriv : F + constCochain (G := G) (X := X) β -
        groupCohomology.d₁₂ (representation G X ℂˣ) c = 0)
    {a b : G} (hb : b • x₀ = x₀) :
    basepointExtension x₀ β c (a, b) = twoCochainEquiv.symm F x₀ a b := by
  have ht := congrFun (congrFun (congrFun (congrArg twoCochainEquiv.symm htriv) x₀) a) b
  rw [twoCochainEquiv_symm_gauge, twoCochainEquiv_symm_zero, hb] at ht
  apply mul_left_cancel
    (a := oneCochainEquiv.symm c (a * b) x₀ * β (a, b) /
      (oneCochainEquiv.symm c a x₀ * oneCochainEquiv.symm c b x₀))
  rw [ht]
  dsimp only [basepointExtension]
  apply Units.ext; push_cast; field_simp

/-- **Block independence forces the basepoint cocycle to extend.** If a permutation two-cocycle
is block independent, then some scalar two-cocycle of the whole group agrees with the
basepoint restriction on the stabilizer, `Ψ(a, b) = L^{x₀}_{a,b}`. This is the converse
direction of arXiv:2502.20257, `prop:BI_psi`, lines 7057–7064, for an arbitrary permutation
two-cocycle rather than one induced from representatives. -/
theorem exists_extension_of_isBlockIndependent (x₀ : X) {F : G × G → representation G X ℂˣ}
    (hF : F ∈ groupCohomology.cocycles₂ (representation G X ℂˣ))
    (hBI : IsBlockIndependent F) :
    ∃ Ψ : ScalarCocycle G, groupCohomology.IsMulCocycle₂ Ψ ∧
      ∀ a b : MulAction.stabilizer G x₀,
        Ψ ((a : G), (b : G)) = twoCochainEquiv.symm F x₀ a b := by
  let : Nonempty X := ⟨x₀⟩
  have hcompat : groupCohomology.d₂₃ (representation G X ℂˣ) F =
      constCochain (G := G) (X := X) (1 : G × G × G → ℂˣ) := by
    rw [constCochain_one]
    exact hF
  obtain ⟨β, c, htriv⟩ := hBI.hasTrivialGauge hcompat
  exact ⟨basepointExtension x₀ β c, basepointExtension_isMulCocycle₂ x₀ hF htriv,
    fun a b ↦ basepointExtension_apply_of_add_constCochain_sub_d₁₂_eq_zero htriv
      (MulAction.mem_stabilizer_iff.mp b.property)⟩

end PermutationCochains

namespace StabilizerRepresentatives

open PermutationCochains

/-- The extension extracted from a trivializing gauge restricts literally to the chosen
stabilizer representative. This is the basepoint calculation of arXiv:2502.20257,
`prop:BI_psi`, line 7064, in the trivializing convention. -/
theorem basepointExtension_restrict (K : StabilizerRepresentatives G X x₀)
    {ψ : ScalarCocycle (MulAction.stabilizer G x₀)}
    {β : ScalarCocycle G} {c : G → representation G X ℂˣ}
    (htriv : K.inducedLSymbol ψ + constCochain (G := G) (X := X) β -
        groupCohomology.d₁₂ (representation G X ℂˣ) c = 0)
    (a b : MulAction.stabilizer G x₀) :
    basepointExtension x₀ β c ((a : G), (b : G)) = ψ (a, b) := by
  rw [basepointExtension_apply_of_add_constCochain_sub_d₁₂_eq_zero htriv
    (MulAction.mem_stabilizer_iff.mp b.property), K.inducedLSymbol_base]

/-- Actual trivializing gauges produce an exact cocycle extension of the stabilizer
representative, the converse scalar calculation in arXiv:2502.20257, `prop:BI_psi`,
lines 7057–7064. -/
theorem exists_extension_of_inducedLSymbol_hasTrivialGauge
    (K : StabilizerRepresentatives G X x₀)
    {ψ : ScalarCocycle (MulAction.stabilizer G x₀)}
    (hψ : groupCohomology.IsMulCocycle₂ ψ)
    (hL : HasTrivialGauge (K.inducedLSymbol ψ)) :
    ∃ Ψ : ScalarCocycle G, groupCohomology.IsMulCocycle₂ Ψ ∧
      ∀ a b : MulAction.stabilizer G x₀, Ψ ((a : G), (b : G)) = ψ (a, b) := by
  obtain ⟨β, c, htriv⟩ := hL
  exact ⟨basepointExtension x₀ β c,
    basepointExtension_isMulCocycle₂ x₀ (K.inducedLSymbol_mem_cocycles₂ hψ) htriv,
    K.basepointExtension_restrict htriv⟩

/-- Scalar block independence of the induced permutation two-cochain is equivalent to exact
extension of the chosen stabilizer cocycle representative. This is the scalar representative
form of arXiv:2502.20257, `prop:BI_psi`, lines 7042–7064. -/
theorem inducedLSymbol_isBlockIndependent_iff_exists_extension
    (K : StabilizerRepresentatives G X x₀)
    {ψ : ScalarCocycle (MulAction.stabilizer G x₀)}
    (hψ : groupCohomology.IsMulCocycle₂ ψ) :
    IsBlockIndependent (K.inducedLSymbol ψ) ↔
      ∃ Ψ : ScalarCocycle G, groupCohomology.IsMulCocycle₂ Ψ ∧
        ∀ a b : MulAction.stabilizer G x₀, Ψ ((a : G), (b : G)) = ψ (a, b) := by
  let : Nonempty X := ⟨x₀⟩
  have hcompat : groupCohomology.d₂₃ (representation G X ℂˣ) (K.inducedLSymbol ψ) =
      constCochain (G := G) (X := X) (1 : G × G × G → ℂˣ) := by
    rw [constCochain_one]
    exact K.inducedLSymbol_mem_cocycles₂ hψ
  constructor
  · intro hL
    exact K.exists_extension_of_inducedLSymbol_hasTrivialGauge hψ
      (hL.hasTrivialGauge hcompat)
  · rintro ⟨Ψ, hΨ, hext⟩
    exact (K.inducedLSymbol_hasTrivialGauge_of_extension hΨ hext).hasBlockConstantGauge
      |>.isBlockIndependent

/-- Scalar block independence is equivalent to the stabilizer class lying in the image of the
actual restriction map `H²(G, ℂˣ) → H²(Stab(x₀), ℂˣ)`. This is the scalar class form of
arXiv:2502.20257, `prop:BI_psi`, lines 7042–7064; the class is never evaluated as a cochain. -/
theorem inducedLSymbol_isBlockIndependent_iff_H2π_mem_range_map_subtype
    (K : StabilizerRepresentatives G X x₀)
    {ψ : ScalarCocycle (MulAction.stabilizer G x₀)}
    (hψ : groupCohomology.IsMulCocycle₂ ψ) :
    IsBlockIndependent (K.inducedLSymbol ψ) ↔
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂ hψ) ∈
        Set.range (groupCohomology.map (MulAction.stabilizer G x₀).subtype
          (scalarRepresentationRes (MulAction.stabilizer G x₀).subtype) 2) := by
  rw [K.inducedLSymbol_isBlockIndependent_iff_exists_extension hψ,
    ScalarCocycle.H2π_mem_range_map_subtype_iff _ hψ]

end StabilizerRepresentatives
