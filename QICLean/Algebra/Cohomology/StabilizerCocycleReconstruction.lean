/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Cohomology.StabilizerCocycleLSymbol
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import QICLean.Algebra.Cohomology.LSymbol

/-!
# Reconstruction of permutation two-cochains from stabilizer data

This file formalizes the scalar classification of L-symbols for a transitive group action in
arXiv:2203.12563, lines 740--761, directly on Mathlib's permutation-coefficient two-cochains
`F : G × G → PermutationCochains.representation G X ℂˣ` and coboundary submodule
`groupCohomology.coboundaries₂ (representation G X ℂˣ)`: the reconstruction formula `Lexpre`
(Equation (20), lines 752--759), the fact that every compatible solution differs by a
coboundary from Equation (20), and the `H²(H, ℂˣ)`-torsor structure of the coboundary classes
of solutions stated at line 761.

Fix representatives `k_x` for a transitive action with basepoint `x₀`, stabilizer
`H = Stab_G(x₀)`, and transition elements `t_k(g,x) = k_(g • x)⁻¹ g k_x`. For a scalar
three-cochain `ω` on `G` and a scalar two-cochain `ψ` on `H`, Equation (20) reads
`Lˣ_{g₁,g₂} = ω(g₁g₂k_x, h₂⁻¹, h₁⁻¹) ψ(h₁,h₂) / (ω(g₁, g₂k_x, h₂⁻¹) ω(g₁,g₂,k_x))`
with `h₂ = t_k(g₂,x)` and `h₁ = t_k(g₁,g₂ • x)`.

**Local fix (gauge of `ω` in Equation (20)):** Equation (20) satisfies `pentagongroups`
(line 715) when `ω` is a three-cocycle equal to one at every triple of stabilizer elements; if
`ω|_H = dβ` with `β` not constant, the printed formula with a two-cocycle `ψ` is in general not
compatible. The source fixes this gauge only by the phrase "given `ω` and `β` by fixing some
gauge" at line 761. A gauge making `ω` trivial on `H` always exists
(`ScalarCohomology.exists_d₂₃_mul_eq_one_of_isMulCoboundary₃_comap`), and in that gauge the
formula is exactly the printed one. See `docs/paper-gaps/glm23_eq20_fusion_gauge.tex`.

The torsor statement concerns classes modulo `groupCohomology.coboundaries₂ (representation G X ℂˣ)`
with the scalar two-cochain held fixed, as at line 761.

## Main definitions

* `StabilizerRepresentatives.reconstructedLSymbol`: the permutation two-cochain of
  Equation (20).
* `StabilizerRepresentatives.solutionSetoid`: coboundary classes of solutions to
  `d₂₃ F = constCochain ω`.
* `StabilizerRepresentatives.solutionAddAction`: the additive action `[ψ] +ᵥ [F] = [F + L[ψ]]`
  of Mathlib's `groupCohomology.H2`, for the trivial action of the stabilizer on `ℂˣ`, on
  solution classes.
* `StabilizerRepresentatives.h2EquivSolutionClasses`: the bijection from Mathlib's
  `H²(H, ℂˣ)` onto solution classes determined by a base solution.

## Main results

* `ScalarCohomology.exists_d₂₃_mul_eq_one_of_isMulCoboundary₃_comap`: a scalar two-cochain
  making `d₂₃ β * ω` trivial on a subgroup on which `ω` is a coboundary.
* `StabilizerRepresentatives.reconstructedLSymbol_d₂₃`: Equation (20) satisfies
  `d₂₃ F = constCochain ω`, and `StabilizerRepresentatives.reconstructedLSymbol_base`: its
  basepoint restriction is `ψ`.
* `StabilizerRepresentatives.sub_inducedLSymbol_mem_coboundaries₂`: for `ω = 1`, every
  permutation two-cocycle differs by a coboundary from the two-cochain induced by its
  basepoint restriction.
* `StabilizerRepresentatives.exists_sub_reconstructedLSymbol_mem_coboundaries₂`: every solution
  to `d₂₃ F = constCochain ω` differs by a coboundary from Equation (20);
  `exists_add_constCochain_sub_reconstructedLSymbol_mem_coboundaries₂` and
  `gauge_reconstructedLSymbol_d₂₃` transport both directions to any gauge of `ω`.
* `StabilizerRepresentatives.d₂₃_eq_const_iff_exists_sub_add_inducedLSymbol_mem_coboundaries₂`
  and `StabilizerRepresentatives.add_inducedLSymbol_sub_mem_coboundaries₂_iff`: transitivity
  and freeness of the `H²(H, ℂˣ)` action on solution classes, packaged as the bijection
  `StabilizerRepresentatives.h2EquivSolutionClasses`, the orbit map of the base class
  (`h2EquivSolutionClasses_apply`); `StabilizerRepresentatives.existsUnique_vadd_eq` shows that
  the action is free and transitive.

No finiteness or normalization assumption is used.

## References

* arXiv:2203.12563, Section 4.1, lines 740--761.
* `docs/paper-gaps/glm23_eq20_fusion_gauge.tex`.
-/

@[expose] public section

open ScalarCohomology PermutationCochains

variable {G : Type} {X : Type*} [Group G] [MulAction G X]

namespace PermutationCochains

/-- For a permutation two-cocycle, its restriction to the basepoint and to stabilizer
arguments is a scalar two-cocycle. -/
theorem isMulCocycle₂_restrict {F : G × G → representation G X ℂˣ}
    (hF : F ∈ groupCohomology.cocycles₂ (representation G X ℂˣ)) (x₀ : X) :
    groupCohomology.IsMulCocycle₂
      (fun p : MulAction.stabilizer G x₀ × MulAction.stabilizer G x₀ ↦
        twoCochainEquiv.symm F x₀ (p.1 : G) (p.2 : G)) := by
  apply (isMulCocycle₂_iff _).mpr
  intro a b c
  have h := (mem_cocycles₂_iff_label F).1 hF x₀ a b c
  rw [show (c : G) • x₀ = x₀ from MulAction.mem_stabilizer_iff.mp c.property] at h
  simpa only [Subgroup.coe_mul] using h.symm

end PermutationCochains

namespace ScalarCohomology

/-- **A trivializing gauge on a subgroup.** If the restriction of `ω` to a subgroup `H` is a
three-coboundary, some scalar two-cochain `β` on `G` makes `d₂₃ β * ω` equal to one at every
triple of elements of `H`. The witness extends the inverse of a trivializing two-cochain on `H`
by one.

Source: arXiv:2203.12563, lines 744--745, where `ω|_H = dβ` is absorbed into the gauge. -/
theorem exists_d₂₃_mul_eq_one_of_isMulCoboundary₃_comap {ω : G × G × G → ℂˣ}
    {H : Subgroup G}
    (hω : groupCohomology.IsMulCoboundary₃
      (ω ∘ Prod.map H.subtype (Prod.map H.subtype H.subtype))) :
    ∃ β : G × G → ℂˣ, ∀ a b c : H,
      ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q)))
          ((a : G), (b : G), (c : G)))).toMul * ω ((a : G), (b : G), (c : G)) = 1 := by
  classical
  obtain ⟨β₀, hβ₀⟩ := hω
  refine ⟨fun p ↦ if hg : p.1 ∈ H then if hh : p.2 ∈ H then (β₀ (⟨p.1, hg⟩, ⟨p.2, hh⟩))⁻¹
    else 1 else 1, fun a b c ↦ ?_⟩
  rw [d₂₃_toMul_apply]
  have hω₀ := hβ₀ a b c
  change β₀ (b, c) / β₀ (a * b, c) * β₀ (a, b * c) / β₀ (a, b) =
    ω ((a : G), (b : G), (c : G)) at hω₀
  simp only [a.property, b.property, c.property, H.mul_mem a.property b.property,
    H.mul_mem b.property c.property, dite_true, ← hω₀]
  simp only [Subtype.coe_eta, ← Subgroup.coe_mul]
  apply Units.ext
  push_cast
  field_simp

end ScalarCohomology

namespace StabilizerRepresentatives

variable {x₀ : X}

/-- The permutation two-cochain of arXiv:2203.12563, Equation (20) (`Lexpre`,
`REsubmission.tex` lines 752--759), with label coordinates

`Lˣ_{g₁,g₂} = ω(g₁g₂k_x, h₂⁻¹, h₁⁻¹) ψ(h₁,h₂) / (ω(g₁, g₂k_x, h₂⁻¹) ω(g₁,g₂,k_x))`,

where `h₂ = t_k(g₂,x)` and `h₁ = t_k(g₁,g₂ • x)` are the transition elements defined by
`g₂k_x = k_(g₂ • x) h₂` and `g₁k_(g₂ • x) = k_(g₁g₂ • x) h₁` at line 759. -/
def reconstructedLSymbol (K : StabilizerRepresentatives G X x₀) (ω : G × G × G → ℂˣ)
    (ψ : ScalarCocycle (MulAction.stabilizer G x₀)) : G × G → representation G X ℂˣ :=
  twoCochainEquiv (fun x g₁ g₂ ↦
    ω (g₁ * g₂ * K.k x, (K.transitionElement g₂ x : G)⁻¹,
        (K.transitionElement g₁ (g₂ • x) : G)⁻¹) *
        ψ (K.transitionElement g₁ (g₂ • x), K.transitionElement g₂ x) /
      (ω (g₁, g₂ * K.k x, (K.transitionElement g₂ x : G)⁻¹) * ω (g₁, g₂, K.k x)))

/-- Label-coordinate evaluation of `reconstructedLSymbol`. -/
@[simp]
theorem twoCochainEquiv_symm_reconstructedLSymbol (K : StabilizerRepresentatives G X x₀)
    (ω : G × G × G → ℂˣ) (ψ : ScalarCocycle (MulAction.stabilizer G x₀)) (x : X) (g₁ g₂ : G) :
    twoCochainEquiv.symm (K.reconstructedLSymbol ω ψ) x g₁ g₂ =
      ω (g₁ * g₂ * K.k x, (K.transitionElement g₂ x : G)⁻¹,
          (K.transitionElement g₁ (g₂ • x) : G)⁻¹) *
          ψ (K.transitionElement g₁ (g₂ • x), K.transitionElement g₂ x) /
        (ω (g₁, g₂ * K.k x, (K.transitionElement g₂ x : G)⁻¹) * ω (g₁, g₂, K.k x)) := by
  rw [reconstructedLSymbol, Equiv.symm_apply_apply]

/-- Equation (20) splits additively as its `ψ = 1` part plus the permutation two-cochain
induced by `ψ`. -/
theorem reconstructedLSymbol_eq_add (K : StabilizerRepresentatives G X x₀)
    (ω : G × G × G → ℂˣ) (ψ : ScalarCocycle (MulAction.stabilizer G x₀)) :
    K.reconstructedLSymbol ω ψ = K.reconstructedLSymbol ω 1 + K.inducedLSymbol ψ := by
  apply twoCochainEquiv.symm.injective
  funext x g h
  rw [twoCochainEquiv_symm_add]
  simp only [twoCochainEquiv_symm_reconstructedLSymbol, twoCochainEquiv_symm_inducedLSymbol,
    Pi.one_apply, mul_one, div_eq_mul_inv]
  ac_rfl

/-- In a gauge in which `ω` is one on the stabilizer, the basepoint restriction of Equation (20)
is `ψ`. This is the identification `ψ = L|_H` of arXiv:2203.12563, line 747, with the
trivializing two-cochain equal to one. -/
theorem reconstructedLSymbol_base (K : StabilizerRepresentatives G X x₀)
    {ω : G × G × G → ℂˣ} (hH : ∀ a b c : MulAction.stabilizer G x₀, ω (a, b, c) = 1)
    (ψ : ScalarCocycle (MulAction.stabilizer G x₀)) (a b : MulAction.stabilizer G x₀) :
    twoCochainEquiv.symm (K.reconstructedLSymbol ω ψ) x₀ (a : G) (b : G) = ψ (a, b) := by
  have hb : (b : G) • x₀ = x₀ := MulAction.mem_stabilizer_iff.mp b.property
  simp only [twoCochainEquiv_symm_reconstructedLSymbol, hb, transitionElement_stabilizer, K.k_x₀,
    mul_one]
  have h₁ := hH (a * b) b⁻¹ a⁻¹
  have h₂ := hH a b b⁻¹
  have h₃ := hH a b 1
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, OneMemClass.coe_one] at h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  simp

/-- The four-term three-cocycle identity behind the compatibility of Equation (20). Here
`p = k_x`, and `a = t_k(k,x)`, `b = t_k(h,k • x)`, `c = t_k(g,hk • x)`, so that
`k_(k • x) = k p a⁻¹`. Four instances of the three-cocycle equation, at `(g,h,k,p)`,
`(g,h,kp,a⁻¹)`, `(g,hkp,a⁻¹,b⁻¹)` and `(ghkp,a⁻¹,b⁻¹,c⁻¹)`, together with
`ω(a⁻¹,b⁻¹,c⁻¹) = 1`, give the compatibility equation. -/
private theorem reconstruction_core {ω : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) (g h k p a b c : G)
    (habc : ω (a⁻¹, b⁻¹, c⁻¹) = 1) :
    ω (g * (h * (k * p)), a⁻¹ * b⁻¹, c⁻¹) /
          (ω (g, h * (k * p), a⁻¹ * b⁻¹) * ω (g, h * k, p)) *
        (ω (h * (k * p), a⁻¹, b⁻¹) / (ω (h, k * p, a⁻¹) * ω (h, k, p))) =
      ω (g, h, k) *
          (ω (g * (h * (k * (p * a⁻¹))), b⁻¹, c⁻¹) /
            (ω (g, h * (k * (p * a⁻¹)), b⁻¹) * ω (g, h, k * (p * a⁻¹)))) *
        (ω (g * (h * (k * p)), a⁻¹, b⁻¹ * c⁻¹) /
          (ω (g * h, k * p, a⁻¹) * ω (g * h, k, p))) := by
  have hw := (isMulCocycle₃_iff ω).1 hω
  have h₁ := hw g h k p
  have h₂ := hw g h (k * p) a⁻¹
  have h₃ := hw g (h * (k * p)) a⁻¹ b⁻¹
  have h₄ := hw (g * (h * (k * p))) a⁻¹ b⁻¹ c⁻¹
  simp only [mul_assoc] at h₁ h₂ h₃ h₄
  rw [← div_eq_one]
  calc
    _ = ω (g * h, k, p) * ω (g, h, k * p) /
            (ω (g, h, k) * (ω (g, h * k, p) * ω (h, k, p))) *
          (ω (g * h, k * p, a⁻¹) * ω (g, h, k * (p * a⁻¹)) /
            (ω (g, h, k * p) * (ω (g, h * (k * p), a⁻¹) * ω (h, k * p, a⁻¹)))) /
          ((ω (g * (h * (k * p)), a⁻¹, b⁻¹) * ω (g, h * (k * p), a⁻¹ * b⁻¹) /
              (ω (g, h * (k * p), a⁻¹) * (ω (g, h * (k * (p * a⁻¹)), b⁻¹) *
                ω (h * (k * p), a⁻¹, b⁻¹)))) *
            (ω (g * (h * (k * (p * a⁻¹))), b⁻¹, c⁻¹) *
                ω (g * (h * (k * p)), a⁻¹, b⁻¹ * c⁻¹) /
              (ω (g * (h * (k * p)), a⁻¹, b⁻¹) *
                (ω (g * (h * (k * p)), a⁻¹ * b⁻¹, c⁻¹) *
                ω (a⁻¹, b⁻¹, c⁻¹))))) / ω (a⁻¹, b⁻¹, c⁻¹) := by
      apply Units.ext
      push_cast
      field_simp
    _ = 1 := by rw [h₁, h₂, h₃, h₄, habc]; simp

/-- **Compatibility of Equation (20) with `ψ = 1`.** If `ω` is a three-cocycle equal to one
at every triple of stabilizer elements, the permutation two-cochain of arXiv:2203.12563,
Equation (20), with `ψ = 1` satisfies `d₂₃ F = constCochain ω` (`pentagongroups`, line 715).
No normalization of `ω` is needed. -/
theorem reconstructedLSymbol_one_d₂₃ (K : StabilizerRepresentatives G X x₀)
    {ω : G × G × G → ℂˣ} (hω : groupCohomology.IsMulCocycle₃ ω)
    (hH : ∀ a b c : MulAction.stabilizer G x₀, ω (a, b, c) = 1) :
    groupCohomology.d₂₃ (representation G X ℂˣ) (K.reconstructedLSymbol ω 1) =
      constCochain (G := G) (X := X) ω := by
  rw [d₂₃_eq_constCochain_iff]
  intro x g h k
  have habc := hH (K.transitionElement k x)⁻¹ (K.transitionElement h (k • x))⁻¹
    (K.transitionElement g (h • k • x))⁻¹
  have hq : K.k (k • x) = k * (K.k x * (K.transitionElement k x : G)⁻¹) := by
    simp [coe_transitionElement, mul_assoc]
  simp only [twoCochainEquiv_symm_reconstructedLSymbol, Pi.one_apply, mul_one,
    K.transitionElement_mul, mul_smul, Subgroup.coe_mul, mul_inv_rev, mul_assoc, hq,
    Subgroup.coe_inv] at habc ⊢
  generalize (K.transitionElement k x : G) = a at habc ⊢
  generalize (K.transitionElement h (k • x) : G) = b at habc ⊢
  generalize (K.transitionElement g (h • k • x) : G) = c at habc ⊢
  simpa only [mul_assoc] using reconstruction_core hω g h k (K.k x) a b c habc

/-- **Compatibility of Equation (20).** If `ω` is a three-cocycle equal to one at every triple
of stabilizer elements and `ψ` is a two-cocycle on the stabilizer, the permutation two-cochain
of arXiv:2203.12563, Equation (20) (lines 752--759), satisfies `d₂₃ F = constCochain ω`
(`pentagongroups`, line 715). The hypothesis `hH` is the gauge of the local fix recorded in the
module docstring. -/
theorem reconstructedLSymbol_d₂₃ (K : StabilizerRepresentatives G X x₀)
    {ω : G × G × G → ℂˣ} (hω : groupCohomology.IsMulCocycle₃ ω)
    (hH : ∀ a b c : MulAction.stabilizer G x₀, ω (a, b, c) = 1)
    {ψ : ScalarCocycle (MulAction.stabilizer G x₀)} (hψ : groupCohomology.IsMulCocycle₂ ψ) :
    groupCohomology.d₂₃ (representation G X ℂˣ) (K.reconstructedLSymbol ω ψ) =
      constCochain (G := G) (X := X) ω := by
  rw [reconstructedLSymbol_eq_add, map_add, K.reconstructedLSymbol_one_d₂₃ hω hH,
    K.inducedLSymbol_mem_cocycles₂ hψ, add_zero]

/-- **Equation (20) in an arbitrary gauge.** If a scalar two-cochain `β` makes `d₂₃ β * ω`
equal to one on the stabilizer, transporting Equation (20) for `d₂₃ β * ω` back by `β⁻¹` gives
a solution to `d₂₃ F = constCochain ω`. -/
theorem gauge_reconstructedLSymbol_d₂₃ (K : StabilizerRepresentatives G X x₀)
    {ω : G × G × G → ℂˣ} (hω : groupCohomology.IsMulCocycle₃ ω) (β : ScalarCocycle G)
    (hβ : ∀ a b c : MulAction.stabilizer G x₀,
      ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q)))
          ((a : G), (b : G), (c : G)))).toMul * ω ((a : G), (b : G), (c : G)) = 1)
    {ψ : ScalarCocycle (MulAction.stabilizer G x₀)} (hψ : groupCohomology.IsMulCocycle₂ ψ) :
    groupCohomology.d₂₃ (representation G X ℂˣ)
        (K.reconstructedLSymbol
          ((fun p ↦ ((scalarRepresentationEquiv G).symm
            (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
              (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))) p)).toMul) * ω) ψ +
          constCochain (G := G) (X := X) β⁻¹) =
      constCochain (G := G) (X := X) ω := by
  have hωβ : groupCohomology.IsMulCocycle₃
      ((fun p ↦ ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))) p)).toMul) * ω) :=
    isMulCocycle₃_mul (isMulCocycle₃_d₂₃ β) hω
  rw [map_add, K.reconstructedLSymbol_d₂₃ hωβ hβ hψ, d₂₃_constCochain, constCochain_mul]
  have hcancel :
      (fun p ↦ ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))) p)).toMul) *
      (fun p : G × G × G ↦
        β⁻¹ (p.2.1, p.2.2) / β⁻¹ (p.1 * p.2.1, p.2.2) *
          β⁻¹ (p.1, p.2.1 * p.2.2) / β⁻¹ (p.1, p.2.1)) = 1 := by
    funext ⟨g, h, k⟩
    simp only [Pi.mul_apply, Pi.one_apply]
    rw [d₂₃_toMul_apply]
    simp only [Pi.inv_apply]
    apply Units.ext; push_cast; field_simp
  rw [add_right_comm, ← constCochain_mul, hcancel, constCochain_one, zero_add]

/-- **Surjectivity for the trivial three-cochain.** Every permutation two-cocycle `R` differs
by a coboundary from the permutation two-cochain induced by its basepoint restriction
`ψ(a,b) = R^{x₀}_{a,b}`. The coboundary witness is
`c_{g,x} = R^{x₀}_{g,k_x} / R^{x₀}_{k_(g • x), t_k(g,x)}`.

This is the `ω = 1` case of the classification in arXiv:2203.12563, lines 749--759. -/
theorem sub_inducedLSymbol_mem_coboundaries₂ (K : StabilizerRepresentatives G X x₀)
    {R : G × G → representation G X ℂˣ}
    (hR : R ∈ groupCohomology.cocycles₂ (representation G X ℂˣ)) :
    R - K.inducedLSymbol (fun p ↦ twoCochainEquiv.symm R x₀ (p.1 : G) (p.2 : G)) ∈
      groupCohomology.coboundaries₂ (representation G X ℂˣ) := by
  refine ⟨oneCochainEquiv (fun g x ↦
      twoCochainEquiv.symm R x₀ g (K.k x) /
        twoCochainEquiv.symm R x₀ (K.k (g • x)) (K.transitionElement g x)), ?_⟩
  apply twoCochainEquiv.symm.injective
  funext x g h
  rw [twoCochainEquiv_symm_d₁₂, twoCochainEquiv_symm_sub, twoCochainEquiv_symm_inducedLSymbol]
  simp only [Equiv.symm_apply_apply]
  have hkx : K.k x • x₀ = x := K.k_smul_x₀ x
  have hfix : ∀ t : MulAction.stabilizer G x₀, (t : G) • x₀ = x₀ :=
    fun t ↦ MulAction.mem_stabilizer_iff.mp t.property
  have e₁ : h * K.k x = K.k (h • x) * K.transitionElement h x := by
    simp [coe_transitionElement, mul_assoc]
  have e₂ : g * K.k (h • x) = K.k (g • h • x) * K.transitionElement g (h • x) := by
    simp [coe_transitionElement, mul_assoc]
  have hRc := (mem_cocycles₂_iff_label R).1 hR
  have h₁ := hRc x₀ g h (K.k x)
  have h₂ := hRc x₀ g (K.k (h • x)) (K.transitionElement h x)
  have h₃ := hRc x₀ (K.k (g • h • x)) (K.transitionElement g (h • x))
    (K.transitionElement h x)
  rw [hkx, e₁] at h₁
  rw [hfix, e₂] at h₂
  rw [hfix] at h₃
  simp only [K.transitionElement_mul, mul_smul, Subgroup.coe_mul]
  generalize twoCochainEquiv.symm R x₀ g (K.k (h • x) * K.transitionElement h x) = A at h₁ h₂ ⊢
  generalize twoCochainEquiv.symm R x₀ (K.k (g • h • x) * K.transitionElement g (h • x))
    (K.transitionElement h x) = F at h₂ h₃ ⊢
  generalize twoCochainEquiv.symm R x g h = T at h₁ ⊢
  apply Units.ext
  have h₁' := congrArg Units.val h₁
  have h₂' := congrArg Units.val h₂
  have h₃' := congrArg Units.val h₃
  push_cast at h₁' h₂' h₃' ⊢
  field_simp
  linear_combination
    (((twoCochainEquiv.symm R x₀ (K.k (g • h • x)) (K.transitionElement g (h • x)) : ℂˣ) : ℂ) *
        ((twoCochainEquiv.symm R x₀ (K.k (h • x)) (K.transitionElement h x) : ℂˣ) : ℂ)) * h₁' -
      ((twoCochainEquiv.symm R x₀ h (K.k x) : ℂˣ) : ℂ) *
        ((twoCochainEquiv.symm R x₀ (K.k (g • h • x)) (K.transitionElement g (h • x)) : ℂˣ) : ℂ) *
          h₂' +
      ((twoCochainEquiv.symm R x₀ g (K.k (h • x)) : ℂˣ) : ℂ) *
        ((twoCochainEquiv.symm R x₀ h (K.k x) : ℂˣ) : ℂ) * h₃'

/-- **Transitivity of the `H²` action.** Let `F₀` satisfy `d₂₃ F₀ = constCochain ω`. A
permutation two-cochain `F` satisfies `d₂₃ F = constCochain ω` exactly when `F` differs by a
coboundary from `F₀ + K.inducedLSymbol ψ` for some two-cocycle `ψ` on the stabilizer. No
cocycle hypothesis on `ω` is needed.

This is the statement "the solutions of `L|_H` are a `𝒢`-torsor" of arXiv:2203.12563,
line 761, in the part asserting that any two solutions are related by an element of
`H²(H, ℂˣ)`. -/
theorem d₂₃_eq_const_iff_exists_sub_add_inducedLSymbol_mem_coboundaries₂
    (K : StabilizerRepresentatives G X x₀) {ω : G × G × G → ℂˣ}
    {F₀ : G × G → representation G X ℂˣ}
    (hF₀ : groupCohomology.d₂₃ (representation G X ℂˣ) F₀ = constCochain (G := G) (X := X) ω)
    (F : G × G → representation G X ℂˣ) :
    groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω ↔
      ∃ ψ : ScalarCocycle (MulAction.stabilizer G x₀), groupCohomology.IsMulCocycle₂ ψ ∧
        F - (F₀ + K.inducedLSymbol ψ) ∈
          groupCohomology.coboundaries₂ (representation G X ℂˣ) := by
  constructor
  · intro hF
    have hR : F - F₀ ∈ groupCohomology.cocycles₂ (representation G X ℂˣ) := by
      change groupCohomology.d₂₃ (representation G X ℂˣ) (F - F₀) = 0
      rw [map_sub, hF, hF₀, sub_self]
    refine ⟨_, isMulCocycle₂_restrict hR x₀, ?_⟩
    simpa only [sub_add_eq_sub_sub] using K.sub_inducedLSymbol_mem_coboundaries₂ hR
  · rintro ⟨ψ, hψ, c, hc⟩
    have hF : F = F₀ + K.inducedLSymbol ψ + groupCohomology.d₁₂ (representation G X ℂˣ) c := by
      rw [hc]
      abel
    rw [hF, map_add, map_add, hF₀, K.inducedLSymbol_mem_cocycles₂ hψ, add_zero]
    have hd0 : groupCohomology.d₂₃ (representation G X ℂˣ)
        (groupCohomology.d₁₂ (representation G X ℂˣ) c) = 0 :=
      groupCohomology.d₁₂_apply_mem_cocycles₂ c
    rw [hd0, add_zero]

/-- **Freeness of the `H²` action.** Adding the permutation two-cochains induced by two
stabilizer two-cochains to a fixed `F₀` yields coboundary-equivalent results exactly when the
two-cochains differ by a coboundary. On genuine cocycles, this is equality of their Mathlib
`H²` classes.

This is the part of arXiv:2203.12563, line 761, identifying distinct solutions with distinct
elements of `H²(H, ℂˣ)`. -/
theorem add_inducedLSymbol_sub_mem_coboundaries₂_iff (K : StabilizerRepresentatives G X x₀)
    (F₀ : G × G → representation G X ℂˣ)
    (ψ₁ ψ₂ : ScalarCocycle (MulAction.stabilizer G x₀)) :
    (F₀ + K.inducedLSymbol ψ₁) - (F₀ + K.inducedLSymbol ψ₂) ∈
        groupCohomology.coboundaries₂ (representation G X ℂˣ) ↔
      groupCohomology.IsMulCoboundary₂ (ψ₁ / ψ₂) := by
  rw [add_sub_add_left_eq_sub, K.isMulCoboundary₂_div_iff_inducedLSymbol_sub_mem_coboundaries₂]

/-- **Classification in a trivializing gauge.** If `ω` is a three-cocycle equal to one at every
triple of stabilizer elements, every solution `F` to `d₂₃ F = constCochain ω` differs by a
coboundary from Equation (20) for some two-cocycle `ψ` on the stabilizer.

Source: arXiv:2203.12563, lines 749--759. -/
theorem exists_sub_reconstructedLSymbol_mem_coboundaries₂ (K : StabilizerRepresentatives G X x₀)
    {ω : G × G × G → ℂˣ} (hω : groupCohomology.IsMulCocycle₃ ω)
    (hH : ∀ a b c : MulAction.stabilizer G x₀, ω (a, b, c) = 1)
    {F : G × G → representation G X ℂˣ}
    (hF : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω) :
    ∃ ψ : ScalarCocycle (MulAction.stabilizer G x₀), groupCohomology.IsMulCocycle₂ ψ ∧
      F - K.reconstructedLSymbol ω ψ ∈
        groupCohomology.coboundaries₂ (representation G X ℂˣ) := by
  obtain ⟨ψ, hψ, hcob⟩ :=
    (K.d₂₃_eq_const_iff_exists_sub_add_inducedLSymbol_mem_coboundaries₂
      (K.reconstructedLSymbol_one_d₂₃ hω hH) F).1 hF
  exact ⟨ψ, hψ, by rwa [K.reconstructedLSymbol_eq_add ω ψ]⟩

/-- **Classification in an arbitrary gauge.** If a scalar two-cochain `β` makes `d₂₃ β * ω`
equal to one on the stabilizer, then for every solution `F` to `d₂₃ F = constCochain ω`,
`F + constCochain β` differs by a coboundary from Equation (20) for `d₂₃ β * ω`. -/
theorem exists_add_constCochain_sub_reconstructedLSymbol_mem_coboundaries₂
    (K : StabilizerRepresentatives G X x₀) {ω : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) (β : ScalarCocycle G)
    (hβ : ∀ a b c : MulAction.stabilizer G x₀,
      ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q)))
          ((a : G), (b : G), (c : G)))).toMul * ω ((a : G), (b : G), (c : G)) = 1)
    {F : G × G → representation G X ℂˣ}
    (hF : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω) :
    ∃ ψ : ScalarCocycle (MulAction.stabilizer G x₀), groupCohomology.IsMulCocycle₂ ψ ∧
      (F + constCochain (G := G) (X := X) β) -
        K.reconstructedLSymbol
          ((fun p ↦ ((scalarRepresentationEquiv G).symm
            (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
              (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))) p)).toMul) * ω) ψ ∈
        groupCohomology.coboundaries₂ (representation G X ℂˣ) := by
  have hωβ : groupCohomology.IsMulCocycle₃
      ((fun p ↦ ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))) p)).toMul) * ω) :=
    isMulCocycle₃_mul (isMulCocycle₃_d₂₃ β) hω
  have hFβ : groupCohomology.d₂₃ (representation G X ℂˣ)
      (F + constCochain (G := G) (X := X) β) =
      constCochain (G := G) (X := X)
        ((fun p ↦ ((scalarRepresentationEquiv G).symm
          (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
            (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))) p)).toMul) * ω) := by
    have h := d₂₃_add_constCochain_sub_d₁₂ hF β 0
    simpa only [map_zero, sub_zero] using h
  exact K.exists_sub_reconstructedLSymbol_mem_coboundaries₂ hωβ hβ hFβ

/-- The coboundary classes of permutation two-cochains solving `d₂₃ F = constCochain ω`, with
the scalar two-cochain held fixed as in arXiv:2203.12563, line 761. -/
def solutionSetoid (ω : G × G × G → ℂˣ) :
    Setoid {F : G × G → representation G X ℂˣ //
      groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω} where
  r F₁ F₂ := F₁.val - F₂.val ∈ groupCohomology.coboundaries₂ (representation G X ℂˣ)
  iseqv :=
    ⟨fun F ↦ by simpa only [sub_self] using (groupCohomology.coboundaries₂ _).zero_mem,
     fun h ↦ by simpa only [neg_sub] using (groupCohomology.coboundaries₂ _).neg_mem h,
     fun h₁₂ h₂₃ ↦ by
      simpa only [sub_add_sub_cancel] using
        (groupCohomology.coboundaries₂ _).add_mem h₁₂ h₂₃⟩

/-! ### The torsor under Mathlib's group cohomology

The action of `H²(H, ℂˣ)` and the torsor bijection are stated for Mathlib's
`groupCohomology.H2` for the trivial action of the stabilizer on `ℂˣ`. Privately, a class is
handled through the stabilizer cocycles representing it: the quotient of the cocycles by
equality of classes is identified with `H²(H, ℂˣ)` by `Setoid.quotientKerEquivOfSurjective`. -/

/-- The class in Mathlib's `H²(H, ℂˣ)` of a two-cocycle on the stabilizer. -/
private noncomputable def cocycleClass
    (ψ : {ψ : ScalarCocycle (MulAction.stabilizer G x₀) // groupCohomology.IsMulCocycle₂ ψ}) :
    groupCohomology.H2 (Rep.ofMulDistribMulAction (MulAction.stabilizer G x₀) ℂˣ) :=
  groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂ ψ.property)

private theorem cocycleClass_surjective :
    Function.Surjective (cocycleClass (G := G) (x₀ := x₀)) := fun a ↦ by
  obtain ⟨ψ, hψ, h⟩ := ScalarCocycle.exists_H2π_eq a
  exact ⟨⟨ψ, hψ⟩, h⟩

private theorem cocycleClass_eq_iff
    (ψ₁ ψ₂ : {ψ : ScalarCocycle (MulAction.stabilizer G x₀) // groupCohomology.IsMulCocycle₂ ψ}) :
    cocycleClass ψ₁ = cocycleClass ψ₂ ↔ groupCohomology.IsMulCoboundary₂ (ψ₁.val / ψ₂.val) :=
  H2π_eq_iff_isMulCoboundary₂_div ψ₁.property ψ₂.property

/-- Stabilizer cocycles modulo equality of classes, identified with `H²(H, ℂˣ)`. -/
private noncomputable def quotientEquivH2 :
    Quotient (Setoid.ker (cocycleClass (G := G) (x₀ := x₀))) ≃
      groupCohomology.H2 (Rep.ofMulDistribMulAction (MulAction.stabilizer G x₀) ℂˣ) :=
  Setoid.quotientKerEquivOfSurjective _ cocycleClass_surjective

private theorem quotientEquivH2_symm_cocycleClass
    (ψ : {ψ : ScalarCocycle (MulAction.stabilizer G x₀) // groupCohomology.IsMulCocycle₂ ψ}) :
    (quotientEquivH2 (G := G) (x₀ := x₀)).symm (cocycleClass ψ) = Quotient.mk _ ψ :=
  (Equiv.symm_apply_eq _).2 rfl

/-- The bijection from stabilizer cocycles modulo equality of classes onto the solution classes,
sending the class of `ψ` to the class of `F₀ + L[ψ]`. The public statement is
`h2EquivSolutionClasses`, on Mathlib's `groupCohomology.H2`. -/
private noncomputable def concreteH2EquivSolutionClasses (K : StabilizerRepresentatives G X x₀)
    {ω : G × G × G → ℂˣ} {F₀ : G × G → representation G X ℂˣ}
    (hF₀ : groupCohomology.d₂₃ (representation G X ℂˣ) F₀ = constCochain (G := G) (X := X) ω) :
    Quotient (Setoid.ker (cocycleClass (G := G) (x₀ := x₀))) ≃
      Quotient (solutionSetoid (X := X) ω) :=
  Equiv.ofBijective
    (Quotient.map (sa := Setoid.ker cocycleClass) (sb := solutionSetoid ω)
      (fun ψ ↦ ⟨F₀ + K.inducedLSymbol ψ.val, by
        rw [map_add, hF₀, K.inducedLSymbol_mem_cocycles₂ ψ.property, add_zero]⟩)
      (fun _ _ h ↦ (K.add_inducedLSymbol_sub_mem_coboundaries₂_iff F₀ _ _).2
        ((cocycleClass_eq_iff _ _).1 h)))
    ⟨by
      rintro ⟨ψ₁⟩ ⟨ψ₂⟩ h
      exact Quotient.sound ((cocycleClass_eq_iff _ _).2
        ((K.add_inducedLSymbol_sub_mem_coboundaries₂_iff F₀ _ _).1 (Quotient.exact h))),
    by
      rintro ⟨F⟩
      obtain ⟨ψ, hψ, hcob⟩ :=
        (K.d₂₃_eq_const_iff_exists_sub_add_inducedLSymbol_mem_coboundaries₂ hF₀ F.val).1 F.property
      refine ⟨Quotient.mk _ ⟨ψ, hψ⟩, Quotient.sound ?_⟩
      change (F₀ + K.inducedLSymbol ψ) - F.val ∈
        groupCohomology.coboundaries₂ (representation G X ℂˣ)
      simpa only [neg_sub] using (groupCohomology.coboundaries₂ _).neg_mem hcob⟩

/-- The action of a class of stabilizer cocycles on coboundary classes of solutions,
`[ψ] · [F] = [F + L[ψ]]`, where `L[ψ]` is the induced permutation two-cochain. The public action
is `solutionAddAction`, of Mathlib's `groupCohomology.H2`. -/
private noncomputable def solutionAction (K : StabilizerRepresentatives G X x₀)
    {ω : G × G × G → ℂˣ} :
    Quotient (Setoid.ker (cocycleClass (G := G) (x₀ := x₀))) →
      Quotient (solutionSetoid (X := X) ω) → Quotient (solutionSetoid (X := X) ω) :=
  Quotient.map₂ (sa := Setoid.ker cocycleClass) (sb := solutionSetoid ω)
    (sc := solutionSetoid ω)
    (fun ψ F ↦ ⟨F.val + K.inducedLSymbol ψ.val, by
      rw [map_add, F.property, K.inducedLSymbol_mem_cocycles₂ ψ.property, add_zero]⟩)
    (by
      rintro ψ₁ ψ₂ hψ F₁ F₂ hF
      have hψ' := (K.isMulCoboundary₂_div_iff_inducedLSymbol_sub_mem_coboundaries₂ ψ₁.val ψ₂.val).1
        ((cocycleClass_eq_iff _ _).1 hψ)
      change (F₁.val + K.inducedLSymbol ψ₁.val) - (F₂.val + K.inducedLSymbol ψ₂.val) ∈
        groupCohomology.coboundaries₂ (representation G X ℂˣ)
      have heq : (F₁.val + K.inducedLSymbol ψ₁.val) - (F₂.val + K.inducedLSymbol ψ₂.val) =
          (F₁.val - F₂.val) + (K.inducedLSymbol ψ₁.val - K.inducedLSymbol ψ₂.val) := by abel
      rw [heq]
      exact (groupCohomology.coboundaries₂ _).add_mem hF hψ')

section GroupCohomology

variable {G X : Type} [Group G] [MulAction G X] {x₀ : X}

/-- The additive action of Mathlib's `H²(H, ℂˣ)`, for the trivial action of the stabilizer `H`
on `ℂˣ`, on coboundary classes of permutation two-cochains solving `d₂₃ F = constCochain ω`:
the class of a cocycle `ψ` sends the class of `F` to the class of `F + L[ψ]`. This is the
action of `𝒢 = H²(H, ℂˣ)` in arXiv:2203.12563, line 761.

It depends on the representatives `K`, which do not occur in the acted-on type, so it is not
registered as a global instance; install it locally with `letI := K.solutionAddAction ω`. -/
@[instance_reducible, no_expose]
noncomputable def solutionAddAction (K : StabilizerRepresentatives G X x₀)
    (ω : G × G × G → ℂˣ) :
    AddAction
      (groupCohomology.H2 (Rep.ofMulDistribMulAction (MulAction.stabilizer G x₀) ℂˣ))
      (Quotient (solutionSetoid (X := X) ω)) where
  vadd a c := K.solutionAction (quotientEquivH2.symm a) c
  zero_vadd c := by
    induction c using Quotient.ind with
    | _ F =>
      have h1 : groupCohomology.IsMulCocycle₂
          (1 : ScalarCocycle (MulAction.stabilizer G x₀)) :=
        fun _ _ _ ↦ rfl
      change K.solutionAction (quotientEquivH2.symm 0) _ = _
      rw [← ScalarCocycle.H2π_one h1,
        show groupCohomology.H2π _ _ = cocycleClass ⟨_, h1⟩ from rfl,
        quotientEquivH2_symm_cocycleClass]
      refine congrArg (Quotient.mk _) (Subtype.ext ?_)
      apply twoCochainEquiv.symm.injective
      funext x g h
      rw [twoCochainEquiv_symm_add, twoCochainEquiv_symm_inducedLSymbol]
      exact mul_one _
  add_vadd a b c := by
    obtain ⟨α, rfl⟩ := cocycleClass_surjective a
    obtain ⟨β, rfl⟩ := cocycleClass_surjective b
    induction c using Quotient.ind with | _ F =>
    have hαβ : groupCohomology.IsMulCocycle₂ (α.val * β.val) := by
      apply (isMulCocycle₂_iff _).mpr
      intro g h k
      simp only [Pi.mul_apply]
      rw [mul_mul_mul_comm, (isMulCocycle₂_iff _).mp α.property g h k,
        (isMulCocycle₂_iff _).mp β.property g h k, mul_mul_mul_comm]
    have hadd : cocycleClass α + cocycleClass β = cocycleClass ⟨_, hαβ⟩ := by
      rw [cocycleClass, cocycleClass, cocycleClass, ← map_add]
      rfl
    change K.solutionAction _ _ = K.solutionAction _ (K.solutionAction _ _)
    rw [hadd, quotientEquivH2_symm_cocycleClass, quotientEquivH2_symm_cocycleClass,
      quotientEquivH2_symm_cocycleClass]
    refine congrArg (Quotient.mk _) (Subtype.ext ?_)
    apply twoCochainEquiv.symm.injective
    funext x g h
    simp only [twoCochainEquiv_symm_add, twoCochainEquiv_symm_inducedLSymbol, Pi.mul_apply]
    ac_rfl

/-- **The torsor of solutions.** A base solution `F₀` to `d₂₃ F₀ = constCochain ω` determines a
bijection from Mathlib's `H²(H, ℂˣ)`, for the trivial action of the stabilizer `H` on `ℂˣ`, onto
the coboundary classes of solutions, sending the class of `ψ` to the class of `F₀ + L[ψ]`,
where `L[ψ]` is the induced permutation two-cochain. This is the torsor statement with the base
point `F₀`: the action of `H²(H, ℂˣ)` by addition of induced two-cochains is free and
transitive on solution classes.

Source: arXiv:2203.12563, line 761. -/
@[no_expose]
noncomputable def h2EquivSolutionClasses (K : StabilizerRepresentatives G X x₀)
    {ω : G × G × G → ℂˣ} {F₀ : G × G → representation G X ℂˣ}
    (hF₀ : groupCohomology.d₂₃ (representation G X ℂˣ) F₀ = constCochain (G := G) (X := X) ω) :
    groupCohomology.H2 (Rep.ofMulDistribMulAction (MulAction.stabilizer G x₀) ℂˣ) ≃
      Quotient (solutionSetoid (X := X) ω) :=
  quotientEquivH2.symm.trans (K.concreteH2EquivSolutionClasses hF₀)

/-- The bijection `h2EquivSolutionClasses` sends the class of a stabilizer cocycle `ψ` to the
class of `F₀ + L[ψ]`. -/
theorem h2EquivSolutionClasses_H2π (K : StabilizerRepresentatives G X x₀)
    {ω : G × G × G → ℂˣ} {F₀ : G × G → representation G X ℂˣ}
    (hF₀ : groupCohomology.d₂₃ (representation G X ℂˣ) F₀ = constCochain (G := G) (X := X) ω)
    {ψ : ScalarCocycle (MulAction.stabilizer G x₀)} (hψ : groupCohomology.IsMulCocycle₂ ψ) :
    K.h2EquivSolutionClasses hF₀
        (groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂ hψ)) =
      Quotient.mk (solutionSetoid ω) ⟨F₀ + K.inducedLSymbol ψ, by
        rw [map_add, hF₀, K.inducedLSymbol_mem_cocycles₂ hψ, add_zero]⟩ := by
  change K.concreteH2EquivSolutionClasses hF₀ (quotientEquivH2.symm (cocycleClass ⟨ψ, hψ⟩)) = _
  rw [quotientEquivH2_symm_cocycleClass]
  rfl

/-- The torsor bijection based at `F₀` is the orbit map of the class of `F₀` under
`solutionAddAction`. -/
theorem h2EquivSolutionClasses_apply (K : StabilizerRepresentatives G X x₀)
    {ω : G × G × G → ℂˣ} {F₀ : G × G → representation G X ℂˣ}
    (hF₀ : groupCohomology.d₂₃ (representation G X ℂˣ) F₀ = constCochain (G := G) (X := X) ω)
    (a : groupCohomology.H2 (Rep.ofMulDistribMulAction (MulAction.stabilizer G x₀) ℂˣ)) :
    letI := K.solutionAddAction ω
    K.h2EquivSolutionClasses hF₀ a = a +ᵥ Quotient.mk (solutionSetoid ω) ⟨F₀, hF₀⟩ := by
  let _ := K.solutionAddAction ω
  obtain ⟨ψ, rfl⟩ := cocycleClass_surjective a
  rw [cocycleClass, h2EquivSolutionClasses_H2π (hψ := ψ.property)]
  change _ = K.solutionAction (quotientEquivH2.symm (cocycleClass ψ)) _
  rw [quotientEquivH2_symm_cocycleClass]
  rfl

/-- **The torsor of solutions under Mathlib's group cohomology.** The additive action of
`H²(H, ℂˣ)` on coboundary classes of solutions to `d₂₃ F = constCochain ω` is free and
transitive: for any two classes exactly one cohomology class carries the first to the second.

Source: arXiv:2203.12563, line 761, "the solutions of `L|_H` are a `𝒢`-torsor" with
`𝒢 = H²(H, ℂˣ)`, for classes modulo `groupCohomology.coboundaries₂` with the scalar
two-cochain fixed. -/
theorem existsUnique_vadd_eq (K : StabilizerRepresentatives G X x₀)
    {ω : G × G × G → ℂˣ} (c₁ c₂ : Quotient (solutionSetoid (X := X) ω)) :
    letI := K.solutionAddAction ω
    ∃! a : groupCohomology.H2 (Rep.ofMulDistribMulAction (MulAction.stabilizer G x₀) ℂˣ),
      a +ᵥ c₁ = c₂ := by
  let _ := K.solutionAddAction ω
  induction c₁ using Quotient.ind with | _ F₀ =>
  simp only [← K.h2EquivSolutionClasses_apply F₀.property]
  exact (K.h2EquivSolutionClasses F₀.property).bijective.existsUnique c₂

end GroupCohomology

end StabilizerRepresentatives
