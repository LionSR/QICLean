/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Cohomology.CocycleCohomology
public import QICLean.Algebra.Cohomology.StabilizerTransition
public import QICLean.Algebra.Cohomology.PermutationCochains
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar

/-!
# Permutation two-cochains induced from stabilizer cocycles

This file formalizes the `ω = 1` scalar specialization of arXiv:2203.12563, Equation (20),
directly on Mathlib's permutation-coefficient two-cochains
`G × G → PermutationCochains.representation G X ℂˣ`, using the corrected transition elements
from `StabilizerTransition`. The relation to the representation-theoretic statement of
arXiv:2502.20257, Lemma `lemma:h1h2` and Equations `eq:Lcocycle`, `eq:h1h2` (lines 7028–7042),
is recorded only at the scalar level.

For normalized representatives `k_x` and a scalar cocycle `ψ` on `H = Stab_G(x₀)`, define the
permutation two-cochain with label coordinates

`Lˣ_{g,h} = ψ(t_k(g,h • x), t_k(h,x))`.

The transition-product identity reduces `K.inducedLSymbol ψ ∈ groupCohomology.cocycles₂ _`
exactly to `groupCohomology.IsMulCocycle₂ ψ`. At the basepoint, the restriction to `H × H` is
`ψ`. A coboundary change of `ψ` becomes subtraction by `d₁₂ (K.inducedActionGauge φ)` where
`φ(t_k(g,x))⁻¹` is the induced permutation one-cochain.

No finiteness or normality assumption is used.
-/

@[expose] public section

open ScalarCohomology PermutationCochains

variable {G : Type} {X : Type*} [Group G] [MulAction G X] {x₀ : X}

namespace StabilizerRepresentatives

/-- The permutation two-cochain induced by a scalar two-cochain on the stabilizer of the
basepoint, with label coordinates `Lˣ_{g,h} = ψ(t_k(g,h • x), t_k(h,x))`. -/
def inducedLSymbol (K : StabilizerRepresentatives G X x₀)
    (ψ : ScalarCocycle (MulAction.stabilizer G x₀)) : G × G → representation G X ℂˣ :=
  twoCochainEquiv (fun x g h ↦ ψ (K.transitionElement g (h • x), K.transitionElement h x))

/-- Label-coordinate evaluation of `inducedLSymbol`. -/
@[simp]
theorem twoCochainEquiv_symm_inducedLSymbol (K : StabilizerRepresentatives G X x₀)
    (ψ : ScalarCocycle (MulAction.stabilizer G x₀)) (x : X) (g h : G) :
    twoCochainEquiv.symm (K.inducedLSymbol ψ) x g h =
      ψ (K.transitionElement g (h • x), K.transitionElement h x) := by
  rw [inducedLSymbol, Equiv.symm_apply_apply]

/-- A stabilizer two-cocycle induces a permutation two-cocycle in Mathlib's
`groupCohomology.cocycles₂ (representation G X ℂˣ)`. This is the `ω = 1` scalar specialization
of arXiv:2203.12563, Equation (20). -/
theorem inducedLSymbol_mem_cocycles₂ (K : StabilizerRepresentatives G X x₀)
    {ψ : ScalarCocycle (MulAction.stabilizer G x₀)} (hψ : groupCohomology.IsMulCocycle₂ ψ) :
    K.inducedLSymbol ψ ∈ groupCohomology.cocycles₂ (representation G X ℂˣ) := by
  rw [mem_cocycles₂_iff_label]
  intro x g h k
  simp only [twoCochainEquiv_symm_inducedLSymbol]
  rw [K.transitionElement_mul h k x, K.transitionElement_mul g h (k • x)]
  simpa only [smul_smul] using
    ((isMulCocycle₂_iff _).mp hψ (K.transitionElement g ((h * k) • x))
      (K.transitionElement h (k • x)) (K.transitionElement k x)).symm

/-- Restricting the induced permutation two-cochain to the basepoint and stabilizer arguments
recovers the original cocycle representative. -/
theorem inducedLSymbol_base (K : StabilizerRepresentatives G X x₀)
    (ψ : ScalarCocycle (MulAction.stabilizer G x₀))
    (h₁ h₂ : MulAction.stabilizer G x₀) :
    twoCochainEquiv.symm (K.inducedLSymbol ψ) x₀ (h₁ : G) (h₂ : G) = ψ (h₁, h₂) := by
  simp only [twoCochainEquiv_symm_inducedLSymbol]
  rw [show (h₂ : G) • x₀ = x₀ from MulAction.mem_stabilizer_iff.mp h₂.property]
  simp [K.transitionElement_stabilizer]

/-- A scalar one-cochain on the stabilizer determines the permutation one-cochain
`γ^x_g = φ(t_k(g,x))⁻¹`. -/
def inducedActionGauge (K : StabilizerRepresentatives G X x₀)
    (φ : MulAction.stabilizer G x₀ → ℂˣ) : G → representation G X ℂˣ :=
  oneCochainEquiv (fun g x ↦ (φ (K.transitionElement g x))⁻¹)

/-- The coboundary relation between stabilizer cocycles becomes subtraction by `d₁₂` of the
induced permutation one-cochain. -/
theorem inducedLSymbol_eq_sub_d₁₂ (K : StabilizerRepresentatives G X x₀)
    {ψ₁ ψ₂ : ScalarCocycle (MulAction.stabilizer G x₀)}
    (φ : MulAction.stabilizer G x₀ → ℂˣ)
    (hφ : ∀ a b, ψ₁ (a, b) = φ a * φ b * (φ (a * b))⁻¹ * ψ₂ (a, b)) :
    K.inducedLSymbol ψ₁ =
      K.inducedLSymbol ψ₂ -
        groupCohomology.d₁₂ (representation G X ℂˣ) (K.inducedActionGauge φ) := by
  apply twoCochainEquiv.symm.injective
  funext x g h
  rw [twoCochainEquiv_symm_sub, twoCochainEquiv_symm_d₁₂]
  simp only [twoCochainEquiv_symm_inducedLSymbol, inducedActionGauge, Equiv.symm_apply_apply]
  rw [hφ, K.transitionElement_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ac_rfl

/-- Two arbitrary stabilizer two-cochains differ by a coboundary exactly when their induced
permutation two-cochains differ by a coboundary in
`groupCohomology.coboundaries₂ (representation G X ℂˣ)`. -/
theorem isMulCoboundary₂_div_iff_inducedLSymbol_sub_mem_coboundaries₂
    (K : StabilizerRepresentatives G X x₀)
    (ψ₁ ψ₂ : ScalarCocycle (MulAction.stabilizer G x₀)) :
    groupCohomology.IsMulCoboundary₂ (ψ₁ / ψ₂) ↔
      K.inducedLSymbol ψ₁ - K.inducedLSymbol ψ₂ ∈
        groupCohomology.coboundaries₂ (representation G X ℂˣ) := by
  rw [isMulCoboundary₂_div_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨-(K.inducedActionGauge φ), ?_⟩
    rw [map_neg, K.inducedLSymbol_eq_sub_d₁₂ φ hφ]
    abel
  · rintro ⟨c, hc⟩
    refine ⟨fun h ↦ oneCochainEquiv.symm c (h : G) x₀, fun a b ↦ ?_⟩
    have hb : (b : G) • x₀ = x₀ := MulAction.mem_stabilizer_iff.mp b.property
    have hpt := congrFun (congrFun (congrFun (congrArg twoCochainEquiv.symm hc) x₀) (a : G)) (b : G)
    rw [twoCochainEquiv_symm_d₁₂, twoCochainEquiv_symm_sub, K.inducedLSymbol_base,
      K.inducedLSymbol_base, hb, ← Subgroup.coe_mul] at hpt
    rw [eq_div_iff_mul_eq'] at hpt
    rw [← hpt, div_eq_mul_inv]

end StabilizerRepresentatives
