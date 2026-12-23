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

/-!
# Explicit extension-to-gauge identity

The forward scalar calculation in arXiv:2502.20257, Proposition `prop:BI_psi`
(lines 7042–7064), for a genuine cocycle representative extending the chosen
stabilizer representative. The displayed action gauge is retained verbatim.

**Scope restriction (scalar representatives):** This is the calculation for a cocycle
representative, not the equivalence on cohomology classes (that is
`StabilizerRepresentatives.inducedLSymbol_isBlockIndependent_iff_H2π_mem_range_map_subtype`);
see
https://sirui-lu.com/TNLean/paper-gaps/fbc25_mpu_action_stabilizer_source_audit.pdf.
The corrected transition index is explained in
`docs/paper-gaps/fbc25_stabilizer_transition_index_typo.tex`.
-/

@[expose] public section

open ScalarCohomology PermutationCochains

variable {G : Type} {X : Type*} [Group G] [MulAction G X] {x₀ : X}

private theorem cocycle_transition_identity {Ψ : ScalarCocycle G}
    (hΨ : groupCohomology.IsMulCocycle₂ Ψ)
    (a b c u v : G) :
    Ψ (a⁻¹ * u * b, b⁻¹ * v * c) =
      Ψ (u, v) * (Ψ (a⁻¹, (u * v) * c) * Ψ (u * v, c) / (Ψ (1, 1) * Ψ (c, c⁻¹))) /
        ((Ψ (a⁻¹, u * b) * Ψ (u, b) / (Ψ (1, 1) * Ψ (b, b⁻¹))) *
          (Ψ (b⁻¹, v * c) * Ψ (v, c) / (Ψ (1, 1) * Ψ (c, c⁻¹)))) := by
  have hΨ := (isMulCocycle₂_iff _).mp hΨ
  have hr (g : G) : Ψ (g, 1) = Ψ (1, 1) := by
    have h := hΨ g 1 1
    simpa only [mul_one, mul_left_cancel_iff] using h
  have hl (g : G) : Ψ (1, g) = Ψ (1, 1) := by
    have h := hΨ 1 1 g
    simpa only [one_mul, mul_right_cancel_iff] using h.symm
  have hi : Ψ (b⁻¹, b) = Ψ (b, b⁻¹) := by
    have h := hΨ b b⁻¹ b
    simpa only [mul_inv_cancel, inv_mul_cancel, hr, hl, mul_comm, mul_right_cancel_iff] using h.symm
  have h₁ : Ψ (a⁻¹ * u * b, b⁻¹ * v * c) =
      Ψ (a⁻¹ * u * b, b⁻¹) * Ψ (a⁻¹ * u, v * c) / Ψ (b⁻¹, v * c) := by
    apply (eq_div_iff_mul_eq').2
    simpa [mul_assoc] using (hΨ (a⁻¹ * u * b) b⁻¹ (v * c)).symm
  have h₂ : Ψ (a⁻¹ * u * b, b⁻¹) =
      Ψ (1, 1) * Ψ (b, b⁻¹) / Ψ (a⁻¹ * u, b) := by
    apply (eq_div_iff_mul_eq').2
    simpa [mul_assoc, hr, hi] using hΨ (a⁻¹ * u * b) b⁻¹ b
  have h₃ : Ψ (a⁻¹ * u, v * c) =
      Ψ (a⁻¹, u * (v * c)) * Ψ (u, v * c) / Ψ (a⁻¹, u) := by
    exact eq_div_of_mul_eq'' (hΨ a⁻¹ u (v * c))
  have h₄ : Ψ (a⁻¹ * u, b) = Ψ (a⁻¹, u * b) * Ψ (u, b) / Ψ (a⁻¹, u) := by
    exact eq_div_of_mul_eq'' (hΨ a⁻¹ u b)
  have h₅ : Ψ (u, v * c) = Ψ (u, v) * Ψ (u * v, c) / Ψ (v, c) := by
    exact (eq_div_iff_mul_eq').2 (hΨ u v c).symm
  rw [h₁, h₂, h₃, h₄, h₅]
  simp only [← mul_assoc]
  apply Units.ext
  push_cast
  field_simp

namespace StabilizerRepresentatives

/-- The exact displayed gauge one-cochain in arXiv:2502.20257, `prop:BI_psi`, line 7054, as a
permutation one-cochain. No normalization of the cocycle is assumed. -/
def extensionActionGauge (K : StabilizerRepresentatives G X x₀) (Ψ : ScalarCocycle G) :
    G → representation G X ℂˣ :=
  oneCochainEquiv (fun g x ↦
    Ψ ((K.k (g • x))⁻¹, g * K.k x) * Ψ (g, K.k x) / (Ψ (1, 1) * Ψ (K.k x, (K.k x)⁻¹)))

/-- The explicit extension-to-gauge scalar identity in arXiv:2502.20257, `prop:BI_psi`,
lines 7047–7056, with the corrected transition elements. -/
theorem inducedLSymbol_eq_extensionActionGauge (K : StabilizerRepresentatives G X x₀)
    {ψ : ScalarCocycle (MulAction.stabilizer G x₀)} {Ψ : ScalarCocycle G}
    (hΨ : groupCohomology.IsMulCocycle₂ Ψ)
    (hext : ∀ a b : MulAction.stabilizer G x₀, Ψ ((a : G), (b : G)) = ψ (a, b)) :
    K.inducedLSymbol ψ =
      constCochain (G := G) (X := X) Ψ -
        groupCohomology.d₁₂ (representation G X ℂˣ) (K.extensionActionGauge Ψ) := by
  apply twoCochainEquiv.symm.injective
  funext x g₁ g₂
  rw [twoCochainEquiv_symm_inducedLSymbol, twoCochainEquiv_symm_sub,
    twoCochainEquiv_symm_constCochain, twoCochainEquiv_symm_d₁₂, ← hext]
  simp only [coe_transitionElement, extensionActionGauge, Equiv.symm_apply_apply, mul_smul]
  have h := cocycle_transition_identity hΨ (K.k (g₁ • g₂ • x)) (K.k (g₂ • x)) (K.k x) g₁ g₂
  rw [h]
  apply Units.ext
  push_cast
  field_simp

/-- Inverting the printed forward gauges trivializes the induced permutation two-cochain, the
forward implication of arXiv:2502.20257, `prop:BI_psi` at the representative level. -/
theorem inducedLSymbol_hasTrivialGauge_of_extension (K : StabilizerRepresentatives G X x₀)
    {ψ : ScalarCocycle (MulAction.stabilizer G x₀)} {Ψ : ScalarCocycle G}
    (hΨ : groupCohomology.IsMulCocycle₂ Ψ)
    (hext : ∀ a b : MulAction.stabilizer G x₀, Ψ ((a : G), (b : G)) = ψ (a, b)) :
    HasTrivialGauge (K.inducedLSymbol ψ) := by
  refine ⟨Ψ⁻¹, -(K.extensionActionGauge Ψ), ?_⟩
  rw [K.inducedLSymbol_eq_extensionActionGauge hΨ hext, constCochain_inv, map_neg]
  abel

end StabilizerRepresentatives
