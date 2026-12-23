/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import QICLean.Algebra.Cohomology.PermutationCochains
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import QICLean.Algebra.Cohomology.LSymbol

/-!
# Block independence for permutation-coefficient two-cochains

This file formalizes the scalar L-symbol form of arXiv:2502.20257, Proposition
`prop:technical01` (lines 6965–7027), directly on Mathlib's permutation-coefficient two-cochains
`F : G × G → PermutationCochains.representation G X ℂˣ`. The source calls the points of `X`
blocks; a two-cochain `F` is block independent when the factors `ellˣ_{a,b;g}` do not depend on
the point `x`, and the names below keep that terminology. No finiteness, transitivity, or
cocyclicity assumption is used.

The proof first factors a block-independent cochain with `d₂₃ F = constCochain ω` as
`Lˣ_{g,h} = A(g,h) q(x)`. Compatibility then shows that `q(g • x) / q(x)` is a character. The
resulting forward gauge multiplier is `F`, so the inverse gauges trivialize `F`.

**Local fixes (source algebra):** See
`docs/paper-gaps/fbc25_block_independence_reciprocal_errors.tex`. In `prop:technical01`, line
6990 needs `γ_h` in the second denominator factor; line 6996 requires division by `ell_{g,h;h}`;
line 7016 therefore contains its reciprocal; and the displayed factor is a forward gauge
multiplier, whose inverse gauges trivialize `F`.

## Main definitions

* `PermutationCochains.ell`: the scalar factor `ellˣ_{a,b;g}`.
* `PermutationCochains.IsBlockIndependentEll`, `IsBlockConstant`, and `IsTrivialEll`:
  the three raw conditions.
* `PermutationCochains.HasTrivialGauge`, `HasBlockConstantGauge`, `HasTrivialEllGauge`, and
  `IsBlockIndependent`: the four gauge-existential formulations underlying the scalar core of
  `prop:technical01`.

## Main results

* `PermutationCochains.factorization_of_isBlockIndependentEll`: corrected factorization.
* `PermutationCochains.relativeCharacter_mul`: the relative scalar is a character.
* `PermutationCochains.gauge_inv_eq_zero_of_isBlockIndependentEll`: explicit inverse gauges
  trivialize a block-independent cochain with `d₂₃ F = constCochain ω`.
* `PermutationCochains.hasTrivialGauge_iff_*`: the four scalar conditions are equivalent.
* `PermutationCochains.hasTrivialGauge_tfae`: the four scalar conditions, listed in the order
  of `prop:technical01`, are equivalent.

The fourth condition of the source is stated there for the data producing the L-symbol;
here it is the corresponding condition on the permutation two-cochain itself.
-/

@[expose] public section

namespace PermutationCochains

variable {G : Type} {X : Type*} [Group G] [MulAction G X]

/-- The scalar factor
`ellˣ_{a,b;g} = Lˣ_{ag,g⁻¹b} / Lˣ_{a,b}` from arXiv:2502.20257, Appendix `app:block_indep`. -/
def ell (F : G × G → representation G X ℂˣ) (x : X) (a b g : G) : ℂˣ :=
  twoCochainEquiv.symm F x (a * g) (g⁻¹ * b) / twoCochainEquiv.symm F x a b

/-- The raw block-independence condition for `ell`, before choosing a gauge. This is the scalar
condition preceding arXiv:2502.20257, `prop:technical01`. -/
def IsBlockIndependentEll (F : G × G → representation G X ℂˣ) : Prop :=
  ∀ x y a b g, ell F x a b g = ell F y a b g

/-- A permutation two-cochain is block-constant when its label coordinates do not depend on
the point `x`. This is the raw scalar condition underlying item 2 of arXiv:2502.20257,
`prop:technical01`. -/
def IsBlockConstant (F : G × G → representation G X ℂˣ) : Prop :=
  ∀ x y g h, twoCochainEquiv.symm F x g h = twoCochainEquiv.symm F y g h

/-- The raw condition that every scalar factor `ellˣ_{a,b;g}` is one. This is the raw scalar
condition underlying item 3 of arXiv:2502.20257, `prop:technical01`, before choosing a
gauge. -/
def IsTrivialEll (F : G × G → representation G X ℂˣ) : Prop :=
  ∀ x a b g, ell F x a b g = 1

/-- The scalar formulation underlying item 1 of arXiv:2502.20257, `prop:technical01`: some
joint scalar gauge trivializes `F`. -/
def HasTrivialGauge (F : G × G → representation G X ℂˣ) : Prop :=
  ∃ (β : G × G → ℂˣ) (c : G → representation G X ℂˣ),
    F + constCochain (G := G) (X := X) β - groupCohomology.d₁₂ (representation G X ℂˣ) c = 0

/-- The scalar formulation underlying item 2 of arXiv:2502.20257, `prop:technical01`: some
joint scalar gauge makes `F` block-constant. -/
def HasBlockConstantGauge (F : G × G → representation G X ℂˣ) : Prop :=
  ∃ (β : G × G → ℂˣ) (c : G → representation G X ℂˣ),
    IsBlockConstant
      (F + constCochain (G := G) (X := X) β - groupCohomology.d₁₂ (representation G X ℂˣ) c)

/-- The scalar formulation underlying item 3 of arXiv:2502.20257, `prop:technical01`: some
joint scalar gauge makes every `ell` equal to one. -/
def HasTrivialEllGauge (F : G × G → representation G X ℂˣ) : Prop :=
  ∃ (β : G × G → ℂˣ) (c : G → representation G X ℂˣ),
    IsTrivialEll
      (F + constCochain (G := G) (X := X) β - groupCohomology.d₁₂ (representation G X ℂˣ) c)

/-- Scalar block independence after a joint scalar gauge. This is the condition used by the
source proof of item 4 in arXiv:2502.20257, `prop:technical01`. -/
def IsBlockIndependent (F : G × G → representation G X ℂˣ) : Prop :=
  ∃ (β : G × G → ℂˣ) (c : G → representation G X ℂˣ),
    IsBlockIndependentEll
      (F + constCochain (G := G) (X := X) β - groupCohomology.d₁₂ (representation G X ℂˣ) c)

/-- Block-constant two-cochains have block-independent `ell`. -/
theorem IsBlockConstant.isBlockIndependentEll {F : G × G → representation G X ℂˣ}
    (hF : IsBlockConstant F) : IsBlockIndependentEll F := by
  intro x y a b g
  simp only [ell]
  rw [hF x y, hF x y]

/-- Trivial `ell` is block-independent. -/
theorem IsTrivialEll.isBlockIndependentEll {F : G × G → representation G X ℂˣ}
    (hF : IsTrivialEll F) : IsBlockIndependentEll F := by
  intro x y a b g
  rw [hF x, hF y]

/-- The zero permutation two-cochain is block-constant. -/
theorem isBlockConstant_zero : IsBlockConstant (0 : G × G → representation G X ℂˣ) := by
  intro x y g h
  simp

/-- The zero permutation two-cochain has trivial `ell`. -/
theorem isTrivialEll_zero : IsTrivialEll (0 : G × G → representation G X ℂˣ) := by
  intro x a b g
  simp [ell]

/-- The block-independent scalar factor, evaluated at a chosen base point. -/
def blockFactor (F : G × G → representation G X ℂˣ) (ω : G × G × G → ℂˣ) (x₀ : X)
    (g h : G) : ℂˣ :=
  (ω (g * h, 1, 1) * ell F x₀ g h h)⁻¹

/-- Corrected factorization of a compatible block-independent permutation two-cochain:
`Lˣ_{g,h} = A(g,h) Lˣ_{1,1}`, where `A(g,h) = (ω(gh,1,1) ell^{x₀}_{g,h;h})⁻¹`.

This is arXiv:2502.20257, `eq:Lfact`, with the division by `ell` required by its
definition. -/
theorem factorization_of_isBlockIndependentEll {F : G × G → representation G X ℂˣ}
    {ω : G × G × G → ℂˣ}
    (hCompat : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω)
    (hBI : IsBlockIndependentEll F) (x₀ x : X) (g h : G) :
    twoCochainEquiv.symm F x g h = blockFactor F ω x₀ g h * twoCochainEquiv.symm F x 1 1 := by
  have hRight := apply_right_one_of_d₂₃_eq_const hCompat x (g * h)
  calc
    twoCochainEquiv.symm F x g h =
        twoCochainEquiv.symm F x (g * h) 1 / ell F x g h h := by
      simp only [ell, inv_mul_cancel]
      simp [div_eq_mul_inv, mul_comm, mul_left_comm]
    _ = twoCochainEquiv.symm F x (g * h) 1 / ell F x₀ g h h := by rw [hBI x x₀]
    _ = blockFactor F ω x₀ g h * twoCochainEquiv.symm F x 1 1 := by
      rw [hRight]
      simp only [blockFactor, div_eq_mul_inv, mul_inv_rev]
      ac_rfl

/-- The relative scalar appearing in arXiv:2502.20257, `eq:defrho`. With the corrected
factorization it is `ρ(g) = (ell^{x₀}_{1,g;g} ω(g,1,1) ω(1,1,g))⁻¹`. -/
def relativeCharacter (F : G × G → representation G X ℂˣ) (ω : G × G × G → ℂˣ) (x₀ : X)
    (g : G) : ℂˣ :=
  (ell F x₀ 1 g g * ω (g, 1, 1) * ω (1, 1, g))⁻¹

/-- The relative scalar transports `Lˣ_{1,1}` along the action:
`L^{g • x}_{1,1} = ρ(g) Lˣ_{1,1}`.

This is arXiv:2502.20257, `eq:defrho`, with the reciprocal `ell` forced by the corrected
`eq:Lfact`. -/
theorem relativeCharacter_mul_base {F : G × G → representation G X ℂˣ}
    {ω : G × G × G → ℂˣ}
    (hCompat : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω)
    (hBI : IsBlockIndependentEll F) (x₀ x : X) (g : G) :
    twoCochainEquiv.symm F (g • x) 1 1 =
      relativeCharacter F ω x₀ g * twoCochainEquiv.symm F x 1 1 := by
  have hFactor := factorization_of_isBlockIndependentEll hCompat hBI x₀ x 1 g
  have hLeft := apply_left_one_of_d₂₃_eq_const hCompat x g
  rw [hLeft] at hFactor
  calc
    twoCochainEquiv.symm F (g • x) 1 1 =
        (blockFactor F ω x₀ 1 g * twoCochainEquiv.symm F x 1 1) / ω (1, 1, g) := by
      rw [← hFactor]
      simp [div_eq_mul_inv, mul_comm]
    _ = relativeCharacter F ω x₀ g * twoCochainEquiv.symm F x 1 1 := by
      simp only [blockFactor, relativeCharacter, one_mul]
      apply Units.ext; push_cast; field_simp

/-- The relative scalar is multiplicative, hence a one-dimensional character. No transitivity
or finiteness of the action is needed. -/
theorem relativeCharacter_mul {F : G × G → representation G X ℂˣ}
    {ω : G × G × G → ℂˣ}
    (hCompat : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω)
    (hBI : IsBlockIndependentEll F) (x₀ : X) (g h : G) :
    relativeCharacter F ω x₀ (g * h) =
      relativeCharacter F ω x₀ g * relativeCharacter F ω x₀ h := by
  have hgh := relativeCharacter_mul_base hCompat hBI x₀ x₀ (g * h)
  have hh := relativeCharacter_mul_base hCompat hBI x₀ x₀ h
  have hg := relativeCharacter_mul_base hCompat hBI x₀ (h • x₀) g
  have hEq : relativeCharacter F ω x₀ (g * h) * twoCochainEquiv.symm F x₀ 1 1 =
      relativeCharacter F ω x₀ g *
        (relativeCharacter F ω x₀ h * twoCochainEquiv.symm F x₀ 1 1) := by
    calc
      _ = twoCochainEquiv.symm F ((g * h) • x₀) 1 1 := hgh.symm
      _ = twoCochainEquiv.symm F (g • h • x₀) 1 1 := by rw [mul_smul]
      _ = relativeCharacter F ω x₀ g * twoCochainEquiv.symm F (h • x₀) 1 1 := hg
      _ = _ := by rw [hh]
  apply mul_right_cancel (b := twoCochainEquiv.symm F x₀ 1 1)
  simpa only [mul_assoc] using hEq

/-- The forward scalar two-cochain whose joint gauge multiplier equals `F`. -/
def factorFusionGauge (F : G × G → representation G X ℂˣ) (ω : G × G × G → ℂˣ) (x₀ : X) :
    G × G → ℂˣ :=
  fun p ↦ blockFactor F ω x₀ p.1 p.2 / relativeCharacter F ω x₀ p.2

/-- The forward permutation one-cochain whose joint gauge multiplier equals `F`. -/
def factorActionGauge (F : G × G → representation G X ℂˣ) : G → representation G X ℂˣ :=
  oneCochainEquiv (fun g x ↦ (twoCochainEquiv.symm F (g • x) 1 1)⁻¹)

/-- The corrected factorization is exactly a forward joint gauge multiplier: applying the
factor gauges to the zero permutation two-cochain produces `F`.

The inverse gauges, not these forward gauges, therefore trivialize `F`. -/
theorem gauge_zero_eq_of_isBlockIndependentEll {F : G × G → representation G X ℂˣ}
    {ω : G × G × G → ℂˣ}
    (hCompat : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω)
    (hBI : IsBlockIndependentEll F) (x₀ : X) :
    constCochain (G := G) (X := X) (factorFusionGauge F ω x₀) -
        groupCohomology.d₁₂ (representation G X ℂˣ) (factorActionGauge F) = F := by
  apply twoCochainEquiv.symm.injective
  funext x g h
  rw [twoCochainEquiv_symm_sub, twoCochainEquiv_symm_constCochain, twoCochainEquiv_symm_d₁₂]
  simp only [factorFusionGauge, factorActionGauge, Equiv.symm_apply_apply]
  rw [factorization_of_isBlockIndependentEll hCompat hBI x₀ x]
  rw [relativeCharacter_mul_base hCompat hBI x₀ x h]
  simp only [mul_smul]
  apply Units.ext; push_cast; field_simp

/-- Direct trivializing gauges for a block-independent permutation two-cochain. They are the
inverses of the forward factor gauges. -/
theorem gauge_inv_eq_zero_of_isBlockIndependentEll {F : G × G → representation G X ℂˣ}
    {ω : G × G × G → ℂˣ}
    (hCompat : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω)
    (hBI : IsBlockIndependentEll F) (x₀ : X) :
    F + constCochain (G := G) (X := X) (factorFusionGauge F ω x₀)⁻¹ -
        groupCohomology.d₁₂ (representation G X ℂˣ) (-factorActionGauge F) = 0 := by
  nth_rewrite 1 [← gauge_zero_eq_of_isBlockIndependentEll hCompat hBI x₀]
  rw [constCochain_inv, map_neg]
  abel

/-- A compatible block-independent permutation two-cochain admits a trivializing gauge. The
only set-theoretic assumption is that a base point exists. -/
theorem hasTrivialGauge_of_isBlockIndependentEll [Nonempty X]
    {F : G × G → representation G X ℂˣ} {ω : G × G × G → ℂˣ}
    (hCompat : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω)
    (hBI : IsBlockIndependentEll F) : HasTrivialGauge F :=
  let x₀ : X := Classical.choice ‹Nonempty X›
  ⟨(factorFusionGauge F ω x₀)⁻¹, -factorActionGauge F,
    gauge_inv_eq_zero_of_isBlockIndependentEll hCompat hBI x₀⟩

/-- At the scalar level, triviality implies block constancy. -/
theorem HasTrivialGauge.hasBlockConstantGauge {F : G × G → representation G X ℂˣ}
    (hF : HasTrivialGauge F) : HasBlockConstantGauge F := by
  obtain ⟨β, c, h⟩ := hF
  exact ⟨β, c, h ▸ isBlockConstant_zero⟩

/-- At the scalar level, triviality implies trivial `ell`. -/
theorem HasTrivialGauge.hasTrivialEllGauge {F : G × G → representation G X ℂˣ}
    (hF : HasTrivialGauge F) : HasTrivialEllGauge F := by
  obtain ⟨β, c, h⟩ := hF
  exact ⟨β, c, h ▸ isTrivialEll_zero⟩

/-- At the scalar level, block constancy implies block independence. -/
theorem HasBlockConstantGauge.isBlockIndependent {F : G × G → representation G X ℂˣ}
    (hF : HasBlockConstantGauge F) : IsBlockIndependent F := by
  obtain ⟨β, c, h⟩ := hF
  exact ⟨β, c, h.isBlockIndependentEll⟩

/-- At the scalar level, trivial `ell` implies block independence. -/
theorem HasTrivialEllGauge.isBlockIndependent {F : G × G → representation G X ℂˣ}
    (hF : HasTrivialEllGauge F) : IsBlockIndependent F := by
  obtain ⟨β, c, h⟩ := hF
  exact ⟨β, c, h.isBlockIndependentEll⟩

/-- For a permutation two-cochain with `d₂₃ F = constCochain ω`, scalar block independence
implies scalar gauge triviality. Compatibility is transported through the witnessing gauge and
the two gauges are then composed. -/
theorem IsBlockIndependent.hasTrivialGauge [Nonempty X]
    {F : G × G → representation G X ℂˣ} {ω : G × G × G → ℂˣ}
    (hCompat : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω)
    (hF : IsBlockIndependent F) : HasTrivialGauge F := by
  obtain ⟨β, c, hBI⟩ := hF
  obtain ⟨δ, e, hTriv⟩ :=
    hasTrivialGauge_of_isBlockIndependentEll (d₂₃_add_constCochain_sub_d₁₂ hCompat β c) hBI
  refine ⟨β * δ, c + e, ?_⟩
  rw [constCochain_mul, map_add]
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hTriv

/-- Scalar-core equivalence underlying items 1 and 2 of arXiv:2502.20257, `prop:technical01`. -/
theorem hasTrivialGauge_iff_hasBlockConstantGauge [Nonempty X]
    {F : G × G → representation G X ℂˣ} {ω : G × G × G → ℂˣ}
    (hCompat : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω) :
    HasTrivialGauge F ↔ HasBlockConstantGauge F :=
  ⟨HasTrivialGauge.hasBlockConstantGauge, fun h ↦ h.isBlockIndependent.hasTrivialGauge hCompat⟩

/-- Scalar-core equivalence underlying items 1 and 3 of arXiv:2502.20257, `prop:technical01`. -/
theorem hasTrivialGauge_iff_hasTrivialEllGauge [Nonempty X]
    {F : G × G → representation G X ℂˣ} {ω : G × G × G → ℂˣ}
    (hCompat : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω) :
    HasTrivialGauge F ↔ HasTrivialEllGauge F :=
  ⟨HasTrivialGauge.hasTrivialEllGauge, fun h ↦ h.isBlockIndependent.hasTrivialGauge hCompat⟩

/-- Scalar-core equivalence between gauge triviality and block-independent `ell` for a supplied
compatible permutation two-cochain, the scalar form of item 4 of arXiv:2502.20257,
`prop:technical01`. -/
theorem hasTrivialGauge_iff_isBlockIndependent [Nonempty X]
    {F : G × G → representation G X ℂˣ} {ω : G × G × G → ℂˣ}
    (hCompat : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω) :
    HasTrivialGauge F ↔ IsBlockIndependent F :=
  ⟨fun h ↦ h.hasBlockConstantGauge.isBlockIndependent,
    IsBlockIndependent.hasTrivialGauge hCompat⟩

/-- The four scalar gauge formulations of block independence are equivalent for a supplied
permutation two-cochain with `d₂₃ F = constCochain ω`, listed in the order of arXiv:2502.20257,
`prop:technical01` (lines 6975–6989): a gauge with `F = 0`; a gauge with `F` independent of
`x`; a gauge with all `ellˣ_{a,b;g} = 1`; and block independence. -/
theorem hasTrivialGauge_tfae [Nonempty X]
    {F : G × G → representation G X ℂˣ} {ω : G × G × G → ℂˣ}
    (hCompat : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω) :
    [HasTrivialGauge F, HasBlockConstantGauge F, HasTrivialEllGauge F,
      IsBlockIndependent F].TFAE := by
  tfae_have 1 ↔ 2 := hasTrivialGauge_iff_hasBlockConstantGauge hCompat
  tfae_have 1 ↔ 3 := hasTrivialGauge_iff_hasTrivialEllGauge hCompat
  tfae_have 1 ↔ 4 := hasTrivialGauge_iff_isBlockIndependent hCompat
  tfae_finish

end PermutationCochains
