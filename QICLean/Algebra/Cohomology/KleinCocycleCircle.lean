/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import QICLean.Algebra.Cohomology.KleinCocycleCompleteness

/-!
# Circle-valued degree-three cohomology and the Klein four-group classification

For a finite group with trivial coefficient action, the inclusion `U(1) ↪ ℂˣ` induces an
isomorphism `H³(G, U(1)) ≃+ H³(G, ℂˣ)` in algebraic group cohomology. The unit-modulus phase
`z ↦ z / ‖z‖` retracts `U(1) ↪ ℂˣ`, giving injectivity on `H³` for every group. For a finite
group, the logarithm of the radial residual `‖ω‖` of a `ℂˣ`-valued three-cocycle is a real
additive three-cocycle, which is trivialized by averaging over the fourth variable; exponentiating
gives surjectivity.

Transporting `QICLean.Algebra.Cohomology.KleinCocycleCompleteness` along this equivalence yields
the circle-valued classification of Garre-Rubio, Lootens, and Molnár (arXiv:2203.12563, Section 6,
`Papers/2203.12563/REsubmission.tex`, lines 1845–1852): `H³(ℤ₂ × ℤ₂, U(1)) ≃+ ℤ₂³`, with eight
`{±1}`-valued normalized representatives detected by the three order-two cyclic invariants (or, on
normalized cocycles, the three nonidentity diagonal values).

## Main definitions

* `ScalarCohomology.circleInclusionRepHom`: the inclusion `U(1) ↪ ℂˣ` on trivial representations.
* `ScalarCohomology.circleToComplexUnitsH3Equiv`: `H³(G, U(1)) ≃+ H³(G, ℂˣ)` for finite `G`.
* `ScalarCohomology.IsCircleNormalized₃`, `ScalarCohomology.circleCyclicInvariant`: identity-axis
  normalization and order-`n` cyclic invariant for `U(1)`-valued three-cochains.
* `ScalarCohomology.kleinCircleCocycleFamily`: the eight `{±1}`-valued Klein representatives.
* `ScalarCohomology.kleinCircleAnomalyClass`, `ScalarCohomology.kleinCircleH3Equiv`: the
  additive equivalence `H³(ℤ₂ × ℤ₂, U(1)) ≃+ ℤ₂³`.

## Main results

* `ScalarCohomology.exists_real_coboundary₃_of_cocycle₃`: real three-cocycle trivialization by
  averaging over a finite group.
* `ScalarCohomology.circleInclusion_mapH3_injective`,
  `ScalarCohomology.circleInclusion_mapH3_surjective`,
  `ScalarCohomology.circleInclusion_mapH3_bijective`: bijectivity of coefficient inclusion on `H³`.
* `ScalarCohomology.H3π_circle_eq_iff_isMulCoboundary₃_div`,
  `ScalarCohomology.H3π_circle_eq_iff_toUnits`: equality in `H³(G, U(1))`.
* `ScalarCohomology.existsUnique_H3_circle_eq_kleinCircleCocycleFamily`,
  `ScalarCohomology.H3_circle_eq_iff_klein_three_cyclicInvariants`,
  `ScalarCohomology.H3_circle_eq_iff_klein_diagonal_eq`: completeness and detection in
  `H³(ℤ₂ × ℤ₂, U(1))`.
-/

noncomputable section

namespace ScalarCohomology

open CategoryTheory groupCohomology

/-! ### Polar retraction and real averaging in degree three -/

/-- The unit-modulus phase `z ↦ z / ‖z‖` on nonzero complex numbers. -/
private def unitPhase : ℂˣ →* Circle where
  toFun z := ⟨(z : ℂ) / ‖(z : ℂ)‖, by
    change (z : ℂ) / ‖(z : ℂ)‖ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self]
    exact norm_ne_zero_iff.mpr (Units.ne_zero z)⟩
  map_one' := by
    apply Circle.ext
    simp
  map_mul' z w := by
    apply Circle.ext
    change (z : ℂ) * (w : ℂ) / ‖(z : ℂ) * (w : ℂ)‖ =
      ((z : ℂ) / ‖(z : ℂ)‖) * ((w : ℂ) / ‖(w : ℂ)‖)
    rw [norm_mul, div_mul_div_comm]
    norm_cast

/-- Taking the unit-modulus phase retracts `Circle.toUnits`. -/
private theorem unitPhase_circleToUnits (u : Circle) : unitPhase (Circle.toUnits u) = u := by
  apply Circle.ext
  change (u : ℂ) / ‖(u : ℂ)‖ = (u : ℂ)
  simp

/-- The inclusion `Circle.toUnits : U(1) →* ℂˣ` is injective. -/
private theorem circleToUnits_injective : Function.Injective Circle.toUnits :=
  Function.LeftInverse.injective unitPhase_circleToUnits

/-- Inclusion of the unit circle into nonzero complex numbers as a morphism of trivial
representations. -/
def circleInclusionRepHom (G : Type) [Group G] :
    Rep.ofMulDistribMulAction G Circle ⟶ Rep.ofMulDistribMulAction G ℂˣ :=
  Rep.ofHom ⟨Circle.toUnits.toAdditive.toIntLinearMap, fun _ ↦ rfl⟩

/-- The unit-modulus phase map as a morphism of trivial representations. -/
private def unitPhaseRepHom (G : Type) [Group G] :
    Rep.ofMulDistribMulAction G ℂˣ ⟶ Rep.ofMulDistribMulAction G Circle :=
  Rep.ofHom ⟨unitPhase.toAdditive.toIntLinearMap, fun _ ↦ rfl⟩

/-- Unit phase retracts circle inclusion at the representation level. -/
private theorem circleInclusionRepHom_comp_unitPhaseRepHom (G : Type) [Group G] :
    circleInclusionRepHom G ≫ unitPhaseRepHom G = 𝟙 (Rep.ofMulDistribMulAction G Circle) := by
  ext u
  exact unitPhase_circleToUnits u

/-- Post-composing a trivial-action three-cocycle with a group homomorphism preserves the cocycle
equation. -/
private theorem isMulCocycle₃_map {G M N : Type} [Group G] [CommGroup M] [CommGroup N]
    (φ : M →* N) {ω : G × G × G → M} (hω : IsMulCocycle₃ ω) : IsMulCocycle₃ (φ ∘ ω) := by
  intro a b c d
  have h := hω a b c d
  change ω (a * b, c, d) * ω (a, b, c * d) = ω (b, c, d) * ω (a, b * c, d) * ω (a, b, c) at h
  change φ (ω (a * b, c, d)) * φ (ω (a, b, c * d)) =
    φ (ω (b, c, d)) * φ (ω (a, b * c, d)) * φ (ω (a, b, c))
  simpa only [map_mul] using congrArg φ h

/-- Every additive real-valued three-cocycle on a finite group is a three-coboundary,
realized by the averaging two-cochain `b(g, h) = -|G|⁻¹ ∑ l, a(g, h, l)`. -/
theorem exists_real_coboundary₃_of_cocycle₃ {G : Type*} [Group G] [Finite G]
    {a : G × G × G → ℝ}
    (ha : ∀ g h k l : G,
      a (g * h, k, l) + a (g, h, k * l) = a (h, k, l) + a (g, h * k, l) + a (g, h, k)) :
    ∃ b : G × G → ℝ, ∀ g h k : G,
      b (h, k) - b (g * h, k) + b (g, h * k) - b (g, h) = a (g, h, k) := by
  let _ := Fintype.ofFinite G
  let S : G × G → ℝ := fun p ↦ ∑ l : G, a (p.1, p.2, l)
  let c : ℝ := (Fintype.card G : ℝ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun p ↦ -c⁻¹ * S p, fun g h k ↦ ?_⟩
  have hsum :
      ∑ l : G, (a (g * h, k, l) + a (g, h, k * l)) =
        ∑ l : G, (a (h, k, l) + a (g, h * k, l) + a (g, h, k)) :=
    Finset.sum_congr rfl fun l _ ↦ ha g h k l
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hshift : ∑ l : G, a (g, h, k * l) = S (g, h) :=
    Equiv.sum_comp (Equiv.mulLeft k) (fun l ↦ a (g, h, l))
  change S (g * h, k) + ∑ l : G, a (g, h, k * l) =
    S (h, k) + S (g, h * k) + c * a (g, h, k) at hsum
  rw [hshift] at hsum
  have hrel : S (h, k) - S (g * h, k) + S (g, h * k) - S (g, h) = -(c * a (g, h, k)) := by
    linarith
  calc
    -c⁻¹ * S (h, k) - -c⁻¹ * S (g * h, k) + -c⁻¹ * S (g, h * k) - -c⁻¹ * S (g, h)
        = -c⁻¹ * (S (h, k) - S (g * h, k) + S (g, h * k) - S (g, h)) := by ring
    _ = -c⁻¹ * -(c * a (g, h, k)) := by rw [hrel]
    _ = a (g, h, k) := by field_simp

/-- For a finite group, the radial residual `ω / (Circle.toUnits ∘ unitPhase ∘ ω)` of a
`ℂˣ`-valued three-cocycle is a multiplicative three-coboundary. -/
private theorem isMulCoboundary₃_div_circlePhase {G : Type} [Group G] [Finite G]
    {ω : G × G × G → ℂˣ} (hω : IsMulCocycle₃ ω) :
    IsMulCoboundary₃ (ω / (Circle.toUnits ∘ unitPhase ∘ ω)) := by
  let a : G × G × G → ℝ := fun p ↦ Real.log ‖(ω p : ℂ)‖
  have hnorm_ne (p : G × G × G) : ‖(ω p : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Units.ne_zero _)
  have ha : ∀ g h k l : G,
      a (g * h, k, l) + a (g, h, k * l) = a (h, k, l) + a (g, h * k, l) + a (g, h, k) := by
    intro g h k l
    have he := congrArg (fun z : ℂˣ ↦ Real.log ‖(z : ℂ)‖) (hω g h k l)
    change Real.log ‖(ω (g * h, k, l) : ℂ) * (ω (g, h, k * l) : ℂ)‖ =
      Real.log ‖(ω (h, k, l) : ℂ) * (ω (g, h * k, l) : ℂ) * (ω (g, h, k) : ℂ)‖ at he
    rw [norm_mul, norm_mul, norm_mul, Real.log_mul (hnorm_ne _) (hnorm_ne _),
      Real.log_mul (mul_ne_zero (hnorm_ne _) (hnorm_ne _)) (hnorm_ne _),
      Real.log_mul (hnorm_ne _) (hnorm_ne _)] at he
    exact he
  obtain ⟨b, hb⟩ := exists_real_coboundary₃_of_cocycle₃ ha
  let β : G × G → ℂˣ := fun p ↦
    Units.mk0 (Real.exp (b p) : ℂ) (by exact_mod_cast (Real.exp_pos (b p)).ne')
  refine ⟨β, fun g h k ↦ ?_⟩
  apply Units.ext
  change ((Real.exp (b (h, k)) : ℂ) / (Real.exp (b (g * h, k)) : ℂ) *
      (Real.exp (b (g, h * k)) : ℂ) / (Real.exp (b (g, h)) : ℂ)) =
    (ω (g, h, k) : ℂ) / ((ω (g, h, k) : ℂ) / (‖(ω (g, h, k) : ℂ)‖ : ℂ))
  have hrhs :
      (ω (g, h, k) : ℂ) / ((ω (g, h, k) : ℂ) / (‖(ω (g, h, k) : ℂ)‖ : ℂ)) =
        (‖(ω (g, h, k) : ℂ)‖ : ℂ) := by
    have hωne : (ω (g, h, k) : ℂ) ≠ 0 := Units.ne_zero _
    have hnne : (‖(ω (g, h, k) : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast hnorm_ne (g, h, k)
    field_simp
  rw [hrhs]
  have hlhs :
      Real.exp (b (h, k)) / Real.exp (b (g * h, k)) *
          Real.exp (b (g, h * k)) / Real.exp (b (g, h)) =
        ‖(ω (g, h, k) : ℂ)‖ := by
    rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_sub, hb g h k]
    exact Real.exp_log (norm_pos_iff.mpr (Units.ne_zero _))
  exact_mod_cast hlhs

/-- Coefficient inclusion `U(1) ↪ ℂˣ` is injective on `H³(G, -)` for every group `G`. -/
theorem circleInclusion_mapH3_injective (G : Type) [Group G] :
    Function.Injective (groupCohomology.map (A := Rep.ofMulDistribMulAction G Circle)
      (B := Rep.ofMulDistribMulAction G ℂˣ) (MonoidHom.id G) (circleInclusionRepHom G) 3) := by
  have hleft : Function.LeftInverse
      (groupCohomology.map (A := Rep.ofMulDistribMulAction G ℂˣ)
        (B := Rep.ofMulDistribMulAction G Circle) (MonoidHom.id G) (unitPhaseRepHom G) 3)
      (groupCohomology.map (A := Rep.ofMulDistribMulAction G Circle)
        (B := Rep.ofMulDistribMulAction G ℂˣ) (MonoidHom.id G) (circleInclusionRepHom G) 3) := by
    intro x
    change (groupCohomology.map (A := Rep.ofMulDistribMulAction G Circle)
        (B := Rep.ofMulDistribMulAction G ℂˣ) (MonoidHom.id G) (circleInclusionRepHom G) 3 ≫
      groupCohomology.map (A := Rep.ofMulDistribMulAction G ℂˣ)
        (B := Rep.ofMulDistribMulAction G Circle) (MonoidHom.id G) (unitPhaseRepHom G) 3) x = x
    rw [← groupCohomology.map_id_comp, circleInclusionRepHom_comp_unitPhaseRepHom,
      groupCohomology.map_id]
    rfl
  exact hleft.injective

/-- For a finite group, coefficient inclusion `U(1) ↪ ℂˣ` is surjective on `H³(G, -)`. -/
theorem circleInclusion_mapH3_surjective (G : Type) [Group G] [Finite G] :
    Function.Surjective (groupCohomology.map (A := Rep.ofMulDistribMulAction G Circle)
      (B := Rep.ofMulDistribMulAction G ℂˣ) (MonoidHom.id G) (circleInclusionRepHom G) 3) := by
  intro x
  obtain ⟨ω, hω, rfl⟩ := exists_H3π_eq x
  have hωu : IsMulCocycle₃ (unitPhase ∘ ω) := isMulCocycle₃_map unitPhase hω
  refine ⟨H3π (Rep.ofMulDistribMulAction G Circle) (cocyclesOfIsMulCocycle₃ hωu), ?_⟩
  rw [H3π_comp_map_apply]
  exact ((H3π_eq_iff_isMulCoboundary₃_div hω (isMulCocycle₃_map Circle.toUnits hωu)).2
    (isMulCoboundary₃_div_circlePhase hω)).symm

/-- For a finite group with trivial coefficient action, inclusion of `U(1)` into `ℂˣ` induces
a bijection `H³(G, U(1)) → H³(G, ℂˣ)`. -/
theorem circleInclusion_mapH3_bijective (G : Type) [Group G] [Finite G] :
    Function.Bijective (groupCohomology.map (A := Rep.ofMulDistribMulAction G Circle)
      (B := Rep.ofMulDistribMulAction G ℂˣ) (MonoidHom.id G) (circleInclusionRepHom G) 3) :=
  ⟨circleInclusion_mapH3_injective G, circleInclusion_mapH3_surjective G⟩

/-- The additive isomorphism `H³(G, U(1)) ≃+ H³(G, ℂˣ)` induced by `U(1) ↪ ℂˣ` for every
finite group `G` with trivial action. -/
def circleToComplexUnitsH3Equiv (G : Type) [Group G] [Finite G] :
    H3 (Rep.ofMulDistribMulAction G Circle) ≃+ H3 (Rep.ofMulDistribMulAction G ℂˣ) :=
  AddEquiv.ofBijective
    (groupCohomology.map (A := Rep.ofMulDistribMulAction G Circle)
      (B := Rep.ofMulDistribMulAction G ℂˣ)
      (MonoidHom.id G) (circleInclusionRepHom G) 3).hom.toAddMonoidHom
    (circleInclusion_mapH3_bijective G)

/-- Evaluating `circleToComplexUnitsH3Equiv` on the class of a circle-valued three-cocycle
yields the class of its inclusion into `ℂˣ`. -/
@[simp]
theorem circleToComplexUnitsH3Equiv_H3π {G : Type} [Group G] [Finite G]
    {ω : G × G × G → Circle} (hω : IsMulCocycle₃ ω) :
    circleToComplexUnitsH3Equiv G
        (H3π (Rep.ofMulDistribMulAction G Circle) (cocyclesOfIsMulCocycle₃ hω)) =
      H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (cocyclesOfIsMulCocycle₃ (isMulCocycle₃_map Circle.toUnits hω)) := by
  change groupCohomology.map (MonoidHom.id G) (circleInclusionRepHom G) 3
      (H3π (Rep.ofMulDistribMulAction G Circle) (cocyclesOfIsMulCocycle₃ hω)) = _
  rw [H3π_comp_map_apply]
  rfl

/-- Two circle-valued three-cocycles have the same class in `H³(G, U(1))` if and only if
their pointwise ratio is a circle-valued three-coboundary. -/
theorem H3π_circle_eq_iff_isMulCoboundary₃_div {G : Type} [Group G]
    {ω₁ ω₂ : G × G × G → Circle} (h₁ : IsMulCocycle₃ ω₁) (h₂ : IsMulCocycle₃ ω₂) :
    H3π (Rep.ofMulDistribMulAction G Circle) (cocyclesOfIsMulCocycle₃ h₁) =
        H3π (Rep.ofMulDistribMulAction G Circle) (cocyclesOfIsMulCocycle₃ h₂) ↔
      IsMulCoboundary₃ (ω₁ / ω₂) := by
  rw [H3π_eq_iff]
  constructor
  · intro h
    exact isMulCoboundary₃_of_mem_coboundaries₃ (G := G) (M := Circle) _ h
  · intro h
    exact (coboundariesOfIsMulCoboundary₃ h).property

/-- Equality of classes in `H³(G, U(1))` is equivalent to equality of the included classes
in `H³(G, ℂˣ)`, with no finiteness hypothesis on `G`. -/
theorem H3π_circle_eq_iff_toUnits {G : Type} [Group G]
    {ω₁ ω₂ : G × G × G → Circle} (h₁ : IsMulCocycle₃ ω₁) (h₂ : IsMulCocycle₃ ω₂) :
    H3π (Rep.ofMulDistribMulAction G Circle) (cocyclesOfIsMulCocycle₃ h₁) =
        H3π (Rep.ofMulDistribMulAction G Circle) (cocyclesOfIsMulCocycle₃ h₂) ↔
      H3π (Rep.ofMulDistribMulAction G ℂˣ)
          (cocyclesOfIsMulCocycle₃ (isMulCocycle₃_map Circle.toUnits h₁)) =
        H3π (Rep.ofMulDistribMulAction G ℂˣ)
          (cocyclesOfIsMulCocycle₃ (isMulCocycle₃_map Circle.toUnits h₂)) := by
  constructor
  · intro h
    have hmap := congrArg
      (groupCohomology.map (A := Rep.ofMulDistribMulAction G Circle)
        (B := Rep.ofMulDistribMulAction G ℂˣ) (MonoidHom.id G) (circleInclusionRepHom G) 3) h
    rw [H3π_comp_map_apply, H3π_comp_map_apply] at hmap
    exact hmap
  · intro h
    apply circleInclusion_mapH3_injective G
    rw [H3π_comp_map_apply, H3π_comp_map_apply]
    exact h

/-! ### Normalization and cyclic invariants for circle-valued cochains -/

/-- A circle-valued three-cochain is normalized when it equals one whenever any argument is
the identity (arXiv:2203.12563, Section 6). -/
def IsCircleNormalized₃ {G : Type} [Group G] (ω : G × G × G → Circle) : Prop :=
  (∀ h k, ω (1, h, k) = 1) ∧ (∀ g k, ω (g, 1, k) = 1) ∧ (∀ g h, ω (g, h, 1) = 1)

/-- The order-`n` cyclic invariant `∏_{k < n} ω(g, g^k, g)` of a circle-valued three-cochain. -/
def circleCyclicInvariant {G : Type} [Group G] (ω : G × G × G → Circle) (g : G) (n : ℕ) :
    Circle :=
  ∏ k ∈ Finset.range n, ω (g, g ^ k, g)

/-- The order-two cyclic invariant of a circle-valued three-cochain is `ω(g, 1, g) * ω(g, g, g)`. -/
@[simp]
theorem circleCyclicInvariant_two {G : Type} [Group G] (ω : G × G × G → Circle) (g : G) :
    circleCyclicInvariant ω g 2 = ω (g, 1, g) * ω (g, g, g) := by
  simp [circleCyclicInvariant, Finset.prod_range_succ]

/-- Including a circle-valued cochain commutes with taking the cyclic invariant. -/
private theorem circleToUnits_circleCyclicInvariant {G : Type} [Group G]
    (ω : G × G × G → Circle) (g : G) (n : ℕ) :
    Circle.toUnits (circleCyclicInvariant ω g n) = cyclicInvariant (Circle.toUnits ∘ ω) g n := by
  simp [circleCyclicInvariant, cyclicInvariant, map_prod]

/-! ### Classification of `H³(ℤ₂ × ℤ₂, U(1))` -/

local notation "ka" => (Multiplicative.ofAdd (1, 0) : Multiplicative (ZMod 2 × ZMod 2))
local notation "kb" => (Multiplicative.ofAdd (0, 1) : Multiplicative (ZMod 2 × ZMod 2))
local notation "kc" => (Multiplicative.ofAdd (1, 1) : Multiplicative (ZMod 2 × ZMod 2))

private abbrev K4 := Multiplicative (ZMod 2 × ZMod 2)

/-- The eight `{±1}`-valued Klein four-group three-cocycle representatives in `U(1)`
(arXiv:2203.12563, Section 6, `Papers/2203.12563/REsubmission.tex`, lines 1845–1848). -/
def kleinCircleCocycleFamily (p q r : ZMod 2) :
    Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) ×
      Multiplicative (ZMod 2 × ZMod 2) → Circle :=
  fun ⟨a, b, c⟩ ↦
    (-1 : Circle) ^ (p * (Multiplicative.toAdd a).1 * (Multiplicative.toAdd b).1 *
        (Multiplicative.toAdd c).1 +
      q * (Multiplicative.toAdd a).2 * (Multiplicative.toAdd b).2 *
        (Multiplicative.toAdd c).2 +
      r * (Multiplicative.toAdd a).1 * (Multiplicative.toAdd b).2 *
        (Multiplicative.toAdd c).2).val

/-- Including the circle-valued Klein representatives into `ℂˣ` recovers `kleinCocycleFamily`. -/
theorem kleinCircleCocycleFamily_toUnits (p q r : ZMod 2) :
    Circle.toUnits ∘ kleinCircleCocycleFamily p q r = kleinCocycleFamily p q r := by
  funext ⟨a, b, c⟩
  simp only [Function.comp_apply, kleinCircleCocycleFamily, kleinCocycleFamily, map_pow]
  congr 1
  apply Units.ext
  change ((-1 : Circle) : ℂ) = (-1 : ℂ)
  simp

/-- Each circle-valued Klein representative satisfies the multiplicative three-cocycle equation
(arXiv:2203.12563, lines 1845–1872). -/
theorem kleinCircleCocycleFamily_isMulCocycle₃ (p q r : ZMod 2) :
    IsMulCocycle₃ (kleinCircleCocycleFamily p q r) := by
  intro a b c d
  apply circleToUnits_injective
  have h := kleinCocycleFamily_isMulCocycle₃ p q r a b c d
  change kleinCocycleFamily p q r (a * b, c, d) * kleinCocycleFamily p q r (a, b, c * d) =
    kleinCocycleFamily p q r (b, c, d) * kleinCocycleFamily p q r (a, b * c, d) *
      kleinCocycleFamily p q r (a, b, c) at h
  rw [← kleinCircleCocycleFamily_toUnits p q r] at h
  change Circle.toUnits
      (kleinCircleCocycleFamily p q r (a * b, c, d) *
        kleinCircleCocycleFamily p q r (a, b, c * d)) =
    Circle.toUnits
      (kleinCircleCocycleFamily p q r (b, c, d) * kleinCircleCocycleFamily p q r (a, b * c, d) *
        kleinCircleCocycleFamily p q r (a, b, c))
  simpa only [Function.comp_apply, map_mul] using h

/-- Each circle-valued Klein representative is normalized on identity axes
(arXiv:2203.12563, lines 1845–1848). -/
theorem kleinCircleCocycleFamily_isCircleNormalized₃ (p q r : ZMod 2) :
    IsCircleNormalized₃ (kleinCircleCocycleFamily p q r) := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> simp [kleinCircleCocycleFamily]

/-- Pointwise multiplication of circle-valued Klein representatives adds their binary
parameters (arXiv:2203.12563, lines 1845–1848). -/
private theorem kleinCircleCocycleFamily_add (p q r p' q' r' : ZMod 2) :
    kleinCircleCocycleFamily (p + p') (q + q') (r + r') =
      kleinCircleCocycleFamily p q r * kleinCircleCocycleFamily p' q' r' := by
  funext x
  apply circleToUnits_injective
  have h := congrFun (kleinCocycleFamily_add p q r p' q' r') x
  simp only [Pi.mul_apply, ← kleinCircleCocycleFamily_toUnits, Function.comp_apply] at h
  simpa only [Pi.mul_apply, map_mul] using h

/-- Every circle-valued three-cocycle on `ℤ₂ × ℤ₂` represents the same class in
`H³(ℤ₂ × ℤ₂, U(1))` as a unique member of `kleinCircleCocycleFamily`, without any
normalization assumption (arXiv:2203.12563, lines 1845–1852). -/
theorem existsUnique_H3_circle_eq_kleinCircleCocycleFamily
    {ω : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) ×
      Multiplicative (ZMod 2 × ZMod 2) → Circle}
    (hw : IsMulCocycle₃ ω) :
    ∃! p : ZMod 2 × ZMod 2 × ZMod 2,
      H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) Circle)
          (cocyclesOfIsMulCocycle₃ hw) =
        H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) Circle)
          (cocyclesOfIsMulCocycle₃
            (kleinCircleCocycleFamily_isMulCocycle₃ p.1 p.2.1 p.2.2)) := by
  obtain ⟨p, hp, huniq⟩ :=
    existsUnique_H3π_eq_kleinCocycleFamily (isMulCocycle₃_map Circle.toUnits hw)
  have hiff (q : ZMod 2 × ZMod 2 × ZMod 2) :
      H3π (Rep.ofMulDistribMulAction K4 Circle) (cocyclesOfIsMulCocycle₃ hw) =
          H3π (Rep.ofMulDistribMulAction K4 Circle)
            (cocyclesOfIsMulCocycle₃ (kleinCircleCocycleFamily_isMulCocycle₃ q.1 q.2.1 q.2.2)) ↔
        H3π (Rep.ofMulDistribMulAction K4 ℂˣ)
            (cocyclesOfIsMulCocycle₃ (isMulCocycle₃_map Circle.toUnits hw)) =
          H3π (Rep.ofMulDistribMulAction K4 ℂˣ)
            (cocyclesOfIsMulCocycle₃ (kleinCocycleFamily_isMulCocycle₃ q.1 q.2.1 q.2.2)) := by
    rw [H3π_circle_eq_iff_toUnits]
    have hcoc :
        cocyclesOfIsMulCocycle₃
            (isMulCocycle₃_map Circle.toUnits
              (kleinCircleCocycleFamily_isMulCocycle₃ q.1 q.2.1 q.2.2)) =
          cocyclesOfIsMulCocycle₃ (kleinCocycleFamily_isMulCocycle₃ q.1 q.2.1 q.2.2) := by
      ext a b c
      exact congrArg Additive.ofMul (congrFun (kleinCircleCocycleFamily_toUnits q.1 q.2.1 q.2.2)
        (a, b, c))
    rw [hcoc]
  exact ⟨p, (hiff p).2 hp, fun q hq ↦ huniq q ((hiff q).1 hq)⟩

/-- Two circle-valued three-cocycles on `ℤ₂ × ℤ₂` have the same class in `H³(ℤ₂ × ℤ₂, U(1))`
if and only if their three order-two cyclic invariants `ω(g, 1, g) * ω(g, g, g)` at the
nonidentity elements agree (arXiv:2203.12563, lines 1850–1852). -/
theorem H3_circle_eq_iff_klein_three_cyclicInvariants
    {ω ν : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) ×
      Multiplicative (ZMod 2 × ZMod 2) → Circle}
    (hw : IsMulCocycle₃ ω) (hv : IsMulCocycle₃ ν) :
    H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) Circle)
        (cocyclesOfIsMulCocycle₃ hw) =
      H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) Circle)
        (cocyclesOfIsMulCocycle₃ hv) ↔
      circleCyclicInvariant ω ka 2 = circleCyclicInvariant ν ka 2 ∧
      circleCyclicInvariant ω kb 2 = circleCyclicInvariant ν kb 2 ∧
      circleCyclicInvariant ω kc 2 = circleCyclicInvariant ν kc 2 := by
  rw [H3π_circle_eq_iff_toUnits,
    H3π_eq_iff_klein_three_cyclicInvariants (isMulCocycle₃_map Circle.toUnits hw)
      (isMulCocycle₃_map Circle.toUnits hv)]
  simp only [← circleToUnits_circleCyclicInvariant, circleToUnits_injective.eq_iff]

/-- Two normalized circle-valued three-cocycles on `ℤ₂ × ℤ₂` have the same class in
`H³(ℤ₂ × ℤ₂, U(1))` if and only if their three nonidentity diagonal values `ω(g, g, g)`
agree (arXiv:2203.12563, Section 6, lines 1850–1852). -/
theorem H3_circle_eq_iff_klein_diagonal_eq
    {ω ν : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) ×
      Multiplicative (ZMod 2 × ZMod 2) → Circle}
    (hw : IsMulCocycle₃ ω) (hn : IsCircleNormalized₃ ω)
    (hv : IsMulCocycle₃ ν) (hvn : IsCircleNormalized₃ ν) :
    H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) Circle)
        (cocyclesOfIsMulCocycle₃ hw) =
      H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) Circle)
        (cocyclesOfIsMulCocycle₃ hv) ↔
      ∀ g : Multiplicative (ZMod 2 × ZMod 2), g ≠ 1 → ω (g, g, g) = ν (g, g, g) := by
  rw [H3_circle_eq_iff_klein_three_cyclicInvariants hw hv]
  simp only [circleCyclicInvariant_two, hn.2.1, hvn.2.1, one_mul]
  constructor
  · rintro ⟨ha, hb, hc⟩ g hg
    have hcases : g = 1 ∨ g = ka ∨ g = kb ∨ g = kc := by revert g; decide
    rcases hcases with rfl | rfl | rfl | rfl
    · exact (hg rfl).elim
    · exact ha
    · exact hb
    · exact hc
  · intro h
    exact ⟨h ka (by decide), h kb (by decide), h kc (by decide)⟩

/-- The homomorphism sending three binary parameters to their class in `H³(ℤ₂ × ℤ₂, U(1))`
(arXiv:2203.12563, lines 1845–1848). -/
def kleinCircleAnomalyClass : (ZMod 2 × ZMod 2 × ZMod 2) →+
    H3 (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) Circle) :=
  AddMonoidHom.mk' (fun p ↦
    H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) Circle)
      (cocyclesOfIsMulCocycle₃ (kleinCircleCocycleFamily_isMulCocycle₃ p.1 p.2.1 p.2.2))) (by
    intro p q
    rw [← map_add]
    congr 1
    apply Subtype.ext
    funext x
    change Additive.ofMul
        (kleinCircleCocycleFamily (p.1 + q.1) (p.2.1 + q.2.1) (p.2.2 + q.2.2) x) =
      Additive.ofMul
        ((kleinCircleCocycleFamily p.1 p.2.1 p.2.2 *
          kleinCircleCocycleFamily q.1 q.2.1 q.2.2) x)
    rw [kleinCircleCocycleFamily_add])

/-- The eight circle-valued representatives realize every class in `H³(ℤ₂ × ℤ₂, U(1))`
exactly once (arXiv:2203.12563, Section 6, lines 1845–1852). -/
theorem kleinCircleAnomalyClass_bijective : Function.Bijective kleinCircleAnomalyClass := by
  have hcomp :
      (circleToComplexUnitsH3Equiv K4 ∘ kleinCircleAnomalyClass) = kleinAnomalyClass := by
    funext p
    change circleToComplexUnitsH3Equiv K4
        (H3π (Rep.ofMulDistribMulAction K4 Circle)
          (cocyclesOfIsMulCocycle₃ (kleinCircleCocycleFamily_isMulCocycle₃ p.1 p.2.1 p.2.2))) = _
    rw [circleToComplexUnitsH3Equiv_H3π]
    apply congrArg (H3π (Rep.ofMulDistribMulAction K4 ℂˣ))
    ext a b c
    exact congrArg Additive.ofMul
      (congrFun (kleinCircleCocycleFamily_toUnits p.1 p.2.1 p.2.2) (a, b, c))
  have hbij : Function.Bijective (circleToComplexUnitsH3Equiv K4 ∘ kleinCircleAnomalyClass) := by
    rw [hcomp]
    exact kleinAnomalyClass_bijective
  exact (Function.Bijective.of_comp_iff' (circleToComplexUnitsH3Equiv K4).bijective _).1 hbij

/-- The isomorphism `H³(ℤ₂ × ℤ₂, U(1)) ≃+ ℤ₂³` of Garre-Rubio, Lootens, and Molnár
(arXiv:2203.12563, Section 6, `Papers/2203.12563/REsubmission.tex`, lines 1845–1852). -/
def kleinCircleH3Equiv :
    H3 (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) Circle) ≃+
      (ZMod 2 × ZMod 2 × ZMod 2) :=
  (AddEquiv.ofBijective kleinCircleAnomalyClass kleinCircleAnomalyClass_bijective).symm

end ScalarCohomology
