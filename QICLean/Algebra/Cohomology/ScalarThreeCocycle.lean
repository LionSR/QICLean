/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Cohomology.CocycleCohomology
public import QICLean.Algebra.Cohomology.GroupCohomologyDegreeThree
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar

/-!
# Scalar three-cocycles and Mathlib's `H³(G, ℂˣ)`

This file develops degree-three scalar cohomology with coefficients in `ℂˣ` and the trivial
action `ScalarCohomology.trivialMulDistribMulAction`, built directly on Mathlib's
`groupCohomology` and `QICLean.Algebra.Cohomology.GroupCohomologyDegreeThree`.

A multiplicative scalar three-cochain is a function `ω : G × G × G → ℂˣ`. The cocycle
equation (`arXiv:2502.20257`, `eq:3-cocycle`) is `groupCohomology.IsMulCocycle₃ ω`, and the
coboundary condition (`eq:omegagauge`) is `groupCohomology.IsMulCoboundary₃`. On cocycles,
`groupCohomology.H3π` projects `groupCohomology.cocyclesOfIsMulCocycle₃ hω` to Mathlib's
third group cohomology `groupCohomology.H3 (Rep.ofMulDistribMulAction G ℂˣ)`.

Because Mathlib's inhomogeneous cochain complex imposes no normalization, this file also
records normalization on identity axes (`IsNormalized₂`, `IsNormalized₃`) and proves that
every scalar three-cocycle has a normalized representative in the same `H³` class.

## Main definitions

* `ScalarCohomology.IsNormalized₂`: triviality of a scalar two-cochain on identity axes.
* `ScalarCohomology.IsNormalized₃`: triviality of a scalar three-cochain on identity axes.

## Main results

* `ScalarCohomology.isMulCocycle₃_iff`: the three-cocycle equation in source factor order.
* `ScalarCohomology.isMulCoboundary₃_div_iff`: the source-oriented gauge coboundary formula.
* `ScalarCohomology.H3π_eq_iff_isMulCoboundary₃_div`,
  `ScalarCohomology.H3π_eq_zero_iff_isMulCoboundary₃`,
  `ScalarCohomology.exists_H3π_eq`: comparison of scalar three-cocycles with `H³(G, ℂˣ)`.
* `ScalarCohomology.map_H3π`: restriction of scalar three-cocycles along a homomorphism.
* `ScalarCohomology.isNormalized₃_d₂₃_iff`: exact criterion for a coboundary to be normalized.
* `ScalarCohomology.exists_isNormalized₃_H3π_eq`: every scalar three-cocycle has a normalized
  representative in the same cohomology class.

## References

* Franco-Rubio, Bochniak, Cirac, arXiv:2502.20257, `eq:scalar_fus_ten`, `eq:3-cocycle`,
  `eq:omegagauge`, and `eq:triv_omegas`.
* Garre-Rubio, Lootens, Molnár, arXiv:2203.12563, Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory

open ScalarCohomology

namespace ScalarCohomology

variable {G H : Type} [Group G] [Group H]

/-! ### Cocycle and coboundary equations in degree three -/

/-- Mathlib's multiplicative three-cocycle equation for the trivial action on `ℂˣ`,
written in the factor order of arXiv:2502.20257, `eq:3-cocycle`. -/
theorem isMulCocycle₃_iff (ω : G × G × G → ℂˣ) :
    groupCohomology.IsMulCocycle₃ ω ↔
      ∀ g h k l : G,
        ω (g * h, k, l) * ω (g, h, k * l) =
          ω (g, h, k) * ω (g, h * k, l) * ω (h, k, l) := by
  constructor <;> intro h g k j l
  · have h' := h g k j l
    change ω (g * k, j, l) * ω (g, k, j * l) =
      ω (k, j, l) * ω (g, k * j, l) * ω (g, k, j) at h'
    rw [h']
    ac_rfl
  · change ω (g * k, j, l) * ω (g, k, j * l) =
      ω (k, j, l) * ω (g, k * j, l) * ω (g, k, j)
    rw [h g k j l]
    ac_rfl

/-- Mathlib's second differential for the trivial action on `ℂˣ`, written in the
factor order of arXiv:2502.20257, `eq:omegagauge`. -/
theorem d₂₃_toMul_apply (β : G × G → ℂˣ) (g h k : G) :
    ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))) (g, h, k))).toMul =
      (β (g, h * k) * β (h, k)) / (β (g, h) * β (g * h, k)) := by
  change β (h, k) / β (g * h, k) * β (g, h * k) / β (g, h) = _
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

/-- The source-oriented scalar three-coboundary formula (arXiv:2502.20257, `eq:omegagauge`),
with the same witnessing two-cochain. -/
theorem isMulCoboundary₃_div_iff (ω₁ ω₂ : G × G × G → ℂˣ) :
    groupCohomology.IsMulCoboundary₃ (ω₁ / ω₂) ↔
      ∃ β : G × G → ℂˣ, ∀ g h k,
        (β (g, h * k) * β (h, k)) / (β (g, h) * β (g * h, k)) * ω₂ (g, h, k) = ω₁ (g, h, k) := by
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨β, fun g h k ↦ ?_⟩
    have h' := hβ g h k
    change β (h, k) / β (g * h, k) * β (g, h * k) / β (g, h) = ω₁ (g, h, k) / ω₂ (g, h, k) at h'
    rw [eq_div_iff_mul_eq'] at h'
    rw [← h']
    simp only [div_eq_mul_inv, mul_inv_rev]
    ac_rfl
  · rintro ⟨β, hβ⟩
    refine ⟨β, fun g h k ↦ ?_⟩
    change β (h, k) / β (g * h, k) * β (g, h * k) / β (g, h) = ω₁ (g, h, k) / ω₂ (g, h, k)
    rw [← hβ g h k, mul_div_cancel_right]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ac_rfl

/-- The pointwise product of scalar three-cocycles is a scalar three-cocycle. -/
theorem isMulCocycle₃_mul {ω η : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) (hη : groupCohomology.IsMulCocycle₃ η) :
    groupCohomology.IsMulCocycle₃ (ω * η) := by
  have hs := (groupCohomology.cocycles₃ (Rep.ofMulDistribMulAction G ℂˣ)).add_mem
    (groupCohomology.cocyclesOfIsMulCocycle₃ hω).property
    (groupCohomology.cocyclesOfIsMulCocycle₃ hη).property
  exact groupCohomology.isMulCocycle₃_of_mem_cocycles₃ (G := G) (M := ℂˣ)
    ((@Additive.ofMul ℂˣ) ∘ (ω * η)) hs

/-- The pointwise inverse of a scalar three-cocycle is a scalar three-cocycle. -/
theorem isMulCocycle₃_inv {ω : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) :
    groupCohomology.IsMulCocycle₃ ω⁻¹ := by
  have hs := (groupCohomology.cocycles₃ (Rep.ofMulDistribMulAction G ℂˣ)).neg_mem
    (groupCohomology.cocyclesOfIsMulCocycle₃ hω).property
  exact groupCohomology.isMulCocycle₃_of_mem_cocycles₃ (G := G) (M := ℂˣ)
    ((@Additive.ofMul ℂˣ) ∘ ω⁻¹) hs

/-- Multiplying a scalar three-cocycle by a three-coboundary preserves the cocycle equation. -/
theorem isMulCocycle₃_of_isMulCoboundary₃_div {ω₁ ω₂ : G × G × G → ℂˣ}
    (h₂ : groupCohomology.IsMulCocycle₃ ω₂)
    (h : groupCohomology.IsMulCoboundary₃ (ω₁ / ω₂)) :
    groupCohomology.IsMulCocycle₃ ω₁ := by
  have hd := groupCohomology.coboundaries₃_le_cocycles₃
    (Rep.ofMulDistribMulAction G ℂˣ)
    (groupCohomology.coboundariesOfIsMulCoboundary₃ h).property
  have hs := (groupCohomology.cocycles₃ (Rep.ofMulDistribMulAction G ℂˣ)).add_mem hd
    (groupCohomology.cocyclesOfIsMulCocycle₃ h₂).property
  apply groupCohomology.isMulCocycle₃_of_mem_cocycles₃ (G := G) (M := ℂˣ)
    ((@Additive.ofMul ℂˣ) ∘ ω₁)
  have heq :
      (groupCohomology.coboundariesOfIsMulCoboundary₃ h :
          G × G × G → Rep.ofMulDistribMulAction G ℂˣ) +
        (groupCohomology.cocyclesOfIsMulCocycle₃ h₂ :
          G × G × G → Rep.ofMulDistribMulAction G ℂˣ) = ((@Additive.ofMul ℂˣ) ∘ ω₁) := by
    funext p
    change Additive.ofMul (ω₁ p / ω₂ p * ω₂ p) = Additive.ofMul (ω₁ p)
    rw [div_mul_cancel]
  exact (congrArg (fun f : G × G × G → Rep.ofMulDistribMulAction G ℂˣ ↦
    f ∈ groupCohomology.cocycles₃ (Rep.ofMulDistribMulAction G ℂˣ)) heq).mp hs

/-- The coboundary of every scalar two-cochain is a scalar three-cocycle. -/
theorem isMulCocycle₃_d₂₃ (β : G × G → ℂˣ) :
    groupCohomology.IsMulCocycle₃
      (fun p ↦ ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))) p)).toMul) :=
  groupCohomology.isMulCocycle₃_of_mem_cocycles₃ (G := G) (M := ℂˣ) _
    (groupCohomology.d₂₃_apply_mem_cocycles₃
      (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))))

/-! ### Degree-three cohomology classes -/

/-- Two arbitrary scalar three-cochains differ by a coboundary precisely when their images in
the quotient of all three-cochains by three-coboundaries agree. -/
theorem isMulCoboundary₃_div_iff_quotient_mk_eq (ω₁ ω₂ : G × G × G → ℂˣ) :
    groupCohomology.IsMulCoboundary₃ (ω₁ / ω₂) ↔
      (Submodule.Quotient.mk ((@Additive.ofMul ℂˣ) ∘ ω₁) :
        (G × G × G → Rep.ofMulDistribMulAction G ℂˣ) ⧸
          groupCohomology.coboundaries₃ (Rep.ofMulDistribMulAction G ℂˣ)) =
        Submodule.Quotient.mk ((@Additive.ofMul ℂˣ) ∘ ω₂) := by
  constructor
  · intro h
    exact (Submodule.Quotient.eq _).mpr
      (groupCohomology.coboundariesOfIsMulCoboundary₃ h).property
  · intro h
    exact groupCohomology.isMulCoboundary₃_of_mem_coboundaries₃
      (G := G) (M := ℂˣ) _ ((Submodule.Quotient.eq _).mp h)

/-- Every scalar three-cochain has a coboundary self-ratio. -/
theorem isMulCoboundary₃_div_self (ω : G × G × G → ℂˣ) :
    groupCohomology.IsMulCoboundary₃ (ω / ω) :=
  (isMulCoboundary₃_div_iff_quotient_mk_eq ω ω).mpr rfl

/-- The coboundary-ratio relation on scalar three-cochains is symmetric. -/
theorem isMulCoboundary₃_div_symm {ω₁ ω₂ : G × G × G → ℂˣ}
    (h : groupCohomology.IsMulCoboundary₃ (ω₁ / ω₂)) :
    groupCohomology.IsMulCoboundary₃ (ω₂ / ω₁) :=
  (isMulCoboundary₃_div_iff_quotient_mk_eq ω₂ ω₁).mpr
    ((isMulCoboundary₃_div_iff_quotient_mk_eq ω₁ ω₂).mp h).symm

/-- The coboundary-ratio relation on scalar three-cochains is transitive. -/
theorem isMulCoboundary₃_div_trans {ω₁ ω₂ ω₃ : G × G × G → ℂˣ}
    (h₁₂ : groupCohomology.IsMulCoboundary₃ (ω₁ / ω₂))
    (h₂₃ : groupCohomology.IsMulCoboundary₃ (ω₂ / ω₃)) :
    groupCohomology.IsMulCoboundary₃ (ω₁ / ω₃) :=
  (isMulCoboundary₃_div_iff_quotient_mk_eq ω₁ ω₃).mpr
    (((isMulCoboundary₃_div_iff_quotient_mk_eq ω₁ ω₂).mp h₁₂).trans
      ((isMulCoboundary₃_div_iff_quotient_mk_eq ω₂ ω₃).mp h₂₃))

/-- Genuine scalar three-cocycles have equal `H³` classes exactly when their ratio is a
coboundary (arXiv:2502.20257, `eq:omegagauge`). -/
theorem H3π_eq_iff_isMulCoboundary₃_div {ω₁ ω₂ : G × G × G → ℂˣ}
    (h₁ : groupCohomology.IsMulCocycle₃ ω₁) (h₂ : groupCohomology.IsMulCocycle₃ ω₂) :
    groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ h₁) =
      groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ h₂) ↔
      groupCohomology.IsMulCoboundary₃ (ω₁ / ω₂) := by
  rw [groupCohomology.H3π_eq_iff]
  constructor
  · intro h
    exact groupCohomology.isMulCoboundary₃_of_mem_coboundaries₃
      (G := G) (M := ℂˣ) _ h
  · intro h
    exact (groupCohomology.coboundariesOfIsMulCoboundary₃ h).property

/-- A scalar three-cocycle has zero class in `H³(G, ℂˣ)` exactly when it is a coboundary. -/
theorem H3π_eq_zero_iff_isMulCoboundary₃ {ω : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) :
    groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ hω) = 0 ↔
      groupCohomology.IsMulCoboundary₃ ω := by
  rw [groupCohomology.H3π_eq_zero_iff]
  constructor
  · intro h
    exact groupCohomology.isMulCoboundary₃_of_mem_coboundaries₃
      (G := G) (M := ℂˣ) _ h
  · intro h
    exact (groupCohomology.coboundariesOfIsMulCoboundary₃ h).property

/-- The class of the constant three-cocycle `1` is zero. -/
theorem H3π_one (h : groupCohomology.IsMulCocycle₃ (1 : G × G × G → ℂˣ)) :
    groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
      (groupCohomology.cocyclesOfIsMulCocycle₃ h) = 0 := by
  have : groupCohomology.cocyclesOfIsMulCocycle₃ h = 0 := rfl
  rw [this, map_zero]

/-- Multiplication of scalar three-cocycles induces addition in `H³(G, ℂˣ)`. -/
theorem H3π_mul {ω η : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) (hη : groupCohomology.IsMulCocycle₃ η) :
    groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ (isMulCocycle₃_mul hω hη)) =
      groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ hω) +
      groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ hη) := by
  rw [← map_add]
  rfl

/-- Every class of Mathlib's `H³(G, ℂˣ)` for the trivial action is the class of a scalar
three-cocycle. -/
theorem exists_H3π_eq (x : groupCohomology.H3 (Rep.ofMulDistribMulAction G ℂˣ)) :
    ∃ (ω : G × G × G → ℂˣ) (hω : groupCohomology.IsMulCocycle₃ ω),
      groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ hω) = x := by
  induction x using groupCohomology.H3_induction_on with
  | h α =>
    refine ⟨fun p ↦ Additive.toMul (α p),
      groupCohomology.isMulCocycle₃_of_mem_cocycles₃ (G := G) (M := ℂˣ)
        (fun p ↦ α p) α.property, rfl⟩

/-! ### Restriction along a group homomorphism -/

/-- Restriction along a group homomorphism preserves the multiplicative three-cocycle
equation. -/
theorem isMulCocycle₃_comap {ω : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) (f : H →* G) :
    groupCohomology.IsMulCocycle₃ (ω ∘ Prod.map f (Prod.map f f)) := by
  intro a b c d
  have h := hω (f a) (f b) (f c) (f d)
  change ω (f a * f b, f c, f d) * ω (f a, f b, f c * f d) =
    ω (f b, f c, f d) * ω (f a, f b * f c, f d) * ω (f a, f b, f c) at h
  change ω (f (a * b), f c, f d) * ω (f a, f b, f (c * d)) =
    ω (f b, f c, f d) * ω (f a, f (b * c), f d) * ω (f a, f b, f c)
  simpa only [map_mul] using h

/-- Restriction along a group homomorphism preserves three-coboundaries. -/
theorem isMulCoboundary₃_comap {ω : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCoboundary₃ ω) (f : H →* G) :
    groupCohomology.IsMulCoboundary₃ (ω ∘ Prod.map f (Prod.map f f)) := by
  rcases hω with ⟨β, hβ⟩
  refine ⟨β ∘ Prod.map f f, fun a b c ↦ ?_⟩
  have h := hβ (f a) (f b) (f c)
  change β (f b, f c) / β (f a * f b, f c) * β (f a, f b * f c) / β (f a, f b) =
    ω (f a, f b, f c) at h
  change β (f b, f c) / β (f (a * b), f c) * β (f a, f (b * c)) / β (f a, f b) =
    ω (f a, f b, f c)
  simpa only [map_mul] using h

/-- Mathlib's restriction of three-cocycles along `f` sends the cocycle of `ω` to the cocycle
of its pullback `ω ∘ Prod.map f (Prod.map f f)`. -/
theorem mapCocycles₃_cocyclesOfIsMulCocycle₃ {ω : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) (f : H →* G) :
    groupCohomology.mapCocycles₃ f (scalarRepresentationRes f)
        (groupCohomology.cocyclesOfIsMulCocycle₃ hω) =
      groupCohomology.cocyclesOfIsMulCocycle₃ (isMulCocycle₃_comap hω f) :=
  rfl

/-- Mathlib's restriction map on `H³(-, ℂˣ)` sends the class of `ω` to the class of its
pullback. -/
theorem map_H3π {ω : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) (f : H →* G) :
    groupCohomology.map f (scalarRepresentationRes f) 3
        (groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
          (groupCohomology.cocyclesOfIsMulCocycle₃ hω)) =
      groupCohomology.H3π (Rep.ofMulDistribMulAction H ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ (isMulCocycle₃_comap hω f)) := by
  rw [groupCohomology.H3π_comp_map_apply, mapCocycles₃_cocyclesOfIsMulCocycle₃ hω]

/-! ### Normalization of scalar cochains -/

/-- A scalar two-cochain is normalized when it is one whenever either argument is the
identity. -/
def IsNormalized₂ (β : G × G → ℂˣ) : Prop :=
  (∀ g, β (1, g) = 1) ∧ (∀ g, β (g, 1) = 1)

/-- A scalar three-cochain is normalized when it equals one whenever any argument is the
identity. This is the standing normalization convention following arXiv:2502.20257,
`eq:triv_omegas`.

**Local fix (repeated normalization case):** The source display repeats `ω(g,h,1) = 1` three
times. The three clauses below give the intended cases in which the first, second, or third
argument is the identity. See `docs/paper-gaps/fbc25_three_cocycle_normalization_typo.tex`. -/
def IsNormalized₃ {M : Type*} [One M] (ω : G × G × G → M) : Prop :=
  (∀ h k, ω (1, h, k) = 1) ∧
    (∀ g k, ω (g, 1, k) = 1) ∧
      (∀ g h, ω (g, h, 1) = 1)

/-- Pointwise multiplication preserves normalized three-cochains. -/
theorem IsNormalized₃.mul {M : Type*} [Monoid M] {ω η : G × G × G → M}
    (hω : IsNormalized₃ ω) (hη : IsNormalized₃ η) : IsNormalized₃ (ω * η) := by
  rcases hω with ⟨hω₁, hω₂, hω₃⟩
  rcases hη with ⟨hη₁, hη₂, hη₃⟩
  exact ⟨fun h k ↦ by simp [hω₁, hη₁], fun g k ↦ by simp [hω₂, hη₂],
    fun g h ↦ by simp [hω₃, hη₃]⟩

/-- Pointwise inversion preserves normalized three-cochains. -/
theorem IsNormalized₃.inv {M : Type*} [Group M] {ω : G × G × G → M} (hω : IsNormalized₃ ω) :
    IsNormalized₃ ω⁻¹ := by
  rcases hω with ⟨hω₁, hω₂, hω₃⟩
  exact ⟨fun h k ↦ by simp [hω₁], fun g k ↦ by simp [hω₂], fun g h ↦ by simp [hω₃]⟩

/-- A scalar two-cochain has normalized three-coboundary exactly when its values on both
identity axes agree with one constant. Normalizing that constant to one is sufficient but
not necessary. -/
theorem isNormalized₃_d₂₃_iff (β : G × G → ℂˣ) :
    IsNormalized₃
        (fun p ↦ ((scalarRepresentationEquiv G).symm
          (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
            (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))) p)).toMul) ↔
      ∃ c : ℂˣ, (∀ g, β (1, g) = c) ∧ (∀ g, β (g, 1) = c) := by
  constructor
  · rintro ⟨hleft, hmiddle, -⟩
    refine ⟨β (1, 1), fun g ↦ ?_, fun g ↦ ?_⟩
    · have h := hleft 1 g
      dsimp only at h
      rw [d₂₃_toMul_apply] at h
      exact div_eq_one.mp (by simpa using h)
    · have h := hmiddle g 1
      dsimp only at h
      rw [d₂₃_toMul_apply] at h
      exact (div_eq_one.mp (by simpa using h)).symm
  · rintro ⟨c, hleft, hright⟩
    refine ⟨fun h k ↦ ?_, fun g k ↦ ?_, fun g h ↦ ?_⟩
    · dsimp only
      rw [d₂₃_toMul_apply]
      simp [hleft]
    · dsimp only
      rw [d₂₃_toMul_apply]
      simp only [one_mul, mul_one, hleft, hright]
      rw [mul_comm]
      simp
    · dsimp only
      rw [d₂₃_toMul_apply]
      simp [hright]

/-- A normalized scalar two-cochain has normalized three-coboundary. -/
theorem isNormalized₃_d₂₃ {β : G × G → ℂˣ} (hβ : IsNormalized₂ β) :
    IsNormalized₃
      (fun p ↦ ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))) p)).toMul) :=
  (isNormalized₃_d₂₃_iff β).2 ⟨1, hβ.1, hβ.2⟩

/-- Every scalar three-cocycle admits a normalized representative in the same `H³(G, ℂˣ)`
class. The explicit gauge two-cochain is `β(g,h) = ω(g,1,1) / ω(1,1,h)`, giving the
normalization used in arXiv:2203.12563, Section 6, and arXiv:2502.20257, `eq:triv_omegas`. -/
theorem exists_isNormalized₃_H3π_eq {ω : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) :
    ∃ (ν : G × G × G → ℂˣ) (hν : groupCohomology.IsMulCocycle₃ ν),
      IsNormalized₃ ν ∧
        groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
            (groupCohomology.cocyclesOfIsMulCocycle₃ hν) =
          groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
            (groupCohomology.cocyclesOfIsMulCocycle₃ hω) := by
  have hw := (isMulCocycle₃_iff ω).1 hω
  have hlast (g h : G) : ω (g, h, 1) = ω (g * h, 1, 1) / ω (h, 1, 1) := by
    have he := hw g h 1 1
    simp only [mul_one] at he
    rw [mul_comm (ω (g * h, 1, 1)) (ω (g, h, 1)), mul_assoc] at he
    exact eq_div_iff_mul_eq'.2 (mul_left_cancel he).symm
  have hfirst (g h : G) : ω (1, g, h) = ω (1, 1, g * h) / ω (1, 1, g) := by
    have he := hw 1 1 g h
    simp only [mul_one, one_mul] at he
    rw [mul_comm (ω (1, 1, g)) (ω (1, g, h)), mul_assoc] at he
    apply eq_div_iff_mul_eq'.2
    simpa only [mul_comm (ω (1, 1, g)) (ω (1, g, h))] using (mul_left_cancel he).symm
  have hmid (g h : G) : ω (g, 1, h) = ω (g, 1, 1) * ω (1, 1, h) := by
    have he := hw g 1 1 h
    simp only [mul_one, one_mul] at he
    rw [mul_comm (ω (g, 1, 1)) (ω (g, 1, h)), mul_assoc] at he
    exact mul_left_cancel he
  have h0 : ω (1, 1, 1) = 1 := by
    have he : ω (1, 1, 1) * 1 = ω (1, 1, 1) * ω (1, 1, 1) := by
      simpa only [mul_one] using hmid 1 1
    exact (mul_left_cancel he).symm
  let β : G × G → ℂˣ := fun p ↦ ω (p.1, 1, 1) / ω (1, 1, p.2)
  let ν : G × G × G → ℂˣ :=
    (fun p ↦ ((scalarRepresentationEquiv G).symm
      (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
        (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))) p)).toMul) * ω
  have hν : groupCohomology.IsMulCocycle₃ ν := isMulCocycle₃_mul (isMulCocycle₃_d₂₃ β) hω
  have hν_eq : groupCohomology.IsMulCoboundary₃ (ν / ω) := by
    rw [isMulCoboundary₃_div_iff]
    refine ⟨β, fun g h k ↦ ?_⟩
    change (β (g, h * k) * β (h, k)) / (β (g, h) * β (g * h, k)) * ω (g, h, k) =
      ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))) (g, h, k))).toMul *
        ω (g, h, k)
    rw [d₂₃_toMul_apply β g h k]
  refine ⟨ν, hν, ?_, (H3π_eq_iff_isMulCoboundary₃_div hν hω).2 hν_eq⟩
  have hν_apply (g h k : G) :
      ν (g, h, k) = (β (g, h * k) * β (h, k)) / (β (g, h) * β (g * h, k)) * ω (g, h, k) := by
    change ((scalarRepresentationEquiv G).symm
      (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
        (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))) (g, h, k))).toMul *
      ω (g, h, k) = _
    rw [d₂₃_toMul_apply β g h k]
  refine ⟨fun g h ↦ ?_, fun g h ↦ ?_, fun g h ↦ ?_⟩
  · rw [hν_apply, hfirst g h]
    simp only [β, one_mul, h0]
    apply Units.ext
    push_cast
    field_simp
  · rw [hν_apply, hmid g h]
    simp only [β, one_mul, mul_one, h0]
    apply Units.ext
    push_cast
    field_simp
  · rw [hν_apply, hlast g h]
    simp only [β, mul_one, h0]
    apply Units.ext
    push_cast
    field_simp

end ScalarCohomology
