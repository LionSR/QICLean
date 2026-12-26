/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import QICLean.Algebra.Cohomology.GeneralizedCocycleInversion
public import QICLean.Algebra.Cohomology.GeneralizedCocycle

/-!
# Positive permutation two-cocycles

This file proves arXiv:2502.20257, `cor:positive_trivial`, lines 5950--5960, directly on
Mathlib's `groupCohomology.cocycles₂ (PermutationCochains.representation G X ℂˣ)` and
`groupCohomology.d₁₂`. A positive complex unit means an element of the embedded subgroup
`Units NNReal → Units ℂ`, rather than a complex number with positive real part.

For a positive permutation two-cocycle `F`, finite-group power trivialization gives
`|G| • F = d₁₂ c₀`. The determinant one-cochain `c₀` can contain permutation signs, so we
first take its pointwise norm and then its positive `|G|`-th root. If also `F + hatTwo F = 0`,
the source's refined witness is `positiveRpowOne (2 : ℝ)⁻¹ (c₀ - hatOne c₀)`.

The label is retained throughout. No transitivity or finiteness assumption is imposed on the
label type.

**Local fix (label index):** The source writes `χ_g` in the corollary, while its preceding
determinant construction gives `χ_g^x`. The label is necessary in general. See
`docs/paper-gaps/fbc25_positive_generalized_cocycle_block_index.tex`.

**Local fix (determinant sign):** The source invokes the positive-root bijection without
addressing that the determinant primitive can carry the sign of the regular permutation. We
first take the pointwise norm and then the positive root. See
`docs/paper-gaps/fbc25_positive_generalized_cocycle_determinant_sign.tex`.
-/

@[expose] public section

variable {G : Type} {X : Type*} [Group G] [MulAction G X]

namespace PositiveUnits

/-- The multiplicative embedding of nonnegative-real units into complex units. -/
def embedding : Units NNReal →* Units ℂ :=
  Units.map (Complex.ofRealHom.comp NNReal.toRealHom).toMonoidHom

/-- The norm of a complex unit, regarded as a nonnegative-real unit. -/
noncomputable def norm : Units ℂ →* Units NNReal :=
  Units.map nnNormHom.toMonoidHom

/-- Raising nonnegative-real units to a real power is a multiplicative map. -/
noncomputable def rpow (r : ℝ) : Units NNReal →* Units NNReal :=
  Units.map (NNReal.rpowMonoidHom r)

/-- The canonical positive real power of a complex unit: take its norm, apply `NNReal.rpow`,
and embed the result back into the complex units. -/
noncomputable def positiveRpow (r : ℝ) : Units ℂ →* Units ℂ :=
  embedding.comp ((rpow r).comp norm)

/-- A complex unit is strictly positive when it belongs to the image of the unit group of the
nonnegative reals. Since a unit of `ℝ≥0` is nonzero, this is exactly membership in the embedded
subgroup `ℝ_{>0} ⊆ ℂˣ`. -/
def IsPositive (z : Units ℂ) : Prop :=
  z ∈ Set.range embedding

/-- Taking the norm is a left inverse to the positive-unit embedding. -/
@[simp]
theorem norm_embedding (r : Units NNReal) : norm (embedding r) = r := by
  apply Units.ext
  apply NNReal.eq
  change ‖((r : NNReal) : ℂ)‖ = (r : NNReal)
  exact Complex.norm_of_nonneg r.val.val_nonneg

/-- A canonical positive real power is positive-valued. -/
theorem isPositive_positiveRpow (r : ℝ) (z : Units ℂ) : IsPositive (positiveRpow r z) :=
  ⟨rpow r (norm z), rfl⟩

/-- Positive real powers recover the usual `NNReal.rpow` on embedded positive units. -/
@[simp]
theorem positiveRpow_embedding (s : ℝ) (r : Units NNReal) :
    positiveRpow s (embedding r) = embedding (rpow s r) := by
  simp [positiveRpow]

/-- The positive `n`-th root raised to the `n`-th power recovers a positive complex unit. -/
theorem positiveRpow_inv_natCast_pow {z : Units ℂ} (hz : IsPositive z)
    {n : ℕ} (hn : n ≠ 0) : positiveRpow (n : ℝ)⁻¹ z ^ n = z := by
  obtain ⟨r, rfl⟩ := hz
  rw [positiveRpow_embedding, ← map_pow]
  apply congrArg embedding
  apply Units.ext
  simpa [rpow, Units.coe_map] using NNReal.rpow_inv_natCast_pow (r : NNReal) hn

end PositiveUnits

namespace PermutationCochains

/-- A permutation one-cochain is positive-valued when every label coordinate lies in the
embedded subgroup `ℝ_{>0} ⊆ ℂˣ`. -/
def IsPositiveValuedOne (c : G → representation G X ℂˣ) : Prop :=
  ∀ g x, PositiveUnits.IsPositive (oneCochainEquiv.symm c g x)

/-- Apply the canonical positive real-power homomorphism pointwise in label coordinates to a
permutation one-cochain. -/
noncomputable def positiveRpowOne (r : ℝ) (c : G → representation G X ℂˣ) :
    G → representation G X ℂˣ :=
  oneCochainEquiv (fun g x ↦ PositiveUnits.positiveRpow r (oneCochainEquiv.symm c g x))

/-- Label-coordinate evaluation of `positiveRpowOne`. -/
@[simp]
theorem oneCochainEquiv_symm_positiveRpowOne (r : ℝ) (c : G → representation G X ℂˣ)
    (g : G) (x : X) :
    oneCochainEquiv.symm (positiveRpowOne r c) g x =
      PositiveUnits.positiveRpow r (oneCochainEquiv.symm c g x) := by
  rw [positiveRpowOne, Equiv.symm_apply_apply]

/-- Pointwise positive real powers of permutation one-cochains are positive-valued. -/
theorem isPositiveValuedOne_positiveRpowOne (r : ℝ) (c : G → representation G X ℂˣ) :
    IsPositiveValuedOne (positiveRpowOne r c) := fun g x ↦ by
  rw [oneCochainEquiv_symm_positiveRpowOne]
  exact PositiveUnits.isPositive_positiveRpow r _

/-- Pointwise positive real powers commute with Mathlib's differential `d₁₂` in label
coordinates. -/
theorem twoCochainEquiv_symm_d₁₂_positiveRpowOne (r : ℝ) (c : G → representation G X ℂˣ)
    (x : X) (g h : G) :
    twoCochainEquiv.symm (groupCohomology.d₁₂ (representation G X ℂˣ) (positiveRpowOne r c))
        x g h =
      PositiveUnits.positiveRpow r
        (twoCochainEquiv.symm (groupCohomology.d₁₂ (representation G X ℂˣ) c) x g h) := by
  rw [twoCochainEquiv_symm_d₁₂, twoCochainEquiv_symm_d₁₂]
  simp [map_div, map_mul]

/-- A permutation two-cochain is positive-valued when every label coordinate lies in the
embedded subgroup `ℝ_{>0} ⊆ ℂˣ`. -/
def IsPositiveValuedTwo (F : G × G → representation G X ℂˣ) : Prop :=
  ∀ x g h, PositiveUnits.IsPositive (twoCochainEquiv.symm F x g h)

/-- The positive primitive obtained from the determinant one-cochain: take the pointwise norm
and then the positive `|G|`-th root. -/
noncomputable def positivePrimitive [Fintype G] (F : G × G → representation G X ℂˣ) :
    G → representation G X ℂˣ :=
  positiveRpowOne (Fintype.card G : ℝ)⁻¹ (determinantCochain F)

/-- The determinant/root primitive is positive-valued. -/
theorem isPositiveValuedOne_positivePrimitive [Fintype G]
    (F : G × G → representation G X ℂˣ) :
    IsPositiveValuedOne (positivePrimitive F) :=
  isPositiveValuedOne_positiveRpowOne _ _

/-- Every positive permutation two-cocycle of a finite group is a coboundary `d₁₂ c` with a
positive-valued one-cochain `c`.

The proof follows arXiv:2502.20257, `cor:positive_trivial`, lines 5950--5956. Unlike the
abbreviated notation in the source, the witness retains its label. The determinant supplied by
finite-group power trivialization is first replaced pointwise by its norm because permutation
signs need not be positive. -/
theorem exists_positive_d₁₂ [Finite G] {F : G × G → representation G X ℂˣ}
    (hF : F ∈ groupCohomology.cocycles₂ (representation G X ℂˣ))
    (hpos : IsPositiveValuedTwo F) :
    ∃ c : G → representation G X ℂˣ,
      IsPositiveValuedOne c ∧ F = groupCohomology.d₁₂ (representation G X ℂˣ) c := by
  let _ := Fintype.ofFinite G
  refine ⟨positivePrimitive F, isPositiveValuedOne_positivePrimitive F, ?_⟩
  apply twoCochainEquiv.symm.injective
  funext x g h
  let n := Fintype.card G
  have hn : n ≠ 0 := Fintype.card_ne_zero
  have hpow := nsmul_card_eq_d₁₂_apply hF x g h
  calc
    twoCochainEquiv.symm F x g h =
        PositiveUnits.positiveRpow (n : ℝ)⁻¹ (twoCochainEquiv.symm F x g h) ^ n :=
      (PositiveUnits.positiveRpow_inv_natCast_pow (hpos x g h) hn).symm
    _ = PositiveUnits.positiveRpow (n : ℝ)⁻¹ (twoCochainEquiv.symm F x g h ^ n) := by
      rw [map_pow]
    _ = PositiveUnits.positiveRpow (n : ℝ)⁻¹
        (twoCochainEquiv.symm
          (groupCohomology.d₁₂ (representation G X ℂˣ) (determinantCochain F)) x g h) := by
      rw [hpow]
    _ = twoCochainEquiv.symm
        (groupCohomology.d₁₂ (representation G X ℂˣ) (positivePrimitive F)) x g h := by
      exact (twoCochainEquiv_symm_d₁₂_positiveRpowOne (n : ℝ)⁻¹ (determinantCochain F) x g h).symm

/-- Under `F + hatTwo F = 0`, the positive primitive can be chosen to satisfy
`c + hatOne c = 0` as well.

Starting from a positive primitive `c₀`, this is exactly the source choice
`χ = sqrt (χ₀ / hat χ₀)` from arXiv:2502.20257, `cor:positive_trivial`, lines 5955--5959. -/
theorem exists_positive_d₁₂_hat_add_eq_zero [Finite G] {F : G × G → representation G X ℂˣ}
    (hF : F ∈ groupCohomology.cocycles₂ (representation G X ℂˣ))
    (hpos : IsPositiveValuedTwo F) (hhat : F + hatTwo F = 0) :
    ∃ c : G → representation G X ℂˣ,
      IsPositiveValuedOne c ∧
        F = groupCohomology.d₁₂ (representation G X ℂˣ) c ∧
          c + hatOne c = 0 := by
  obtain ⟨c₀, _, hc₀⟩ := exists_positive_d₁₂ hF hpos
  let c : G → representation G X ℂˣ := positiveRpowOne (2 : ℝ)⁻¹ (c₀ - hatOne c₀)
  refine ⟨c, isPositiveValuedOne_positiveRpowOne _ _, ?_, ?_⟩
  · apply twoCochainEquiv.symm.injective
    funext x g h
    rw [twoCochainEquiv_symm_d₁₂_positiveRpowOne, map_sub, ← hatTwo_d₁₂, ← hc₀,
      twoCochainEquiv_symm_sub]
    have hhatApply : twoCochainEquiv.symm F x g h * twoCochainEquiv.symm (hatTwo F) x g h = 1 := by
      have hpt := congrFun (congrFun (congrFun (congrArg twoCochainEquiv.symm hhat) x) g) h
      simpa only [twoCochainEquiv_symm_add, twoCochainEquiv_symm_zero] using hpt
    have hquot :
        twoCochainEquiv.symm F x g h / twoCochainEquiv.symm (hatTwo F) x g h =
          twoCochainEquiv.symm F x g h ^ 2 := by
      rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_left hhatApply, pow_two]
    rw [hquot, map_pow]
    exact (PositiveUnits.positiveRpow_inv_natCast_pow (hpos x g h) (by decide)).symm
  · apply oneCochainEquiv.symm.injective
    funext g x
    simp only [c, oneCochainEquiv_symm_add, oneCochainEquiv_symm_hatOne,
      oneCochainEquiv_symm_positiveRpowOne, oneCochainEquiv_symm_sub, oneCochainEquiv_symm_zero,
      inv_inv, inv_smul_smul]
    rw [← map_mul]
    simp

end PermutationCochains
