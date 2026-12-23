/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Cohomology.PermutationCochains
public import QICLean.Algebra.Cohomology.ScalarThreeCocycle
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar

/-!
# Scalar L-symbols as permutation-coefficient two-cochains

For a group `G` acting on a set `X`, an L-symbol `Lˣ_{g,h} ∈ ℂˣ` is represented directly as
a two-cochain `F : G × G → PermutationCochains.representation G X ℂˣ` via the coordinate
change `PermutationCochains.twoCochainEquiv`. Compatibility with a scalar three-cochain
`ω : G × G × G → ℂˣ` (arXiv:2502.20257, `eq:omega_and_Ls`) is the differential identity
`groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain ω`.

A joint scalar gauge by a scalar two-cochain `β : G × G → ℂˣ` and a permutation one-cochain
`c : G → representation G X ℂˣ` (arXiv:2502.20257, `eq:Lsymbgauge`) is the additive cochain
shift `F + constCochain β - groupCohomology.d₁₂ (representation G X ℂˣ) c`. This file records
its effect on `d₂₃` and on normalization (`IsNormalized₂`), the identity-axis and involution
relations of arXiv:2502.20257 (`eq:aux1`, `eq:aux2`, `eq:triv_Ls`), and compatibility of the
L-symbol of a family of nonzero matrices.

## Main definitions

* `PermutationCochains.IsNormalized₂`: triviality of a permutation two-cochain on both
  identity axes.

## Main results

* `PermutationCochains.d₂₃_add_constCochain_sub_d₁₂`: joint gauges transport `d₂₃ F = const ω`
  along the three-coboundary of `β`.
* `PermutationCochains.d₂₃_sub_d₁₂`: action gauges preserve `d₂₃ F = const ω`.
* `PermutationCochains.isNormalized₂_gauge_iff`, `PermutationCochains.IsNormalized₂.gauge`:
  normalization under a joint gauge.
* `PermutationCochains.apply_right_one_of_d₂₃_eq_const`,
  `PermutationCochains.apply_left_one_of_d₂₃_eq_const`: the identity-axis formulas `eq:aux1`
  and `eq:aux2`.
* `PermutationCochains.isNormalized₂_sub_d₁₂_of_d₂₃_eq_const`: an action gauge normalizes a
  two-cochain compatible with a normalized three-cochain.
* `PermutationCochains.apply_involution_of_d₂₃_eq_const`: the involution sign relation.
* `PermutationCochains.mem_cocycles₂_of_mul_eq_smul`,
  `PermutationCochains.isNormalized₂_of_mul_eq_smul`: cocyclicity and normalization for a
  family of nonzero matrices.

## References

* Franco-Rubio, Bochniak, Cirac, arXiv:2502.20257, `eq:Lsymbgauge`, `eq:omega_and_Ls`,
  `eq:triv_Ls`, `eq:aux1`, `eq:aux2`, and lines 4363--4368.
* Garre-Rubio, Lootens, Molnár, arXiv:2203.12563, lines 716--728 and 1830--1886.
-/

@[expose] public section

open ScalarCohomology

namespace PermutationCochains

variable {G : Type} {X : Type*} [Group G] [MulAction G X]

/-- Label-coordinate formula for the joint scalar gauge
`F + constCochain β - d₁₂ c` (arXiv:2502.20257, `eq:Lsymbgauge`). -/
theorem twoCochainEquiv_symm_gauge (F : G × G → representation G X ℂˣ)
    (β : G × G → ℂˣ) (c : G → representation G X ℂˣ) (x : X) (g h : G) :
    twoCochainEquiv.symm
        (F + constCochain (G := G) (X := X) β -
          groupCohomology.d₁₂ (representation G X ℂˣ) c) x g h =
      ((oneCochainEquiv.symm c (g * h) x * β (g, h)) /
        (oneCochainEquiv.symm c g (h • x) * oneCochainEquiv.symm c h x)) *
        twoCochainEquiv.symm F x g h := by
  rw [twoCochainEquiv_symm_sub, twoCochainEquiv_symm_add,
    twoCochainEquiv_symm_constCochain, twoCochainEquiv_symm_d₁₂]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ac_rfl

/-- Joint scalar gauges transport `d₂₃ F = constCochain ω` along the scalar coboundary of `β`
(arXiv:2502.20257, `eq:omega_and_Ls`, `eq:Lsymbgauge`, and `eq:omegagauge`). -/
theorem d₂₃_add_constCochain_sub_d₁₂ {F : G × G → representation G X ℂˣ}
    {ω : G × G × G → ℂˣ}
    (hF : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω)
    (β : G × G → ℂˣ) (c : G → representation G X ℂˣ) :
    groupCohomology.d₂₃ (representation G X ℂˣ)
        (F + constCochain (G := G) (X := X) β -
          groupCohomology.d₁₂ (representation G X ℂˣ) c) =
      constCochain (G := G) (X := X)
        ((fun p ↦ ((scalarRepresentationEquiv G).symm
          (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
            (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))) p)).toMul) * ω) := by
  rw [map_sub, map_add, hF, groupCohomology.d₁₂_comp_d₂₃_apply, sub_zero,
    d₂₃_constCochain, add_comm]
  rfl

/-- A pure action gauge (shifting by a one-coboundary `d₁₂ c`) preserves compatibility with
the same scalar three-cochain. -/
theorem d₂₃_sub_d₁₂ {F : G × G → representation G X ℂˣ} {ω : G × G × G → ℂˣ}
    (hF : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω)
    (c : G → representation G X ℂˣ) :
    groupCohomology.d₂₃ (representation G X ℂˣ)
        (F - groupCohomology.d₁₂ (representation G X ℂˣ) c) =
      constCochain (G := G) (X := X) ω := by
  rw [map_sub, hF, groupCohomology.d₁₂_comp_d₂₃_apply, sub_zero]

/-- A permutation two-cochain is normalized when it vanishes on both identity axes
`F (g, 1) = 0` and `F (1, g) = 0`. In label coordinates this is `Lˣ_{g,1} = Lˣ_{1,g} = 1`
(arXiv:2502.20257, `eq:triv_Ls`). -/
def IsNormalized₂ (F : G × G → representation G X ℂˣ) : Prop :=
  (∀ g, F (g, 1) = 0) ∧ (∀ g, F (1, g) = 0)

/-- Normalization of a permutation two-cochain in label coordinates. -/
theorem isNormalized₂_iff_label (F : G × G → representation G X ℂˣ) :
    IsNormalized₂ F ↔
      (∀ x g, twoCochainEquiv.symm F x g 1 = 1) ∧
        (∀ x g, twoCochainEquiv.symm F x 1 g = 1) := by
  constructor
  · rintro ⟨hr, hl⟩
    refine ⟨fun x g ↦ ?_, fun x g ↦ ?_⟩
    · change (F (g, 1)).toMul ((g * 1) • x) = 1
      rw [hr g]
      rfl
    · change (F (1, g)).toMul ((1 * g) • x) = 1
      rw [hl g]
      rfl
  · rintro ⟨hr, hl⟩
    refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
    · apply Additive.toMul.injective
      funext y
      have h := hr (g⁻¹ • y) g
      change (F (g, 1)).toMul ((g * 1) • (g⁻¹ • y)) = 1 at h
      rw [mul_one, smul_inv_smul] at h
      exact h
    · apply Additive.toMul.injective
      funext y
      have h := hl (g⁻¹ • y) g
      change (F (1, g)).toMul ((1 * g) • (g⁻¹ • y)) = 1 at h
      rw [one_mul, smul_inv_smul] at h
      exact h

/-- The exact right identity-axis formula for a joint scalar gauge. -/
theorem twoCochainEquiv_symm_gauge_right_one (F : G × G → representation G X ℂˣ)
    (β : G × G → ℂˣ) (c : G → representation G X ℂˣ) (x : X) (g : G) :
    twoCochainEquiv.symm
        (F + constCochain (G := G) (X := X) β -
          groupCohomology.d₁₂ (representation G X ℂˣ) c) x g 1 =
      (β (g, 1) / oneCochainEquiv.symm c 1 x) * twoCochainEquiv.symm F x g 1 := by
  rw [twoCochainEquiv_symm_gauge]
  simp only [mul_one, one_smul]
  apply Units.ext; push_cast; field_simp

/-- The exact left identity-axis formula for a joint scalar gauge. -/
theorem twoCochainEquiv_symm_gauge_left_one (F : G × G → representation G X ℂˣ)
    (β : G × G → ℂˣ) (c : G → representation G X ℂˣ) (x : X) (g : G) :
    twoCochainEquiv.symm
        (F + constCochain (G := G) (X := X) β -
          groupCohomology.d₁₂ (representation G X ℂˣ) c) x 1 g =
      (β (1, g) / oneCochainEquiv.symm c 1 (g • x)) * twoCochainEquiv.symm F x 1 g := by
  rw [twoCochainEquiv_symm_gauge]
  simp only [one_mul]
  apply Units.ext; push_cast; field_simp

/-- Exact characterization of when a joint scalar gauge is normalized. -/
theorem isNormalized₂_gauge_iff (F : G × G → representation G X ℂˣ)
    (β : G × G → ℂˣ) (c : G → representation G X ℂˣ) :
    IsNormalized₂
        (F + constCochain (G := G) (X := X) β -
          groupCohomology.d₁₂ (representation G X ℂˣ) c) ↔
      (∀ x g, β (g, 1) * twoCochainEquiv.symm F x g 1 = oneCochainEquiv.symm c 1 x) ∧
        (∀ x g, β (1, g) * twoCochainEquiv.symm F x 1 g =
          oneCochainEquiv.symm c 1 (g • x)) := by
  rw [isNormalized₂_iff_label]
  constructor
  · rintro ⟨hr, hl⟩
    refine ⟨fun x g ↦ ?_, fun x g ↦ ?_⟩
    · have h := hr x g
      rw [twoCochainEquiv_symm_gauge_right_one, div_mul_eq_mul_div, div_eq_one] at h
      exact h
    · have h := hl x g
      rw [twoCochainEquiv_symm_gauge_left_one, div_mul_eq_mul_div, div_eq_one] at h
      exact h
  · rintro ⟨hr, hl⟩
    refine ⟨fun x g ↦ ?_, fun x g ↦ ?_⟩
    · rw [twoCochainEquiv_symm_gauge_right_one, div_mul_eq_mul_div, div_eq_one]
      exact hr x g
    · rw [twoCochainEquiv_symm_gauge_left_one, div_mul_eq_mul_div, div_eq_one]
      exact hl x g

/-- Normalized joint gauges preserve normalized permutation two-cochains. -/
theorem IsNormalized₂.gauge {F : G × G → representation G X ℂˣ} (hF : IsNormalized₂ F)
    {β : G × G → ℂˣ} (hβ : ScalarCohomology.IsNormalized₂ β)
    {c : G → representation G X ℂˣ} (hc : c 1 = 0) :
    IsNormalized₂
      (F + constCochain (G := G) (X := X) β -
        groupCohomology.d₁₂ (representation G X ℂˣ) c) := by
  have hFl := (isNormalized₂_iff_label F).1 hF
  have hcl : ∀ x : X, oneCochainEquiv.symm c 1 x = 1 := fun x ↦ by
    change (c 1).toMul ((1 : G) • x) = 1
    rw [hc]
    rfl
  exact (isNormalized₂_gauge_iff F β c).2
    ⟨fun x g ↦ by simp [hβ.2, hFl.1, hcl], fun x g ↦ by simp [hβ.1, hFl.2, hcl]⟩

/-- Compatibility at `(g, 1, 1)` gives `Lˣ_{g,1} = Lˣ_{1,1} / ω(g, 1, 1)`
(arXiv:2502.20257, `eq:aux1`). -/
theorem apply_right_one_of_d₂₃_eq_const {F : G × G → representation G X ℂˣ}
    {ω : G × G × G → ℂˣ}
    (hF : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω)
    (x : X) (g : G) :
    twoCochainEquiv.symm F x g 1 = twoCochainEquiv.symm F x 1 1 / ω (g, 1, 1) := by
  have h := (d₂₃_eq_constCochain_iff F ω).1 hF x g 1 1
  simp only [mul_one, one_smul] at h
  calc
    twoCochainEquiv.symm F x g 1 =
        (ω (g, 1, 1) * twoCochainEquiv.symm F x g 1 * twoCochainEquiv.symm F x g 1) /
          (ω (g, 1, 1) * twoCochainEquiv.symm F x g 1) := by simp [div_eq_mul_inv]
    _ = (twoCochainEquiv.symm F x g 1 * twoCochainEquiv.symm F x 1 1) /
          (ω (g, 1, 1) * twoCochainEquiv.symm F x g 1) := by rw [← h]
    _ = twoCochainEquiv.symm F x 1 1 / ω (g, 1, 1) := by
      apply Units.ext; push_cast; field_simp

/-- Compatibility at `(1, 1, g)` gives `Lˣ_{1,g} = ω(1, 1, g) L^{g • x}_{1,1}`
(arXiv:2502.20257, `eq:aux2`). -/
theorem apply_left_one_of_d₂₃_eq_const {F : G × G → representation G X ℂˣ}
    {ω : G × G × G → ℂˣ}
    (hF : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω)
    (x : X) (g : G) :
    twoCochainEquiv.symm F x 1 g = ω (1, 1, g) * twoCochainEquiv.symm F (g • x) 1 1 := by
  have h := (d₂₃_eq_constCochain_iff F ω).1 hF x 1 1 g
  simp only [one_mul] at h
  apply mul_right_cancel (b := twoCochainEquiv.symm F x 1 g)
  simpa [mul_assoc] using h

/-- The one-cochain `γ_{g,x} = Lˣ_{1,1}` normalizes a permutation two-cochain compatible with
a normalized scalar three-cochain, as in arXiv:2203.12563, lines 716--728 and 1830--1839. -/
theorem isNormalized₂_sub_d₁₂_of_d₂₃_eq_const {F : G × G → representation G X ℂˣ}
    {ω : G × G × G → ℂˣ}
    (hF : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω)
    (hω : ScalarCohomology.IsNormalized₃ ω) :
    IsNormalized₂
      (F - groupCohomology.d₁₂ (representation G X ℂˣ)
        (oneCochainEquiv (fun _ x ↦ twoCochainEquiv.symm F x 1 1))) := by
  have h := (isNormalized₂_gauge_iff F (1 : G × G → ℂˣ)
    (oneCochainEquiv (fun _ x ↦ twoCochainEquiv.symm F x 1 1))).2
    ⟨fun x g ↦ by simpa [hω.2.2] using apply_right_one_of_d₂₃_eq_const hF x g,
      fun x g ↦ by simpa [hω.1] using apply_left_one_of_d₂₃_eq_const hF x g⟩
  simpa only [constCochain_one, add_zero] using h

/-- For an involution `g` and a normalized compatible permutation two-cochain,
`Lˣ_{g,g} = ω(g, g, g) L^{g • x}_{g,g}` (arXiv:2203.12563, lines 1830--1839 and 1886). -/
theorem apply_involution_of_d₂₃_eq_const {F : G × G → representation G X ℂˣ}
    {ω : G × G × G → ℂˣ}
    (hF : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω)
    (hn : IsNormalized₂ F) (x : X) {g : G} (hg : g * g = 1) :
    twoCochainEquiv.symm F x g g = ω (g, g, g) * twoCochainEquiv.symm F (g • x) g g := by
  have hnl := (isNormalized₂_iff_label F).1 hn
  simpa only [hg, hnl.1, hnl.2, one_mul, mul_one] using
    (d₂₃_eq_constCochain_iff F ω).1 hF x g g g

/-! ### Permutation two-cochains of a family of matrices -/

section Matrices

variable {n : Type*} [Fintype n]

/-- **The L-symbols of a family of nonzero matrices form a two-cocycle**: if
`S_{g, h • x} S_{h, x} = Lˣ_{g,h} S_{gh, x}` for nonzero matrices `S_{g,x}`, then the
associated permutation two-cochain lies in `groupCohomology.cocycles₂ (representation G X ℂˣ)`
(arXiv:2502.20257, lines 4363--4368 and 1920--1923). -/
theorem mem_cocycles₂_of_mul_eq_smul {S : G → X → Matrix n n ℂ}
    {F : G × G → representation G X ℂˣ}
    (hS : ∀ g x, S g x ≠ 0)
    (hF : ∀ x g h, S g (h • x) * S h x =
      ((twoCochainEquiv.symm F x g h : ℂˣ) : ℂ) • S (g * h) x) :
    F ∈ groupCohomology.cocycles₂ (representation G X ℂˣ) := by
  rw [mem_cocycles₂_iff_label]
  intro x g h k
  have h1 : S g (h • k • x) * S h (k • x) * S k x =
      (((twoCochainEquiv.symm F (k • x) g h : ℂˣ) : ℂ) *
        ((twoCochainEquiv.symm F x (g * h) k : ℂˣ) : ℂ)) • S (g * h * k) x := by
    rw [hF, Matrix.smul_mul, hF, smul_smul]
  have h2 : S g (h • k • x) * S h (k • x) * S k x =
      (((twoCochainEquiv.symm F x g (h * k) : ℂˣ) : ℂ) *
        ((twoCochainEquiv.symm F x h k : ℂˣ) : ℂ)) • S (g * h * k) x := by
    rw [Matrix.mul_assoc, hF, Matrix.mul_smul, ← mul_smul, hF, smul_smul, mul_assoc g h k,
      mul_comm ((twoCochainEquiv.symm F x h k : ℂˣ) : ℂ)]
  have h3 := smul_left_injective ℂ (hS (g * h * k) x) (h1.symm.trans h2)
  apply Units.ext
  simpa only [Units.val_mul] using h3.symm

/-- **Normalized matrix families give normalized permutation two-cochains**: if
`S_{g, h • x} S_{h, x} = Lˣ_{g,h} S_{gh, x}` for nonzero matrices with `S_{1,x} = 1`, then
the permutation two-cochain vanishes on both identity axes (arXiv:2502.20257, `eq:triv_Ls`). -/
theorem isNormalized₂_of_mul_eq_smul [DecidableEq n] {S : G → X → Matrix n n ℂ}
    {F : G × G → representation G X ℂˣ} (hS : ∀ g x, S g x ≠ 0) (hS₁ : ∀ x, S 1 x = 1)
    (hF : ∀ x g h, S g (h • x) * S h x =
      ((twoCochainEquiv.symm F x g h : ℂˣ) : ℂ) • S (g * h) x) :
    IsNormalized₂ F := by
  rw [isNormalized₂_iff_label]
  constructor
  · intro x g
    have h := hF x g 1
    rw [one_smul, hS₁, Matrix.mul_one, mul_one] at h
    exact Units.ext (smul_left_injective ℂ (hS g x) (by simpa using h.symm))
  · intro x g
    have h := hF x 1 g
    rw [hS₁, Matrix.one_mul, one_mul] at h
    exact Units.ext (smul_left_injective ℂ (hS g x) (by simpa using h.symm))

end Matrices

end PermutationCochains
