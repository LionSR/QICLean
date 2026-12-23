/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Cohomology.ScalarThreeCocycleCyclicInvariant
public import QICLean.Algebra.Cohomology.LSymbol
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar

/-!
# Scalar permutation-cochain identities for domain walls

The scalar steps of arXiv:2405.00439, Section IV.C (lines 2013--2036), for a permutation
two-cochain `F : G × G → PermutationCochains.representation G X ℂˣ` with constant differential
`d₂₃ F = constCochain ω` (the equation `coupledpent` of the source):

* the interchange product `∏_{k<n} L^{gx}_{g,g^k} / L^x_{g,g^k}` is the inverse cyclic invariant
  `(∏_{k<n} ω(g,g^k,g))⁻¹` when `g^n = 1` (`Intequiv`);
* the ratio `(a, b) ↦ L^y_{a,b} / L^z_{a,b}` is a two-cocycle on Mathlib's `fixingSubgroup` of
  `{y, z}`, stated with Mathlib's `groupCohomology.IsMulCocycle₂`.

## Main results

* `PermutationCochains.prod_div_eq_inv_cyclicInvariant`,
  `PermutationCochains.prod_Ico_div_eq_inv_cyclicInvariant`
* `PermutationCochains.ratioCocycle_isMulCocycle₂`

## References
- [arXiv:2405.00439](https://arxiv.org/abs/2405.00439) -- Garre-Rubio, Schuch,
  *Fractional domain wall statistics in spin chains with anomalous symmetries*
-/

@[expose] public section

open ScalarCohomology

namespace PermutationCochains

variable {G : Type} {X : Type*} [Group G] [MulAction G X]

/-- **The interchange product of L-symbols is the inverse cyclic invariant.** If
`d₂₃ F = constCochain ω` and `g ^ n = 1`, then
`∏_{k<n} L^{gx}_{g,g^k} / L^x_{g,g^k} = (∏_{k<n} ω(g,g^k,g))⁻¹`.

Source: arXiv:2405.00439, `Intequiv`, lines 2017--2023, second equality, which uses
`coupledpent` at `(g, g^i, g)`. -/
theorem prod_div_eq_inv_cyclicInvariant {F : G × G → representation G X ℂˣ}
    {ω : G × G × G → ℂˣ}
    (hF : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω)
    (x : X) {g : G} {n : ℕ} (hg : g ^ n = 1) :
    ∏ k ∈ Finset.range n,
        twoCochainEquiv.symm F (g • x) g (g ^ k) / twoCochainEquiv.symm F x g (g ^ k) =
      (ScalarCohomology.cyclicInvariant ω g n)⁻¹ := by
  have hterm : ∀ k : ℕ,
      twoCochainEquiv.symm F (g • x) g (g ^ k) / twoCochainEquiv.symm F x g (g ^ k) =
        (ω (g, g ^ k, g))⁻¹ *
          ((twoCochainEquiv.symm F x g (g ^ (k + 1)) / twoCochainEquiv.symm F x g (g ^ k)) *
            (twoCochainEquiv.symm F x (g ^ (k + 1)) g /
              twoCochainEquiv.symm F x (g ^ k) g)⁻¹) := by
    intro k
    have h := (d₂₃_eq_constCochain_iff F ω).1 hF x g (g ^ k) g
    rw [← pow_succ, ← pow_succ'] at h
    apply Units.ext
    have h' := congrArg Units.val h
    simp only [Units.val_mul] at h'
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
    have h1 := (twoCochainEquiv.symm F (g • x) g (g ^ k)).ne_zero
    have h2 := (twoCochainEquiv.symm F x g (g ^ k)).ne_zero
    have h3 := (twoCochainEquiv.symm F x (g ^ k) g).ne_zero
    have h4 := (twoCochainEquiv.symm F x (g ^ (k + 1)) g).ne_zero
    have h5 := (ω (g, g ^ k, g)).ne_zero
    field_simp
    linear_combination -h'
  simp only [hterm, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    Finset.prod_range_div (fun k ↦ twoCochainEquiv.symm F x g (g ^ k)),
    Finset.prod_range_div (fun k ↦ twoCochainEquiv.symm F x (g ^ k) g),
    hg, pow_zero, div_self', inv_one, mul_one, ScalarCohomology.cyclicInvariant]

/-- The ratio `L^y_{a,b} / L^z_{a,b}` on the subgroup fixing `y` and `z`. -/
def ratioCocycle (F : G × G → representation G X ℂˣ) (y z : X) :
    ScalarCocycle (fixingSubgroup G ({y, z} : Set X)) :=
  fun p ↦ twoCochainEquiv.symm F y p.1 p.2 / twoCochainEquiv.symm F z p.1 p.2

/-- **The L-symbol ratio is a two-cocycle on the subgroup fixing two points** (arXiv:2405.00439,
lines 2028--2034): if `d₂₃ F = constCochain ω`, then `(a, b) ↦ L^y_{a,b} / L^z_{a,b}` satisfies
the two-cocycle equation on the elements fixing `y` and `z`; the three-cocycle cancels in the
ratio. -/
theorem ratioCocycle_isMulCocycle₂ {F : G × G → representation G X ℂˣ}
    {ω : G × G × G → ℂˣ}
    (hF : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω)
    (y z : X) : groupCohomology.IsMulCocycle₂ (ratioCocycle F y z) := by
  rw [isMulCocycle₂_iff]
  rintro ⟨a, -⟩ ⟨b, -⟩ ⟨c, hc⟩
  have hy := (d₂₃_eq_constCochain_iff F ω).1 hF y a b c
  have hz := (d₂₃_eq_constCochain_iff F ω).1 hF z a b c
  rw [((mem_fixingSubgroup_iff G).mp hc) y (by simp)] at hy
  rw [((mem_fixingSubgroup_iff G).mp hc) z (by simp)] at hz
  simp only [ratioCocycle, Subgroup.coe_mul]
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (twoCochainEquiv.symm F y a b),
    mul_comm (twoCochainEquiv.symm F z a b)]
  rw [show twoCochainEquiv.symm F y (a * b) c * twoCochainEquiv.symm F y a b =
        (ω (a, b, c))⁻¹ *
          (twoCochainEquiv.symm F y a (b * c) * twoCochainEquiv.symm F y b c) by
      rw [mul_comm, hy]; group,
    show twoCochainEquiv.symm F z (a * b) c * twoCochainEquiv.symm F z a b =
        (ω (a, b, c))⁻¹ *
          (twoCochainEquiv.symm F z a (b * c) * twoCochainEquiv.symm F z b c) by
      rw [mul_comm, hz]; group]
  rw [mul_div_mul_left_eq_div]

/-- **The interchange product over the source's range.** For normalized permutation two-cochains
the factor `k = 0` is one, and the product of `prod_div_eq_inv_cyclicInvariant` is the source's
`∏_{i=1}^{n-1} L^{gx}_{g,g^i} / L^x_{g,g^i}`.

Source: arXiv:2405.00439, `Intequiv`, lines 2017--2023, middle expression. -/
theorem prod_Ico_div_eq_inv_cyclicInvariant {F : G × G → representation G X ℂˣ}
    {ω : G × G × G → ℂˣ}
    (hF : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω)
    (hFn : IsNormalized₂ F) (x : X) {g : G} {n : ℕ} (hg : g ^ n = 1) :
    ∏ k ∈ Finset.Ico 1 n,
        twoCochainEquiv.symm F (g • x) g (g ^ k) / twoCochainEquiv.symm F x g (g ^ k) =
      (ScalarCohomology.cyclicInvariant ω g n)⁻¹ := by
  rw [← prod_div_eq_inv_cyclicInvariant hF x hg]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot hn]
    have h1 := ((isNormalized₂_iff_label F).1 hFn).1
    simp [h1]

end PermutationCochains
