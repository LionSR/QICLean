/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Cohomology.GroupCohomologyDegreeThree
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar

/-!
# Cochains with permutation coefficients

For a left action of `G` on a set `X` of labels, the coefficient action on `X → M` is
`(g • f) x = f (g⁻¹ • x)`. It is scoped to avoid conflicting with pointwise actions.
The cochains and differentials are those of `Rep.ofMulDistribMulAction`.

The label-indexed coordinates of arXiv:2502.20257, `eq:omega_and_Ls` and `eq:Lsymbgauge`,
use the last group argument to act on a label. In left-module coordinates a two-cochain
is therefore `F(g,h)(x) = L^{(gh)⁻¹ • x}_{g,h}`. Merely currying the indices would give
the wrong differential for a nontrivial action. The equivalences below give this change
of coordinates and the corresponding one-cochain change.

No finiteness or transitivity assumption on the action is needed. The coefficient group
is arbitrary and commutative; complex units and the circle are special cases.

**Local fix (two-cochain coboundary index):** The source prints the ill-typed factor
`fˣ_{gh,x}` at arXiv:2502.20257, lines 5918--5921, where the final group index must
be `k`. The two-to-three differential formulas below recover the corrected factor
`Lˣ_{gh,k}`. See `docs/paper-gaps/fbc25_two_cochain_coboundary_index_typo.tex`.

Moved from TNLean, `TNLean/Algebra/PermutationCochains.lean` at commit `b554532dee`
(Apache-2.0).
Changes: the `TNLean.Algebra` namespace prefix is dropped; `permutationMulDistribMulAction`
is declared as `@[scoped instance] def`; docstrings are rewritten in group-action language.

## Main definitions

* `PermutationCochains.permutationMulDistribMulAction`: the scoped left action
  `(g • f) x = f (g⁻¹ • x)` on `X → M`.
* `PermutationCochains.representation`: the integral representation on `Additive (X → M)`.
* `PermutationCochains.oneCochainEquiv`, `PermutationCochains.twoCochainEquiv`: coordinate
  equivalences between label-indexed cochains and left-module inhomogeneous cochains.

## Main results

* `PermutationCochains.d₁₂_oneCochainEquiv_apply`,
  `PermutationCochains.d₂₃_twoCochainEquiv_apply`,
  `PermutationCochains.d_twoCochainEquiv_apply`: Mathlib's differentials in label coordinates.
* `PermutationCochains.d₂₃_eq_const_iff`, `PermutationCochains.d_eq_const_iff`:
  compatibility with a scalar three-cochain as equality of the differential with a constant
  function on `X`.

## References

* Franco-Rubio, Bochniak, Cirac, arXiv:2502.20257, `eq:omega_and_Ls`, `eq:Lsymbgauge`,
  and lines 5914--5921.
-/

@[expose] public section

namespace PermutationCochains

universe u v w

section Cochains

variable {G : Type u} {X : Type v} {M : Type w}
  [Group G] [MulAction G X] [CommGroup M]

set_option warn.classDefReducibility false in
/-- The permutation action on functions, `(g • f)(x) = f(g⁻¹ • x)`.
It is scoped because function spaces also carry pointwise actions. -/
@[scoped instance] def permutationMulDistribMulAction : MulDistribMulAction G (X → M) where
  smul g f x := f (g⁻¹ • x)
  one_smul f := funext fun x ↦ congrArg f (by simp)
  mul_smul g h f := funext fun x ↦ congrArg f (by simp [mul_smul])
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- The integral representation on the additive form of the permutation coefficient group. -/
abbrev representation (G : Type u) (X : Type v) (M : Type w)
    [Group G] [MulAction G X] [CommGroup M] : Rep.{max v w} ℤ G :=
  Rep.ofMulDistribMulAction G (X → M)

/-- Evaluation of the permutation representation. -/
@[simp]
theorem representation_ρ_apply (g : G) (f : representation G X M) (x : X) :
    ((representation G X M).ρ g f).toMul x = f.toMul (g⁻¹ • x) := rfl

/-- Label-indexed one-cochains in the left-module coordinates of group cohomology.
The coordinate convention is arXiv:2502.20257, lines 5914--5917. -/
def oneCochainEquiv : (G → X → M) ≃ (G → representation G X M) where
  toFun γ g := Additive.ofMul (fun x ↦ γ g (g⁻¹ • x))
  invFun f g x := (f g).toMul (g • x)
  left_inv γ := by
    funext g x
    change γ g (g⁻¹ • (g • x)) = γ g x
    rw [inv_smul_smul]
  right_inv f := by
    funext g
    apply Additive.toMul.injective
    funext x
    change (f g).toMul (g • (g⁻¹ • x)) = (f g).toMul x
    rw [smul_inv_smul]

/-- Label-indexed two-cochains in left-module coordinates:
`F(g,h)(x) = L^{(gh)⁻¹ • x}_{g,h}` (arXiv:2502.20257, `eq:omega_and_Ls`). -/
def twoCochainEquiv : (X → G → G → M) ≃ (G × G → representation G X M) where
  toFun L p := Additive.ofMul (fun x ↦ L ((p.1 * p.2)⁻¹ • x) p.1 p.2)
  invFun f x g h := (f (g, h)).toMul ((g * h) • x)
  left_inv L := by
    funext x g h
    change L ((g * h)⁻¹ • ((g * h) • x)) g h = L x g h
    rw [inv_smul_smul]
  right_inv f := by
    funext p
    apply Additive.toMul.injective
    funext x
    change (f p).toMul ((p.1 * p.2) • ((p.1 * p.2)⁻¹ • x)) = (f p).toMul x
    rw [smul_inv_smul]

/-- Label-indexed three-cochains in left-module coordinates:
`F(g,h,k)(x) = ω^{(ghk)⁻¹ • x}_{g,h,k}` (arXiv:2502.20257, line 5922). -/
def threeCochainEquiv : (X → G → G → G → M) ≃ (G × G × G → representation G X M) where
  toFun ω p := Additive.ofMul (fun x ↦ ω ((p.1 * p.2.1 * p.2.2)⁻¹ • x) p.1 p.2.1 p.2.2)
  invFun f x g h k := (f (g, h, k)).toMul ((g * h * k) • x)
  left_inv ω := by
    funext x g h k
    change ω ((g * h * k)⁻¹ • ((g * h * k) • x)) g h k = ω x g h k
    rw [inv_smul_smul]
  right_inv f := by
    funext p
    apply Additive.toMul.injective
    funext x
    change (f p).toMul ((p.1 * p.2.1 * p.2.2) • ((p.1 * p.2.1 * p.2.2)⁻¹ • x)) = (f p).toMul x
    rw [smul_inv_smul]

/-- Embed a label-independent cochain `ι → M` into cochains valued in the permutation
representation as constant functions on `X`. -/
abbrev constCochain {ι : Type*} (f : ι → M) : ι → representation G X M :=
  fun p ↦ Additive.ofMul (Function.const X (f p))

@[simp]
theorem constCochain_one {ι : Type*} :
    constCochain (G := G) (X := X) (1 : ι → M) = 0 := rfl

@[simp]
theorem constCochain_mul {ι : Type*} (f h : ι → M) :
    constCochain (G := G) (X := X) (f * h) =
      constCochain (G := G) (X := X) f + constCochain (G := G) (X := X) h := rfl

@[simp]
theorem constCochain_inv {ι : Type*} (f : ι → M) :
    constCochain (G := G) (X := X) f⁻¹ = -constCochain (G := G) (X := X) f := rfl

@[simp]
theorem constCochain_div {ι : Type*} (f h : ι → M) :
    constCochain (G := G) (X := X) (f / h) =
      constCochain (G := G) (X := X) f - constCochain (G := G) (X := X) h := rfl

@[simp]
theorem oneCochainEquiv_symm_zero (g : G) (x : X) :
    oneCochainEquiv.symm (0 : G → representation G X M) g x = 1 := rfl

@[simp]
theorem oneCochainEquiv_symm_add (c₁ c₂ : G → representation G X M) (g : G) (x : X) :
    oneCochainEquiv.symm (c₁ + c₂) g x =
      oneCochainEquiv.symm c₁ g x * oneCochainEquiv.symm c₂ g x := rfl

@[simp]
theorem oneCochainEquiv_symm_neg (c : G → representation G X M) (g : G) (x : X) :
    oneCochainEquiv.symm (-c) g x = (oneCochainEquiv.symm c g x)⁻¹ := rfl

@[simp]
theorem oneCochainEquiv_symm_sub (c₁ c₂ : G → representation G X M) (g : G) (x : X) :
    oneCochainEquiv.symm (c₁ - c₂) g x =
      oneCochainEquiv.symm c₁ g x / oneCochainEquiv.symm c₂ g x := rfl

@[simp]
theorem twoCochainEquiv_symm_zero (x : X) (g h : G) :
    twoCochainEquiv.symm (0 : G × G → representation G X M) x g h = 1 := rfl

@[simp]
theorem twoCochainEquiv_symm_add (F₁ F₂ : G × G → representation G X M) (x : X) (g h : G) :
    twoCochainEquiv.symm (F₁ + F₂) x g h =
      twoCochainEquiv.symm F₁ x g h * twoCochainEquiv.symm F₂ x g h := rfl

@[simp]
theorem twoCochainEquiv_symm_neg (F : G × G → representation G X M) (x : X) (g h : G) :
    twoCochainEquiv.symm (-F) x g h = (twoCochainEquiv.symm F x g h)⁻¹ := rfl

@[simp]
theorem twoCochainEquiv_symm_sub (F₁ F₂ : G × G → representation G X M) (x : X) (g h : G) :
    twoCochainEquiv.symm (F₁ - F₂) x g h =
      twoCochainEquiv.symm F₁ x g h / twoCochainEquiv.symm F₂ x g h := rfl

@[simp]
theorem twoCochainEquiv_symm_nsmul (n : ℕ) (F : G × G → representation G X M) (x : X) (g h : G) :
    twoCochainEquiv.symm (n • F) x g h = twoCochainEquiv.symm F x g h ^ n := rfl

@[simp]
theorem twoCochainEquiv_symm_constCochain (β : G × G → M) (x : X) (g h : G) :
    twoCochainEquiv.symm (constCochain (G := G) (X := X) β) x g h = β (g, h) := rfl

@[simp]
theorem oneCochainEquiv_one :
    oneCochainEquiv (1 : G → X → M) = (0 : G → representation G X M) := rfl

@[simp]
theorem oneCochainEquiv_mul (γ₁ γ₂ : G → X → M) :
    oneCochainEquiv (γ₁ * γ₂) = oneCochainEquiv γ₁ + oneCochainEquiv γ₂ := rfl

@[simp]
theorem oneCochainEquiv_inv (γ : G → X → M) :
    oneCochainEquiv γ⁻¹ = -oneCochainEquiv γ := rfl

@[simp]
theorem oneCochainEquiv_div (γ₁ γ₂ : G → X → M) :
    oneCochainEquiv (γ₁ / γ₂) = oneCochainEquiv γ₁ - oneCochainEquiv γ₂ := rfl

@[simp]
theorem twoCochainEquiv_one :
    twoCochainEquiv (1 : X → G → G → M) = (0 : G × G → representation G X M) := rfl

@[simp]
theorem twoCochainEquiv_mul (L₁ L₂ : X → G → G → M) :
    twoCochainEquiv (L₁ * L₂) = twoCochainEquiv L₁ + twoCochainEquiv L₂ := rfl

@[simp]
theorem twoCochainEquiv_inv (L : X → G → G → M) :
    twoCochainEquiv L⁻¹ = -twoCochainEquiv L := rfl

@[simp]
theorem twoCochainEquiv_div (L₁ L₂ : X → G → G → M) :
    twoCochainEquiv (L₁ / L₂) = twoCochainEquiv L₁ - twoCochainEquiv L₂ := rfl

end Cochains

/-! Mathlib's differentials `inhomogeneousCochains.d`, `groupCohomology.d₁₂`, and
`groupCohomology.d₂₃` place the acting group `G` in the universe of the coefficient ring `ℤ`
(`Type`), while the coefficient module `X → M` may live in any universe. Accordingly, the
differential identities below fix `G : Type` and allow arbitrary `X : Type v` and `M : Type w`. -/

section Differentials

variable {G : Type} {X : Type v} {M : Type w}
  [Group G] [MulAction G X] [CommGroup M]

set_option backward.isDefEq.respectTransparency false in
/-- The second inhomogeneous differential in tuple coordinates, with coefficients
in a permutation representation of any universe. -/
theorem inhomogeneous_d₂_apply (f : G × G → representation G X M) (p : Fin 3 → G) :
    inhomogeneousCochains.d (representation G X M) 2 (fun q ↦ f (q 0, q 1)) p =
      (representation G X M).ρ (p 0) (f (p 1, p 2)) - f (p 0 * p 1, p 2) +
        f (p 0, p 1 * p 2) - f (p 0, p 1) := by
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_three]
  simp only [Fin.contractNth, sub_eq_add_neg, add_assoc, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.reduceAdd, pow_succ', pow_zero, mul_neg_one, neg_neg, mul_one,
    neg_smul, one_smul]
  rfl

/-- The differential of a label-indexed two-cochain in inhomogeneous coordinates,
for arbitrary universes of labels and coefficients (arXiv:2502.20257, lines 5918--5921). -/
theorem d_twoCochainEquiv_apply (L : X → G → G → M) (g h k : G) (x : X) :
    ((Rep.toAdditive (M := G) (G := X → M))
      (inhomogeneousCochains.d (representation G X M) 2
        (fun p ↦ twoCochainEquiv L (p 0, p 1)) ![g, h, k])).toMul
        ((g * h * k) • x) =
      (L x g (h * k) * L x h k) / (L (k • x) g h * L x (g * h) k) := by
  rw [inhomogeneous_d₂_apply]
  change L ((h * k)⁻¹ • (g⁻¹ • ((g * h * k) • x))) h k /
      L (((g * h) * k)⁻¹ • ((g * h * k) • x)) (g * h) k *
      L ((g * (h * k))⁻¹ • ((g * h * k) • x)) g (h * k) /
      L ((g * h)⁻¹ • ((g * h * k) • x)) g h = _
  simp [mul_smul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The L-symbol compatibility equation is a differential identity for arbitrary universes
of labels (arXiv:2502.20257, `eq:omega_and_Ls`). -/
theorem d_eq_const_iff (L : X → G → G → M) (ω : G → G → G → M) :
    inhomogeneousCochains.d (representation G X M) 2
        (fun p ↦ twoCochainEquiv L (p 0, p 1)) =
      (fun p ↦ Additive.ofMul (fun _ : X ↦ ω (p 0) (p 1) (p 2))) ↔
      ∀ x g h k, L x g (h * k) * L x h k =
        ω g h k * L (k • x) g h * L x (g * h) k := by
  constructor
  · intro hω x g h k
    have he := congrArg (fun f ↦ ((Rep.toAdditive (M := G) (G := X → M))
      (f ![g, h, k])).toMul ((g * h * k) • x)) hω
    rw [d_twoCochainEquiv_apply] at he
    change _ = ω g h k at he
    simpa [mul_assoc] using (div_eq_iff_eq_mul.mp he)
  · intro hω
    funext p
    apply (Rep.toAdditive (M := G) (G := X → M)).injective
    apply Additive.toMul.injective
    funext y
    have he := d_twoCochainEquiv_apply L (p 0) (p 1) (p 2)
      ((p 0 * p 1 * p 2)⁻¹ • y)
    have hp : ![p 0, p 1, p 2] = p := by
      funext i
      fin_cases i <;> rfl
    simp only [hp, smul_inv_smul] at he
    rw [he]
    change _ = ω (p 0) (p 1) (p 2)
    exact div_eq_iff_eq_mul.mpr (by
      simpa [mul_assoc] using hω ((p 0 * p 1 * p 2)⁻¹ • y) (p 0) (p 1) (p 2))

/-- The one-to-two differential in label coordinates is the coboundary of
arXiv:2502.20257, lines 5914--5917. -/
theorem d₁₂_oneCochainEquiv_apply (γ : G → X → M) (g h : G) (x : X) :
    ((Rep.toAdditive (M := G) (G := X → M))
      ((groupCohomology.d₁₂ (representation G X M)) (oneCochainEquiv γ) (g, h))).toMul
        ((g * h) • x) =
      γ g (h • x) * γ h x / γ (g * h) x := by
  change γ h (h⁻¹ • (g⁻¹ • ((g * h) • x))) /
      γ (g * h) ((g * h)⁻¹ • ((g * h) • x)) *
      γ g (g⁻¹ • ((g * h) • x)) = _
  simp [mul_smul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The two-to-three differential in label coordinates is the corrected coboundary of
arXiv:2502.20257, lines 5918--5921. -/
theorem d₂₃_twoCochainEquiv_apply (L : X → G → G → M) (g h k : G) (x : X) :
    ((Rep.toAdditive (M := G) (G := X → M))
      ((groupCohomology.d₂₃ (representation G X M)) (twoCochainEquiv L) (g, h, k))).toMul
        ((g * h * k) • x) =
      (L x g (h * k) * L x h k) / (L (k • x) g h * L x (g * h) k) := by
  change L ((h * k)⁻¹ • (g⁻¹ • ((g * h * k) • x))) h k /
      L (((g * h) * k)⁻¹ • ((g * h * k) • x)) (g * h) k *
      L ((g * (h * k))⁻¹ • ((g * h * k) • x)) g (h * k) /
      L ((g * h)⁻¹ • ((g * h * k) • x)) g h = _
  simp [mul_smul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- Compatibility with a scalar three-cochain is equality of the differential with
its constant-function image (arXiv:2502.20257, `eq:omega_and_Ls`).
The statement uses Mathlib's differential directly. -/
theorem d₂₃_eq_const_iff (L : X → G → G → M) (ω : G → G → G → M) :
    (groupCohomology.d₂₃ (representation G X M)) (twoCochainEquiv L) =
        (fun p ↦ Additive.ofMul (fun _ : X ↦ ω p.1 p.2.1 p.2.2)) ↔
      ∀ x g h k, L x g (h * k) * L x h k =
        ω g h k * L (k • x) g h * L x (g * h) k := by
  constructor
  · intro hω x g h k
    have he := congrArg (fun f ↦ ((Rep.toAdditive (M := G) (G := X → M))
      (f (g, h, k))).toMul ((g * h * k) • x)) hω
    rw [d₂₃_twoCochainEquiv_apply] at he
    change _ = ω g h k at he
    simpa [mul_assoc] using (div_eq_iff_eq_mul.mp he)
  · intro hω
    funext p
    rcases p with ⟨g, h, k⟩
    apply (Rep.toAdditive (M := G) (G := X → M)).injective
    apply Additive.toMul.injective
    funext y
    have he := d₂₃_twoCochainEquiv_apply L g h k ((g * h * k)⁻¹ • y)
    simp only [smul_inv_smul] at he
    rw [he]
    change _ = ω g h k
    exact div_eq_iff_eq_mul.mpr (by simpa [mul_assoc] using hω ((g * h * k)⁻¹ • y) g h k)

/-- The three-to-four differential in label coordinates (arXiv:2502.20257, line 5922). -/
theorem d₃₄_threeCochainEquiv_apply (ω : X → G → G → G → M) (g h k l : G) (x : X) :
    ((Rep.toAdditive (M := G) (G := X → M))
      ((groupCohomology.d₃₄ (representation G X M)) (threeCochainEquiv ω) (g, h, k, l))).toMul
        ((g * h * k * l) • x) =
      (ω (l • x) g h k * ω x g (h * k) l * ω x h k l) /
        (ω x (g * h) k l * ω x g h (k * l)) := by
  change ω ((h * k * l)⁻¹ • (g⁻¹ • ((g * h * k * l) • x))) h k l /
      ω (((g * h) * k * l)⁻¹ • ((g * h * k * l) • x)) (g * h) k l *
      ω ((g * (h * k) * l)⁻¹ • ((g * h * k * l) • x)) g (h * k) l /
      ω ((g * h * (k * l))⁻¹ • ((g * h * k * l) • x)) g h (k * l) *
      ω ((g * h * k)⁻¹ • ((g * h * k * l) • x)) g h k = _
  simp [mul_smul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The one-to-two differential evaluated in label coordinates via `twoCochainEquiv.symm`. -/
theorem twoCochainEquiv_symm_d₁₂ (c : G → representation G X M) (x : X) (g h : G) :
    twoCochainEquiv.symm ((groupCohomology.d₁₂ (representation G X M)) c) x g h =
      oneCochainEquiv.symm c g (h • x) * oneCochainEquiv.symm c h x /
        oneCochainEquiv.symm c (g * h) x := by
  have h := d₁₂_oneCochainEquiv_apply (oneCochainEquiv.symm c) g h x
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- The differential of a constant permutation two-cochain is the constant three-coboundary. -/
theorem d₂₃_constCochain (β : G × G → M) :
    groupCohomology.d₂₃ (representation G X M) (constCochain (G := G) (X := X) β) =
      constCochain (G := G) (X := X) (fun p : G × G × G ↦
        β (p.2.1, p.2.2) / β (p.1 * p.2.1, p.2.2) * β (p.1, p.2.1 * p.2.2) / β (p.1, p.2.1)) :=
  rfl

/-- Compatibility of a permutation two-cochain with a scalar three-cochain `ω : G³ → M` in tuple
coordinates is equality of Mathlib's `d₂₃` with the constant cochain `constCochain ω`
(arXiv:2502.20257, `eq:omega_and_Ls`). -/
theorem d₂₃_eq_constCochain_iff (F : G × G → representation G X M) (ω : G × G × G → M) :
    groupCohomology.d₂₃ (representation G X M) F = constCochain (G := G) (X := X) ω ↔
      ∀ x g h k,
        twoCochainEquiv.symm F x g (h * k) * twoCochainEquiv.symm F x h k =
          ω (g, h, k) * twoCochainEquiv.symm F (k • x) g h *
            twoCochainEquiv.symm F x (g * h) k := by
  have h := d₂₃_eq_const_iff (twoCochainEquiv.symm F) (fun g h k ↦ ω (g, h, k))
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- Membership in Mathlib's `cocycles₂` of the permutation representation is the generalized
two-cocycle equation in label coordinates (arXiv:2502.20257, `lemma:G_cocycle`). -/
theorem mem_cocycles₂_iff_label (F : G × G → representation G X M) :
    F ∈ groupCohomology.cocycles₂ (representation G X M) ↔
      ∀ x g h k,
        twoCochainEquiv.symm F x g (h * k) * twoCochainEquiv.symm F x h k =
          twoCochainEquiv.symm F (k • x) g h * twoCochainEquiv.symm F x (g * h) k := by
  have h := d₂₃_eq_constCochain_iff F (1 : G × G × G → M)
  rw [constCochain_one] at h
  simpa only [groupCohomology.cocycles₂, LinearMap.mem_ker, Pi.one_apply, one_mul] using h

end Differentials

end PermutationCochains
