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

/-!
# Inversion of permutation-coefficient cochains

This file formalizes the hat operation from arXiv:2502.20257, line 5912, on Mathlib's
permutation-coefficient one- and two-cochains `G → representation G X ℂˣ` and
`G × G → representation G X ℂˣ`. In label coordinates the operations are

`(hatOne c)ˣ_g = c^{g • x}_{g⁻¹}`

and

`(hatTwo F)ˣ_{g,h} = F^{gh • x}_{h⁻¹,g⁻¹}`.

Both operations are additive involutions and commute with Mathlib's differential `d₁₂`.
-/

@[expose] public section

namespace PermutationCochains

variable {G : Type} {X : Type*} [Group G] [MulAction G X]

/-- The label-dependent hat operation on permutation one-cochains:
`(hatOne c)ˣ_g = c^{g • x}_{g⁻¹}`.

This is arXiv:2502.20257, line 5912, specialized to one group index. -/
def hatOne (c : G → representation G X ℂˣ) : G → representation G X ℂˣ :=
  oneCochainEquiv (fun g x ↦ oneCochainEquiv.symm c g⁻¹ (g • x))

/-- Label-coordinate formula for `hatOne`. -/
@[simp]
theorem oneCochainEquiv_symm_hatOne (c : G → representation G X ℂˣ) (g : G) (x : X) :
    oneCochainEquiv.symm (hatOne c) g x = oneCochainEquiv.symm c g⁻¹ (g • x) := by
  rw [hatOne, Equiv.symm_apply_apply]

/-- The hat operation on permutation one-cochains is an involution. -/
@[simp]
theorem hatOne_hatOne (c : G → representation G X ℂˣ) : hatOne (hatOne c) = c := by
  apply oneCochainEquiv.symm.injective
  funext g x
  simp

/-- The hat operation preserves the zero one-cochain. -/
@[simp]
theorem hatOne_zero : hatOne (0 : G → representation G X ℂˣ) = 0 := by
  apply oneCochainEquiv.symm.injective
  funext g x
  simp

/-- The hat operation preserves addition of permutation one-cochains. -/
@[simp]
theorem hatOne_add (c₁ c₂ : G → representation G X ℂˣ) :
    hatOne (c₁ + c₂) = hatOne c₁ + hatOne c₂ := by
  apply oneCochainEquiv.symm.injective
  funext g x
  simp

/-- The hat operation preserves negation of permutation one-cochains. -/
@[simp]
theorem hatOne_neg (c : G → representation G X ℂˣ) : hatOne (-c) = -hatOne c := by
  apply oneCochainEquiv.symm.injective
  funext g x
  simp

/-- The hat operation preserves subtraction of permutation one-cochains. -/
@[simp]
theorem hatOne_sub (c₁ c₂ : G → representation G X ℂˣ) :
    hatOne (c₁ - c₂) = hatOne c₁ - hatOne c₂ := by
  apply oneCochainEquiv.symm.injective
  funext g x
  simp

/-- The label-dependent hat operation on permutation two-cochains:
`(hatTwo F)ˣ_{g,h} = F^{gh • x}_{h⁻¹,g⁻¹}`.

This is arXiv:2502.20257, line 5912, specialized to two group indices. -/
def hatTwo (F : G × G → representation G X ℂˣ) : G × G → representation G X ℂˣ :=
  twoCochainEquiv (fun x g h ↦ twoCochainEquiv.symm F ((g * h) • x) h⁻¹ g⁻¹)

/-- Label-coordinate formula for `hatTwo`. -/
@[simp]
theorem twoCochainEquiv_symm_hatTwo (F : G × G → representation G X ℂˣ) (x : X) (g h : G) :
    twoCochainEquiv.symm (hatTwo F) x g h = twoCochainEquiv.symm F ((g * h) • x) h⁻¹ g⁻¹ := by
  rw [hatTwo, Equiv.symm_apply_apply]

/-- The hat operation on permutation two-cochains is an involution. -/
@[simp]
theorem hatTwo_hatTwo (F : G × G → representation G X ℂˣ) : hatTwo (hatTwo F) = F := by
  apply twoCochainEquiv.symm.injective
  funext x g h
  simp [mul_smul]

/-- The hat operation preserves the zero two-cochain. -/
@[simp]
theorem hatTwo_zero : hatTwo (0 : G × G → representation G X ℂˣ) = 0 := by
  apply twoCochainEquiv.symm.injective
  funext x g h
  simp

/-- The hat operation preserves addition of permutation two-cochains. -/
@[simp]
theorem hatTwo_add (F₁ F₂ : G × G → representation G X ℂˣ) :
    hatTwo (F₁ + F₂) = hatTwo F₁ + hatTwo F₂ := by
  apply twoCochainEquiv.symm.injective
  funext x g h
  simp

/-- The hat operation preserves negation of permutation two-cochains. -/
@[simp]
theorem hatTwo_neg (F : G × G → representation G X ℂˣ) : hatTwo (-F) = -hatTwo F := by
  apply twoCochainEquiv.symm.injective
  funext x g h
  simp

/-- The hat operation preserves subtraction of permutation two-cochains. -/
@[simp]
theorem hatTwo_sub (F₁ F₂ : G × G → representation G X ℂˣ) :
    hatTwo (F₁ - F₂) = hatTwo F₁ - hatTwo F₂ := by
  apply twoCochainEquiv.symm.injective
  funext x g h
  simp

/-- The label-dependent hat operation commutes with Mathlib's differential `d₁₂`:
`hatTwo (d₁₂ c) = d₁₂ (hatOne c)`.

This is the one-to-two-cochain instance of the notation introduced in arXiv:2502.20257,
lines 5910--5922. -/
theorem hatTwo_d₁₂ (c : G → representation G X ℂˣ) :
    hatTwo (groupCohomology.d₁₂ (representation G X ℂˣ) c) =
      groupCohomology.d₁₂ (representation G X ℂˣ) (hatOne c) := by
  apply twoCochainEquiv.symm.injective
  funext x g h
  rw [twoCochainEquiv_symm_hatTwo, twoCochainEquiv_symm_d₁₂, twoCochainEquiv_symm_d₁₂]
  simp [mul_smul, mul_comm]

end PermutationCochains
