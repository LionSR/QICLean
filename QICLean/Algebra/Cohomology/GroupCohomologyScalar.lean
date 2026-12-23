/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Cohomology.CocycleCohomology
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Scalar values of inhomogeneous three-cochains

The coefficient representation is the trivial integral representation on the
additive form of complex units. These evaluations recover multiplicative values
from Mathlib's cochains and cocycles, as used in the cocycle constructions of
arXiv:2203.12563, lines 2060--2068, and arXiv:2405.00439, line 2040.
No new cochain or cocycle type is introduced.

Moved from TNLean, `TNLean/Algebra/GroupCohomologyScalar.lean` at commit `b554532dee`
(Apache-2.0).
Changes: depends only on `QICLean.Algebra.Cohomology.CocycleCohomology` (with
`ScalarCohomology.scalarRepresentationEquiv` moved there); `scalarCochainValue₃_cocycle`
is proved directly from Mathlib's inhomogeneous differential.

## Main definitions

* `groupCohomology.scalarCochainValue₃`: multiplicative value of an inhomogeneous
  three-cochain of complex units.
* `groupCohomology.scalarCocycleValue₃`: multiplicative value of a certified
  three-cocycle of complex units.

## Main results

* `groupCohomology.d_iCocycles₃`: the cochain underlying a certified three-cocycle
  has zero differential.
* `groupCohomology.scalarCochainValue₃_cocycle`: closed inhomogeneous three-cochains
  satisfy the multiplicative three-cocycle equation.
* `groupCohomology.scalarCocycleValue₃_injective`: a certified scalar three-cocycle
  is determined by its multiplicative values.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped ScalarCohomology

namespace groupCohomology

variable {G : Type} [Group G]

/-- The multiplicative value of an inhomogeneous three-cochain of complex units. -/
def scalarCochainValue₃ (f : (Fin 3 → G) → Rep.ofMulDistribMulAction G ℂˣ)
    (a b c : G) : ℂˣ :=
  ((ScalarCohomology.scalarRepresentationEquiv G).symm (f ![a, b, c])).toMul

/-- The multiplicative value of a certified three-cocycle of complex units. -/
def scalarCocycleValue₃ (x : cocycles (Rep.ofMulDistribMulAction G ℂˣ) 3)
    (a b c : G) : ℂˣ :=
  scalarCochainValue₃ (iCocycles (Rep.ofMulDistribMulAction G ℂˣ) 3 x) a b c

@[simp]
theorem scalarCochainValue₃_iCocycles
    (x : cocycles (Rep.ofMulDistribMulAction G ℂˣ) 3) (a b c : G) :
    scalarCochainValue₃ (iCocycles (Rep.ofMulDistribMulAction G ℂˣ) 3 x) a b c =
      scalarCocycleValue₃ x a b c := rfl

/-- The cochain underlying a certified three-cocycle has zero differential. -/
theorem d_iCocycles₃ (x : cocycles (Rep.ofMulDistribMulAction G ℂˣ) 3) :
    inhomogeneousCochains.d (Rep.ofMulDistribMulAction G ℂˣ) 3
      (iCocycles (Rep.ofMulDistribMulAction G ℂˣ) 3 x) = 0 := by
  rw [← inhomogeneousCochains.d_def]
  exact ConcreteCategory.congr_hom
    ((inhomogeneousCochains (Rep.ofMulDistribMulAction G ℂˣ)).iCycles_d 3 4) x

@[simp]
theorem scalarCochainValue₃_zero (a b c : G) :
    scalarCochainValue₃ (0 : (Fin 3 → G) → Rep.ofMulDistribMulAction G ℂˣ) a b c = 1 := by
  simp [scalarCochainValue₃]

/-- Closed inhomogeneous three-cochains satisfy the multiplicative cocycle equation. -/
theorem scalarCochainValue₃_cocycle
    {f : (Fin 3 → G) → Rep.ofMulDistribMulAction G ℂˣ}
    (hf : inhomogeneousCochains.d (Rep.ofMulDistribMulAction G ℂˣ) 3 f = 0)
    (a b c d : G) :
    scalarCochainValue₃ f (a * b) c d * scalarCochainValue₃ f a b (c * d) =
      scalarCochainValue₃ f a b c * scalarCochainValue₃ f a (b * c) d *
        scalarCochainValue₃ f b c d := by
  have h0 :
      (ScalarCohomology.scalarRepresentationEquiv G).symm
        (inhomogeneousCochains.d (Rep.ofMulDistribMulAction G ℂˣ) 3 f ![a, b, c, d]) = 0 := by
    rw [hf]
    exact map_zero _
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_four,
    ScalarCohomology.ofMulDistribMulAction_ρ_apply] at h0
  have hc₀ : Fin.contractNth 0 (· * ·) ![a, b, c, d] = ![a * b, c, d] := by
    funext i; fin_cases i <;> rfl
  have hc₁ : Fin.contractNth 1 (· * ·) ![a, b, c, d] = ![a, b * c, d] := by
    funext i; fin_cases i <;> rfl
  have hc₂ : Fin.contractNth 2 (· * ·) ![a, b, c, d] = ![a, b, c * d] := by
    funext i; fin_cases i <;> rfl
  have hc₃ : Fin.contractNth 3 (· * ·) ![a, b, c, d] = ![a, b, c] := by
    funext i; fin_cases i <;> rfl
  have hs : (fun i : Fin 3 ↦ ![a, b, c, d] i.succ) = ![b, c, d] := by
    funext i; fin_cases i <;> rfl
  rw [hc₀, hc₁, hc₂, hc₃, hs] at h0
  simp only [map_add, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.reduceAdd, pow_succ', pow_zero, mul_neg_one, neg_neg, mul_one, neg_smul,
    map_neg] at h0
  have h1 :
      (ScalarCohomology.scalarRepresentationEquiv G).symm (f ![a * b, c, d]) +
        (ScalarCohomology.scalarRepresentationEquiv G).symm (f ![a, b, c * d]) =
      (ScalarCohomology.scalarRepresentationEquiv G).symm (f ![a, b, c]) +
        (ScalarCohomology.scalarRepresentationEquiv G).symm (f ![a, b * c, d]) +
        (ScalarCohomology.scalarRepresentationEquiv G).symm (f ![b, c, d]) := by
    apply eq_of_sub_eq_zero
    rw [← neg_eq_zero, ← h0]
    abel_nf
  simpa [scalarCochainValue₃, toMul_add] using congrArg Additive.toMul h1

@[simp]
theorem scalarCocycleValue₃_zero :
    scalarCocycleValue₃ (0 : cocycles (Rep.ofMulDistribMulAction G ℂˣ) 3) =
      fun _ _ _ ↦ 1 := by
  funext a b c
  simp [scalarCocycleValue₃]

@[simp]
theorem scalarCocycleValue₃_neg (x : cocycles (Rep.ofMulDistribMulAction G ℂˣ) 3) :
    scalarCocycleValue₃ (-x) = (scalarCocycleValue₃ x)⁻¹ := by
  funext a b c
  simp [scalarCocycleValue₃, scalarCochainValue₃]

/-- A certified scalar three-cocycle is determined by its multiplicative values. -/
theorem scalarCocycleValue₃_injective :
    Function.Injective (scalarCocycleValue₃ (G := G)) := by
  intro x y h
  apply (ModuleCat.mono_iff_injective (iCocycles (Rep.ofMulDistribMulAction G ℂˣ) 3)).1
    inferInstance
  funext p
  apply (ScalarCohomology.scalarRepresentationEquiv G).symm.injective
  apply Additive.toMul.injective
  have hp : ![p 0, p 1, p 2] = p := by
    funext i
    fin_cases i <;> rfl
  simpa only [scalarCocycleValue₃, scalarCochainValue₃, hp] using
    congrFun (congrFun (congrFun h (p 0)) (p 1)) (p 2)

@[simp]
theorem scalarCocycleValue₃_mk
    (f : (Fin 3 → G) → Rep.ofMulDistribMulAction G ℂˣ)
    (hf : inhomogeneousCochains.d (Rep.ofMulDistribMulAction G ℂˣ) 3 f = 0) :
    scalarCocycleValue₃ (cocyclesMk f hf) = scalarCochainValue₃ f := by
  change scalarCochainValue₃
    (iCocycles (Rep.ofMulDistribMulAction G ℂˣ) 3 (cocyclesMk f hf)) = scalarCochainValue₃ f
  rw [iCocycles_mk]

end groupCohomology
