/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.RCLike.Extend

/-!
# Extension of positive functionals

Krein's extension theorem: a positive linear functional on a self-adjoint subspace of a unital
`C^*`-algebra that contains the unit extends to a positive linear functional on the algebra.

## Main results

* `Submodule.exists_nonneg_extension`
-/

@[expose] public section

open scoped ComplexStarModule ComplexOrder
open Complex

/-- **Krein's extension theorem.** Let `M` be a subspace of a unital `C^*`-algebra `A` that
contains the unit and is closed under the adjoint. Every linear functional on `M` that is
nonnegative on the positive elements of `M` extends to a linear functional on `A` that is
nonnegative on the positive elements of `A`.

The real part of `φ` extends from the self-adjoint elements of `M` to those of `A` by the Riesz
extension theorem, because the unit is an order unit; the complex-linear extension of the result
agrees with `φ`, which is real on self-adjoint elements. -/
theorem Submodule.exists_nonneg_extension {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {M : Submodule ℂ A} (h1 : 1 ∈ M) (hM : ∀ x ∈ M, star x ∈ M)
    (φ : M →ₗ[ℂ] ℂ) (hφ : ∀ x : M, 0 ≤ (x : A) → 0 ≤ φ x) :
    ∃ ψ : A →ₗ[ℂ] ℂ, (∀ x : M, ψ x = φ x) ∧ ∀ x, 0 ≤ x → 0 ≤ ψ x := by
  -- `1` is an order unit, so `φ` is real on the self-adjoint elements of `M`
  have hunit (x : A) (hx : IsSelfAdjoint x) : 0 ≤ ‖x‖ • (1 : A) + x := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact neg_le_iff_add_nonneg'.1 hx.neg_algebraMap_norm_le_self
  have hre (x : M) (hx : IsSelfAdjoint (x : A)) : ((φ x).re : ℂ) = φ x := by
    have h := hφ (‖(x : A)‖ • ⟨1, h1⟩ + x) (hunit x hx)
    rw [map_add, show ‖(x : A)‖ • (⟨1, h1⟩ : M) = (‖(x : A)‖ : ℂ) • ⟨1, h1⟩ from rfl,
      map_smul] at h
    have h0 := (Complex.nonneg_iff.1 (hφ ⟨1, h1⟩ zero_le_one)).2
    refine Complex.ext rfl ?_
    simpa [← h0] using (Complex.nonneg_iff.1 h).2
  -- the Riesz extension theorem for the real part of `φ` on the self-adjoint elements
  let ι : selfAdjoint A →ₗ[ℝ] A := (selfAdjoint.submodule ℝ A).subtype
  let f : selfAdjoint A →ₗ.[ℝ] ℝ := ⟨(M.restrictScalars ℝ).comap ι,
    Complex.reLm ∘ₗ φ.restrictScalars ℝ ∘ₗ ι.restrict (q := M.restrictScalars ℝ) fun _ hx ↦ hx⟩
  let s : PointedCone ℝ (selfAdjoint A) :=
    { carrier := {x | 0 ≤ (x : A)}
      add_mem' := fun hx hy ↦ add_nonneg hx hy
      zero_mem' := le_rfl
      smul_mem' := fun c _ hx ↦ smul_nonneg c.val_nonneg hx }
  obtain ⟨g, hgf, hgs⟩ := riesz_extension s f
    (fun x hx ↦ (Complex.nonneg_iff.1 (hφ ⟨x, x.property⟩ hx)).1) fun y ↦
      ⟨⟨‖(y : A)‖ • 1, M.smul_mem (‖(y : A)‖ : ℂ) h1⟩, hunit y y.property⟩
  -- the complex-linear extension
  let ψ : A →ₗ[ℂ] ℂ := Module.Dual.extendRCLike (𝕜 := ℂ) (g ∘ₗ realPart)
  have hψ (x : A) : ψ x = g (ℜ x) + I * g (ℑ x) := by
    refine (Module.Dual.extendRCLike_apply _ x).trans ?_
    change (g (ℜ x) : ℂ) - I * g (ℜ (I • x)) = _
    rw [realPart_I_smul, map_neg, ofReal_neg, mul_neg, sub_neg_eq_add]
  refine ⟨ψ, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hR : (ℜ (x : A) : A) ∈ M := by
      rw [realPart_apply_coe]
      exact M.smul_mem ((2⁻¹ : ℝ) : ℂ) (M.add_mem x.property (hM _ x.property))
    have hI : (ℑ (x : A) : A) ∈ M := by
      rw [imaginaryPart_apply_coe]
      exact M.smul_mem _ (M.smul_mem ((2⁻¹ : ℝ) : ℂ) (M.sub_mem x.property (hM _ x.property)))
    have hx : x = (⟨_, hR⟩ : M) + I • ⟨_, hI⟩ :=
      Subtype.ext (realPart_add_I_smul_imaginaryPart (x : A)).symm
    have h1 : g (ℜ (x : A)) = (φ ⟨_, hR⟩).re := hgf ⟨_, hR⟩
    have h2 : g (ℑ (x : A)) = (φ ⟨_, hI⟩).re := hgf ⟨_, hI⟩
    rw [hψ, h1, h2, hre ⟨_, hR⟩ (ℜ (x : A)).property, hre ⟨_, hI⟩ (ℑ (x : A)).property]
    conv_rhs => rw [hx, map_add, map_smul, smul_eq_mul]
  · have hx' := IsSelfAdjoint.of_nonneg hx
    rw [hψ, show ℑ x = 0 from hx'.imaginaryPart]
    have h := hgs (ℜ x) (show 0 ≤ (ℜ x : A) by rwa [hx'.coe_realPart])
    simpa using h
