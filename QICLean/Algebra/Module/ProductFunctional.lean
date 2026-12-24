/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Product functionals on tensor products over an infinite index set

A family of linear functionals `f i` on the factors `M i` defines a functional on the algebraic
tensor product `⨂ i, M i` over any index set: on a product state `⨂ m_i` it is the product of
the numbers `f_i(m_i)` if all but finitely many of them are `1`, and `0` otherwise. Changing one
factor does not change which case occurs, so this is multilinear in the factors. The functional
separates the product states over an infinite set of sites from zero, for which the product over
all sites of `PiTensorProduct.dualDistrib` is not defined.

## Main definitions

* `PiTensorProduct.productFunctional`: the product functional of a family of functionals.

## Main results

* `PiTensorProduct.productFunctional_tprod_of_eq_one`: its value `1` when every factor has
  the value `1`.
* `PiTensorProduct.productFunctional_tprod_update`: the change of one factor.

Adapted from LGTLean (Apache-2.0), `LGTLean/Net/ProductFunctional.lean`, commit
`6286afcbd224f29a6415cef997bf71cc654ee273`. Changes: the declarations are in the namespace
`PiTensorProduct`.
-/

@[expose] public section

open scoped TensorProduct

noncomputable section

namespace PiTensorProduct

variable {𝕜 I : Type*} [CommRing 𝕜]

open scoped Classical in
/-- The product of a family of numbers all but finitely many of which are `1`, and `0` for any other
family. -/
def cofiniteProd (a : I → 𝕜) : 𝕜 :=
  if a.mulSupport.Finite then ∏ᶠ i, a i else 0

theorem cofiniteProd_update [DecidableEq I] (a : I → 𝕜) (i : I) (x : 𝕜) :
    cofiniteProd (Function.update a i x) = x * cofiniteProd (Function.update a i 1) := by
  have h : Function.update a i x = Pi.mulSingle i x * Function.update a i 1 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hs : (Pi.mulSingle i x : I → 𝕜).mulSupport.Finite :=
    (Set.finite_singleton i).subset Pi.mulSupport_mulSingle_subset
  have hiff : (Function.update a i x).mulSupport.Finite ↔
      (Function.update a i 1).mulSupport.Finite := by
    refine ⟨fun hf ↦ hf.subset fun j hj ↦ ?_, fun hf ↦ ?_⟩
    · by_cases hji : j = i
      · subst hji; simp at hj
      · simpa [hji] using hj
    · rw [h]
      exact (hs.union hf).subset (Function.mulSupport_mul _ _)
  unfold cofiniteProd
  by_cases hf : (Function.update a i 1).mulSupport.Finite
  · rw [ite_eq_left (hiff.mpr hf), ite_eq_left hf, h]
    simp only [Pi.mul_apply]
    rw [finprod_mul_distrib hs hf]
    congr 1
    rw [finprod_eq_single _ i fun j hj ↦ by simp [hj], Pi.mulSingle_eq_same]
  · rw [ite_eq_right (mt hiff.mp hf), ite_eq_right hf, mul_zero]

variable {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module 𝕜 (M i)]

private theorem apply_update_eq_update [DecidableEq I] (f : ∀ i, Module.Dual 𝕜 (M i))
    (m : ∀ i, M i) (i : I) (x : M i) :
    (fun j ↦ f j (Function.update m i x j)) = Function.update (fun j ↦ f j (m j)) i (f i x) :=
  funext fun j ↦ Function.apply_update (fun j ↦ f j) m i x j

/-- **The product functional** of a family of functionals on the factors of a tensor product over
any index set: on a product state the product of the values on the factors if all but finitely many
of them are `1`, and `0` otherwise. -/
def productFunctional (f : ∀ i, Module.Dual 𝕜 (M i)) : Module.Dual 𝕜 (⨂[𝕜] i, M i) :=
  PiTensorProduct.lift
    { toFun := fun m ↦ cofiniteProd fun i ↦ f i (m i)
      map_update_add' := fun m i x y ↦ by
        rw [apply_update_eq_update, apply_update_eq_update, apply_update_eq_update,
          cofiniteProd_update, cofiniteProd_update _ i (f i x), cofiniteProd_update _ i (f i y),
          map_add, add_mul]
      map_update_smul' := fun m i c x ↦ by
        rw [apply_update_eq_update, apply_update_eq_update, cofiniteProd_update,
          cofiniteProd_update _ i (f i x), map_smul, smul_eq_mul, smul_eq_mul, mul_assoc,
          RingHom.id_apply] }

theorem productFunctional_tprod (f : ∀ i, Module.Dual 𝕜 (M i)) (m : ∀ i, M i) :
    productFunctional f (PiTensorProduct.tprod 𝕜 m) = cofiniteProd fun i ↦ f i (m i) :=
  PiTensorProduct.lift.tprod _

theorem productFunctional_tprod_of_eq_one {f : ∀ i, Module.Dual 𝕜 (M i)} {m : ∀ i, M i}
    (h : ∀ i, f i (m i) = 1) : productFunctional f (PiTensorProduct.tprod 𝕜 m) = 1 := by
  rw [productFunctional_tprod, funext h, cofiniteProd]
  simp [Function.mulSupport]

/-- Changing the factor `i` from `m i` to `x` multiplies the value by `f_i(x)` and divides it by
`f_i(m_i)`. -/
theorem productFunctional_tprod_update [DecidableEq I] (f : ∀ i, Module.Dual 𝕜 (M i))
    (m : ∀ i, M i) (i : I) (x : M i) :
    productFunctional f (PiTensorProduct.tprod 𝕜 (Function.update m i x)) * f i (m i) =
      f i x * productFunctional f (PiTensorProduct.tprod 𝕜 m) := by
  have h := cofiniteProd_update (fun j ↦ f j (m j)) i (f i (m i))
  rw [Function.update_eq_self i fun j ↦ f j (m j)] at h
  rw [productFunctional_tprod, productFunctional_tprod, apply_update_eq_update,
    cofiniteProd_update, h, mul_assoc, mul_comm (f i (m i))]

end PiTensorProduct

end
