/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.ProductGap

/-!
# Exact multiplicativity of the product gap

Contract each joint functional on the first copy. Apply the second
gap to the resulting pair and sum the first gap over all pairs of
slices. This gives a sharp estimate even when the functionals are
entangled across the copies within each laboratory.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {ι m n : Type*} [Fintype m] [Fintype n]
  {x : ι → m → ℂ} {y : ι → n → ℂ}
variable {κ p q : Type*} [Fintype p] [Fintype q] [Fintype ι] [Fintype κ]

/-- Parallel responses factor on product inputs across copies. -/
theorem productEnergy_tensorTests (x : ι → m → ℂ) (y : ι → n → ℂ)
    (z : κ → p → ℂ) (w : κ → q → ℂ) (u : m → ℂ) (v : n → ℂ) (u' : p → ℂ) (v' : q → ℂ) :
    productEnergy (tensorTests x z) (tensorTests y w) (vecKronecker u u') (vecKronecker v v') =
      productEnergy x y u v * productEnergy z w u' v' := by
  simp only [productEnergy, Fintype.sum_prod_type, tensorTests,
    vecKronecker_dotProduct_vecKronecker, norm_mul, mul_pow, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

private theorem vectorMass_slices (u : m × p → ℂ) :
    vectorMass u = ∑ j, vectorMass (fun i => u (i, j)) := by
  simp only [vectorMass, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

private theorem sum_vectorMass_contractLeft (x : ι → m → ℂ) (y : ι → n → ℂ)
    (u : m × p → ℂ) (v : n × q → ℂ) :
    ∑ i, vectorMass (contractLeft u (x i)) * vectorMass (contractLeft v (y i)) =
      ∑ j, ∑ l, productEnergy x y (fun i => u (i, j)) (fun k => v (k, l)) := by
  simp only [vectorMass, contractLeft, productEnergy, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable [Nonempty m] [Nonempty n] [Nonempty p] [Nonempty q]

/-- A product of gaps lower bounds all joint inputs, including
functionals that do not split across the copies. -/
theorem productGap_mul_mul_le (x : ι → m → ℂ) (y : ι → n → ℂ)
    (z : κ → p → ℂ) (w : κ → q → ℂ) (u : m × p → ℂ) (v : n × q → ℂ) :
    productGap x y * productGap z w * (vectorMass u * vectorMass v) ≤
      productEnergy (tensorTests x z) (tensorTests y w) u v := by
  have h : productGap x y * (vectorMass u * vectorMass v) ≤
      ∑ i, vectorMass (contractLeft u (x i)) * vectorMass (contractLeft v (y i)) := by
    rw [sum_vectorMass_contractLeft, vectorMass_slices u, vectorMass_slices v, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => productGap_mul_le x y _ _
  rw [mul_comm (productGap x y), mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (productGap_nonneg z w)).trans ?_
  rw [Finset.mul_sum, productEnergy, Fintype.sum_prod_type]
  simp only [tensorTests, dotProduct_vecKronecker]
  exact Finset.sum_le_sum fun _ _ => productGap_mul_le z w _ _

/-- The best constant for parallel tests is exactly the product. -/
theorem productGap_tensorTests (x : ι → m → ℂ) (y : ι → n → ℂ)
    (z : κ → p → ℂ) (w : κ → q → ℂ) :
    productGap (tensorTests x z) (tensorTests y w) = productGap x y * productGap z w := by
  apply le_antisymm
  · obtain ⟨u, v, hu, hv, he⟩ := exists_productEnergy_eq_gap x y
    obtain ⟨u', v', hu', hv', he'⟩ := exists_productEnergy_eq_gap z w
    have h := productGap_mul_le (tensorTests x z) (tensorTests y w)
      (vecKronecker u u') (vecKronecker v v')
    simpa only [productEnergy_tensorTests, vectorMass_vecKronecker, hu, hv, hu', hv',
      mul_one, he, he'] using h
  · obtain ⟨u, v, hu, hv, he⟩ :=
      exists_productEnergy_eq_gap (tensorTests x z) (tensorTests y w)
    simpa only [hu, hv, mul_one, he] using productGap_mul_mul_le x y z w u v

end Matrix
