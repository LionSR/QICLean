/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.ProductDistance
public import QICLean.Algebra.Kronecker.Vectors

/-!
# Exact parallel repetition for the number of product detections

Tests on each side are tensored together. The functional tested on
each side may couple all the copies. Even with that freedom the minimum
count is multiplicative.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {K ι κ m n p q : Type*} [Field K]
  [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  {x : ι → m → K} {y : ι → n → K} {z : κ → p → K} {w : κ → q → K}

/-- Run two indexed families in parallel. -/
def tensorTests (x : ι → m → K) (z : κ → p → K) (i : ι × κ) : m × p → K :=
  vecKronecker (x i.1) (z i.2)

/-- Partially evaluate a functional on a product space. -/
def contractLeft (u : m × p → K) (x : m → K) (j : p) : K :=
  (fun i => u (i, j)) ⬝ᵥ x

/-- Evaluating on a simple tensor is successive partial evaluation. -/
theorem dotProduct_vecKronecker (u : m × p → K) (x : m → K) (z : p → K) :
    u ⬝ᵥ vecKronecker x z = contractLeft u x ⬝ᵥ z := by
  simp only [contractLeft, dotProduct, Fintype.sum_prod_type, vecKronecker_apply, Finset.sum_mul,
    mul_assoc]
  rw [Finset.sum_comm]

/-- Factorization of the pairing of two simple tensors. -/
theorem vecKronecker_dotProduct_vecKronecker (u x : m → K) (v z : p → K) :
    vecKronecker u v ⬝ᵥ vecKronecker x z = (u ⬝ᵥ x) * (v ⬝ᵥ z) := by
  simp only [dotProduct, Fintype.sum_prod_type, vecKronecker_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

omit [Fintype m] [Fintype p] in
/-- Both factors nonzero implies their tensor is nonzero. -/
theorem vecKronecker_ne_zero {u : m → K} {v : p → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    vecKronecker u v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  exact Function.ne_iff.mpr ⟨(i, j), mul_ne_zero hi hj⟩

/-- No product extension exists even when each functional couples both
copies. This holds for arbitrarily indexed families in all dimensions. -/
theorem ProductUnextendible.tensor (h : ProductUnextendible x y)
    (h' : ProductUnextendible z w) :
    ProductUnextendible (tensorTests x z) (tensorTests y w) := by
  intro u v huv
  let A : Matrix p m K := of fun j i => u (i, j)
  let B : Matrix q n K := of fun j i => v (i, j)
  have hz (i : ι) : A *ᵥ x i = 0 ∨ B *ᵥ y i = 0 := by
    refine h' (contractLeft u (x i)) (contractLeft v (y i)) fun j => ?_
    simpa only [tensorTests, dotProduct_vecKronecker] using huv (i, j)
  exact (h.eq_zero_or_eq_zero hz).imp
    (fun e => funext fun ⟨i, j⟩ => congrArg (fun M => M j i) e)
    (fun e => funext fun ⟨i, j⟩ => congrArg (fun M => M j i) e)

variable [Fintype ι] [Fintype κ]

/-- The counts multiply for product functionals across the copies. -/
theorem productCount_tensorTests (x : ι → m → K) (y : ι → n → K)
    (z : κ → p → K) (w : κ → q → K) (u : m → K) (v : n → K) (u' : p → K) (v' : q → K) :
    productCount (tensorTests x z) (tensorTests y w) (vecKronecker u u') (vecKronecker v v') =
      productCount x y u v * productCount z w u' v' := by
  classical
  simp only [productCount, Finset.card_filter, Fintype.sum_prod_type, tensorTests,
    vecKronecker_dotProduct_vecKronecker, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [ne_eq, mul_eq_zero, not_or]
  split_ifs <;> first | rfl | simp_all

private theorem productDistance_mul_le_count (x : ι → m → K) (y : ι → n → K)
    (z : κ → p → K) (w : κ → q → K) {u : m × p → K} {v : n × q → K}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    productDistance x y * productDistance z w ≤
      productCount (tensorTests x z) (tensorTests y w) u v := by
  classical
  obtain ⟨⟨i, j⟩, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨⟨k, l⟩, hk⟩ := Function.ne_iff.mp hv
  have h₁ : (fun a => u (a, j)) ≠ 0 := Function.ne_iff.mpr ⟨i, hi⟩
  have h₂ : (fun b => v (b, l)) ≠ 0 := Function.ne_iff.mpr ⟨k, hk⟩
  refine (Nat.mul_le_mul_right _ (productDistance_le_count x y h₁ h₂)).trans ?_
  simp only [productCount, Finset.card_filter, Fintype.sum_prod_type, tensorTests,
    dotProduct_vecKronecker, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · rename_i h
    rw [one_mul]
    exact productDistance_le_count z w
      (show contractLeft u (x a) ≠ 0 from Function.ne_iff.mpr ⟨j, h.1⟩)
      (show contractLeft v (y a) ≠ 0 from Function.ne_iff.mpr ⟨l, h.2⟩) |>.trans (by
        rw [productCount, Finset.card_filter])
  · rw [zero_mul]
    exact Nat.zero_le _

variable [Nonempty m] [Nonempty n] [Nonempty p] [Nonempty q]

/-- Exact parallel repetition of the minimum detection count. -/
theorem productDistance_tensorTests (x : ι → m → K) (y : ι → n → K)
    (z : κ → p → K) (w : κ → q → K) :
    productDistance (tensorTests x z) (tensorTests y w) =
      productDistance x y * productDistance z w := by
  apply le_antisymm
  · obtain ⟨u, v, hu, hv, he⟩ := exists_productCount_eq_distance x y
    obtain ⟨u', v', hu', hv', he'⟩ := exists_productCount_eq_distance z w
    rw [← he, ← he', ← productCount_tensorTests]
    exact productDistance_le_count _ _ (vecKronecker_ne_zero hu hu') (vecKronecker_ne_zero hv hv')
  · obtain ⟨u, v, hu, hv, he⟩ :=
      exists_productCount_eq_distance (tensorTests x z) (tensorTests y w)
    rw [← he]
    exact productDistance_mul_le_count x y z w hu hv

end Matrix
