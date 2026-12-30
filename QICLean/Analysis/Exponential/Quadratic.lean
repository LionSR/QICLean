/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponentials in quadratic algebras

Right multiplication by a spectral factor intertwines an exponential
with a scalar one. This works over the reals or complexes, even for
non-normal elements of an infinite-dimensional Banach algebra.
-/

public section

namespace NormedSpace

variable {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {x y : A} {a b : 𝕜}

/-- Evaluate the exponential on a left multiplication eigenvector. -/
theorem exp_smul_mul_of_mul_eq_smul (h : x * y = a • y) (z : 𝕜) :
    exp (z • x) * y = exp (z * a) • y := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕜 A
  have ht : SemiconjBy y (algebraMap 𝕜 A (z * a)) (z • x) := by
    rw [SemiconjBy, ← Algebra.commutes _ y, ← Algebra.smul_def, smul_mul_assoc, h, mul_smul]
  rw [← ht.exp_right.eq, ← algebraMap_exp_comm, ← Algebra.commutes _ y, ← Algebra.smul_def]

/-- Interpolate at two distinct roots of an annihilating quadratic. -/
theorem exp_smul_of_quadratic (h : (x - a • (1 : A)) * (x - b • (1 : A)) = 0)
    (hab : a ≠ b) (z : 𝕜) :
    exp (z • x) = exp (z * b) • (1 : A) +
      ((exp (z * a) - exp (z * b)) / (a - b)) • (x - b • (1 : A)) := by
  have ha : x * (x - b • (1 : A)) = a • (x - b • (1 : A)) := by
    rwa [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at h
  have hb : x * (x - a • (1 : A)) = b • (x - a • (1 : A)) := by
    rw [mul_sub, mul_smul_comm, mul_one, smul_sub,
      smul_smul] at ha
    rw [mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul, mul_comm b a]
    rw [eq_add_of_sub_eq ha]
    abel
  rw [← (smul_right_injective A (sub_ne_zero.mpr hab)).eq_iff]
  have hd : (a - b) • (1 : A) = (x - b • (1 : A)) - (x - a • (1 : A)) := by
    rw [sub_smul]
    abel
  conv_lhs =>
    rw [← mul_one (exp _), ← mul_smul_comm, hd, mul_sub,
      exp_smul_mul_of_mul_eq_smul ha, exp_smul_mul_of_mul_eq_smul hb]
  rw [smul_add, smul_comm (a - b) (exp _), hd, smul_smul, mul_div_cancel₀ _
    (sub_ne_zero.mpr hab), sub_smul]
  simp only [smul_sub]
  abel

/-- At a double root the divided difference becomes a derivative.
This includes a nontrivial Jordan block and a square-zero generator. -/
theorem exp_smul_of_quadratic_double (h : (x - a • (1 : A)) ^ 2 = 0) (z : 𝕜) :
    exp (z • x) = exp (z * a) • ((1 : A) + z • (x - a • (1 : A))) := by
  let y := z • (x - a • (1 : A))
  have hy : y ^ 2 = 0 := by unfold y; rw [smul_pow, h, smul_zero]
  have he : exp y = 1 + y := by
    refine (exp_series_hasSum_exp' (𝕂 := 𝕜) y).unique ?_
    have hv (k : ℕ) (hk : k ∉ ({0, 1} : Finset ℕ)) :
        ((k.factorial : 𝕜)⁻¹) • y ^ k = 0 := by
      simp at hk
      rw [pow_eq_zero_of_le (by omega) hy, smul_zero]
    simpa using hasSum_sum_of_ne_finset_zero hv
  let : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕜 A
  have hx : z • x = algebraMap 𝕜 A (z * a) + y := by
    simp [y, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul]
  rw [hx, exp_add_of_commute (Algebra.commutes _ _), ← algebraMap_exp_comm,
    ← Algebra.smul_def, he]

/-- The formula for a projection does not require self-adjointness. -/
theorem exp_smul_of_idempotent (h : x * x = x) (z : 𝕜) :
    exp (z • x) = 1 + (exp z - 1) • x := by
  have hq : (x - (1 : 𝕜) • (1 : A)) * (x - (0 : 𝕜) • (1 : A)) = 0 := by
    simp [sub_mul, h]
  simpa using exp_smul_of_quadratic hq one_ne_zero z

/-- Even and odd parts of the exponential of a scalar times an involution. -/
theorem exp_smul_of_sq_eq_one (h : x ^ 2 = 1) (z : 𝕜) :
    exp (z • x) = ((exp z + exp (-z)) / 2) • (1 : A) + ((exp z - exp (-z)) / 2) • x := by
  have hq : (x - (1 : 𝕜) • (1 : A)) * (x - (-1 : 𝕜) • (1 : A)) = 0 := by
    rw [one_smul, neg_smul, one_smul, sub_neg_eq_add, sub_mul, mul_add, ← sq, h,
      mul_one, one_mul, add_comm, sub_self]
  rw [exp_smul_of_quadratic hq (by norm_num) z,
    mul_one, mul_neg_one, neg_smul, one_smul, sub_neg_eq_add, sub_neg_eq_add, one_add_one_eq_two,
    smul_add, add_left_comm, ← add_smul]
  rw [show exp (-z) + (exp z - exp (-z)) / 2 = (exp z + exp (-z)) / 2 by ring, add_comm]

end NormedSpace
