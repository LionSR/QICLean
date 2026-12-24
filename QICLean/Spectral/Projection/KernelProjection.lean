/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Projection.KernelCompletion
public import Mathlib.Algebra.Star.StarProjection

/-!
# The kernel projection of a Hermitian matrix as a projection

The kernel projection `Π_{ker A}` of `QICLean.Spectral.Projection.KernelCompletion` is the
orthogonal projection onto the kernel of a Hermitian matrix `A`: it is a star projection, it fixes
exactly the vectors that `A` annihilates, and inclusions of kernels are inclusions of projections.

## Main results

* `Matrix.isStarProjection_kernelProjection` — the kernel projection is a star projection.
* `Matrix.kernelProjection_mulVec_eq_self_iff` — it fixes exactly the kernel.
* `Matrix.kernelProjection_mul_eq_self_iff` — `Π_{ker A} M = M` exactly when `A M = 0`.
* `Matrix.kernelProjection_mul_kernelProjection_of_ker_le` — a smaller kernel is absorbed.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The kernel projection is an orthogonal projection. -/
theorem isStarProjection_kernelProjection (A : Matrix n n ℂ) :
    IsStarProjection (kernelProjection A) :=
  ⟨kernelProjection_mul_kernelProjection A, kernelProjection_isHermitian A⟩

/-- The matrix annihilates its kernel projection. -/
theorem mul_kernelProjection_self {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A * kernelProjection A = 0 := by
  simpa [conjTranspose_mul, hA.eq, (kernelProjection_isHermitian A).eq] using
    congrArg conjTranspose (kernelProjection_mul_self hA)

/-- The complement of the kernel projection is a multiple `A⁺ A` of the matrix. -/
theorem one_sub_kernelProjection_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    1 - kernelProjection A = cfc (fun t : ℝ ↦ t⁻¹) A * A := by
  have hfin : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ A) := fun f ↦
    (finite_real_spectrum (A := A)).continuousOn f
  conv_rhs => arg 2; rw [← cfc_id' ℝ A (ha := hA.isSelfAdjoint)]
  rw [← cfc_mul _ _ A (hfin _) (hfin _), sub_eq_iff_eq_add, kernelProjection,
    ← cfc_add (a := A) _ _ (hfin _) (hfin _), ← cfc_one ℝ A (ha := hA.isSelfAdjoint)]
  refine cfc_congr fun t _ ↦ ?_
  by_cases ht : t = 0 <;> simp [ht]

/-- `Π_{ker A} M = M` exactly when `A M = 0`. -/
theorem kernelProjection_mul_eq_self_iff {m : Type*} {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {M : Matrix n m ℂ} : kernelProjection A * M = M ↔ A * M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, ← Matrix.mul_assoc, mul_kernelProjection_self hA, Matrix.zero_mul]
  · have h1 : (1 - kernelProjection A) * M = 0 := by
      rw [one_sub_kernelProjection_eq hA, Matrix.mul_assoc, h, Matrix.mul_zero]
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h1
    exact h1.symm

/-- The kernel projection fixes exactly the vectors of the kernel. -/
theorem kernelProjection_mulVec_eq_self_iff {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {v : n → ℂ} : kernelProjection A *ᵥ v = v ↔ A *ᵥ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, mulVec_mulVec, mul_kernelProjection_self hA, zero_mulVec]
  · have h1 : (1 - kernelProjection A) *ᵥ v = 0 := by
      rw [one_sub_kernelProjection_eq hA, ← mulVec_mulVec, h, mulVec_zero]
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at h1
    exact h1.symm

/-- If the kernel of `B` is contained in the kernel of `A`, then
`Π_{ker A} Π_{ker B} = Π_{ker B}`. -/
theorem kernelProjection_mul_kernelProjection_of_ker_le {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : ∀ v, B *ᵥ v = 0 → A *ᵥ v = 0) :
    kernelProjection A * kernelProjection B = kernelProjection B := by
  rw [kernelProjection_mul_eq_self_iff hA]
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  rw [← mulVec_mulVec, zero_mulVec]
  exact h _ (by rw [mulVec_mulVec, mul_kernelProjection_self hB, zero_mulVec])

end Matrix
