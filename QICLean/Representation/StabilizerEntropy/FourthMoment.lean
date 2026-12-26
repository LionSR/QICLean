/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.Coherent.CoherentLog
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The fourth moment of an expectation value in a random state

For a matrix `A` on `ℂ^D` the mean of `|⟨ψ|A|ψ⟩|⁴` over the uniformly distributed unit vector
`ψ = U e_a` is the sum over the permutations of four copies of the corresponding products of
traces of words in `A` and `Aᴴ`, divided by `D (D + 1) (D + 2) (D + 3)`.
-/

@[expose] public section

open Matrix Finset MeasureTheory
open scoped BigOperators ComplexOrder

namespace StabilizerEntropy

/-- A sum over the permutations of four letters, written out. -/
theorem sum_perm_four {R : Type*} [AddCommMonoid R] (F : (Fin 4 → Fin 4) → R) :
    ∑ σ : Equiv.Perm (Fin 4), F σ =
      ∑ f ∈ ({![0,1,2,3], ![1,0,2,3], ![2,1,0,3], ![3,1,2,0], ![0,2,1,3], ![0,3,2,1], ![0,1,3,2],
        ![1,0,3,2], ![2,3,0,1], ![3,2,1,0], ![1,2,0,3], ![2,0,1,3], ![1,3,2,0], ![3,0,2,1],
        ![2,1,3,0], ![3,1,0,2], ![0,2,3,1], ![0,3,1,2], ![1,2,3,0], ![1,3,0,2], ![2,0,3,1],
        ![2,3,1,0], ![3,0,1,2], ![3,2,0,1]} : Finset (Fin 4 → Fin 4)), F f := by
  rw [← Finset.sum_image (f := F) (g := fun σ : Equiv.Perm (Fin 4) ↦ (σ : Fin 4 → Fin 4))
    (fun σ _ τ _ h ↦ DFunLike.coe_injective h)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  decide +kernel

variable {Ω : Type*} [Fintype Ω]

private theorem sum_fin_four (F : (Fin 4 → Ω) → ℂ) :
    ∑ y, F y = ∑ a, ∑ b, ∑ c, ∑ d, F ![a, b, c, d] := by
  let e : Ω × Ω × Ω × Ω ≃ (Fin 4 → Ω) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      invFun := fun y ↦ (y 0, y 1, y 2, y 3)
      left_inv := fun p ↦ rfl
      right_inv := fun y ↦ by ext j; fin_cases j <;> rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

private theorem term_0 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K a a * L b b * M c c * N d d =
      (K).trace * (L).trace * (M).trace * (N).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]

private theorem term_1 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K b a * L a b * M c c * N d d =
      (L * K).trace * (M).trace * (N).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_2 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K c a * L b b * M a c * N d d =
      (M * K).trace * (L).trace * (N).trace := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_3 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K d a * L b b * M c c * N a d =
      (N * K).trace * (L).trace * (M).trace := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_4 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K a a * L c b * M b c * N d d =
      (K).trace * (M * L).trace * (N).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_5 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K a a * L d b * M c c * N b d =
      (K).trace * (N * L).trace * (M).trace := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_6 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K a a * L b b * M d c * N c d =
      (K).trace * (L).trace * (N * M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_7 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K b a * L a b * M d c * N c d =
      (L * K).trace * (N * M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_8 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K c a * L d b * M a c * N b d =
      (M * K).trace * (N * L).trace := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_9 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K d a * L c b * M b c * N a d =
      (N * K).trace * (M * L).trace := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_10 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K b a * L c b * M a c * N d d =
      (M * L * K).trace * (N).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_11 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K c a * L a b * M b c * N d d =
      (L * M * K).trace * (N).trace := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_12 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K b a * L d b * M c c * N a d =
      (N * L * K).trace * (M).trace := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_13 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K d a * L a b * M c c * N b d =
      (L * N * K).trace * (M).trace := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_14 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K c a * L b b * M d c * N a d =
      (N * M * K).trace * (L).trace := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_15 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K d a * L b b * M a c * N c d =
      (M * N * K).trace * (L).trace := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_16 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K a a * L c b * M d c * N b d =
      (K).trace * (N * M * L).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_17 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K a a * L d b * M b c * N c d =
      (K).trace * (M * N * L).trace := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_18 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K b a * L c b * M d c * N a d =
      (N * M * L * K).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_19 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K b a * L d b * M a c * N c d =
      (M * N * L * K).trace := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_20 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K c a * L a b * M d c * N b d =
      (L * N * M * K).trace := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_21 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K c a * L d b * M b c * N a d =
      (N * L * M * K).trace := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_22 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K d a * L a b * M b c * N c d =
      (L * M * N * K).trace := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem term_23 (K L M N : Matrix Ω Ω ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, K d a * L c b * M a c * N b d =
      (M * L * N * K).trace := by
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The sum over the permutations of four copies of the traces of a tensor product of four
matrices with the permutation. -/
theorem sum_perm_trace_four (K L M N : Matrix Ω Ω ℂ) :
    ∑ σ : Equiv.Perm (Fin 4), ∑ y : Fin 4 → Ω, ∏ j, (![K, L, M, N] j) (y (σ j)) (y j) =
      (K).trace * (L).trace * (M).trace * (N).trace +
        (L * K).trace * (M).trace * (N).trace +
        (M * K).trace * (L).trace * (N).trace +
        (N * K).trace * (L).trace * (M).trace +
        (K).trace * (M * L).trace * (N).trace +
        (K).trace * (N * L).trace * (M).trace +
        (K).trace * (L).trace * (N * M).trace +
        (L * K).trace * (N * M).trace +
        (M * K).trace * (N * L).trace +
        (N * K).trace * (M * L).trace +
        (M * L * K).trace * (N).trace +
        (L * M * K).trace * (N).trace +
        (N * L * K).trace * (M).trace +
        (L * N * K).trace * (M).trace +
        (N * M * K).trace * (L).trace +
        (M * N * K).trace * (L).trace +
        (K).trace * (N * M * L).trace +
        (K).trace * (M * N * L).trace +
        (N * M * L * K).trace +
        (M * N * L * K).trace +
        (L * N * M * K).trace +
        (N * L * M * K).trace +
        (L * M * N * K).trace +
        (M * L * N * K).trace := by
  rw [sum_perm_four fun f ↦ ∑ y : Fin 4 → Ω, ∏ j, (![K, L, M, N] j) (y (f j)) (y j)]
  simp only [sum_fin_four, Fin.prod_univ_four]
  rw [← term_0, ← term_1, ← term_2, ← term_3, ← term_4, ← term_5, ← term_6,
    ← term_7, ← term_8, ← term_9, ← term_10, ← term_11, ← term_12, ← term_13,
    ← term_14, ← term_15, ← term_16, ← term_17, ← term_18, ← term_19, ← term_20,
    ← term_21, ← term_22, ← term_23]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [← add_assoc]
  rfl

variable [DecidableEq Ω]

/-- The sum of the traces of `A ⊗ A ⊗ Aᴴ ⊗ Aᴴ` with the permutations of the four copies. -/
noncomputable def fourthMomentTrace (A : Matrix Ω Ω ℂ) : ℝ :=
  ‖A.trace‖ ^ 4 + 4 * (‖A.trace‖ ^ 2 * (A * Aᴴ).trace.re) +
    2 * ((A * A).trace * star A.trace ^ 2).re + 2 * (A * Aᴴ).trace.re ^ 2 +
    ‖(A * A).trace‖ ^ 2 + 8 * (A.trace * (A * Aᴴ * Aᴴ).trace).re +
    2 * (A * Aᴴ * (A * Aᴴ)).trace.re + 4 * (A * A * Aᴴ * Aᴴ).trace.re

private theorem trace_mul_permOp (M : Fin 4 → Matrix Ω Ω ℂ) (σ : Equiv.Perm (Fin 4)) :
    ((Matrix.of fun x y : Fin 4 → Ω ↦ ∏ j, M j (x j) (y j)) *
      PermutationRepresentation.permOp (TensorPower.copyPerm Ω 4) σ).trace =
      ∑ y : Fin 4 → Ω, ∏ j, M j (y (σ j)) (y j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, of_apply,
    PermutationRepresentation.permOp_apply_apply, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Fintype.sum_equiv (TensorPower.copyPerm Ω 4 σ) _ _ fun x ↦ ?_
  simp [TensorPower.copyPerm_apply]

omit [DecidableEq Ω] in
theorem sum_perm_trace_eq (A : Matrix Ω Ω ℂ) :
    ∑ σ : Equiv.Perm (Fin 4), ∑ y : Fin 4 → Ω, ∏ j, (![A, A, Aᴴ, Aᴴ] j) (y (σ j)) (y j) =
      (fourthMomentTrace A : ℂ) := by
  rw [sum_perm_trace_four]
  have e_ha : (Aᴴ * A).trace = (A * Aᴴ).trace := by
    rw [Matrix.trace_mul_comm]
  have e_aha : (A * Aᴴ * A).trace = (A * A * Aᴴ).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e_haa : (Aᴴ * A * A).trace = (A * A * Aᴴ).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e_hha : (Aᴴ * Aᴴ * A).trace = (A * Aᴴ * Aᴴ).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e_ahha : (A * Aᴴ * Aᴴ * A).trace = (A * A * Aᴴ * Aᴴ).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e_haha : (Aᴴ * A * Aᴴ * A).trace = (A * Aᴴ * A * Aᴴ).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e_hhaa : (Aᴴ * Aᴴ * A * A).trace = (A * A * Aᴴ * Aᴴ).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have t1 : Aᴴ.trace = star A.trace := trace_conjTranspose A
  have t2 : (Aᴴ * Aᴴ).trace = star (A * A).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul]
  have t3 : (A * A * Aᴴ).trace = star (A * Aᴴ * Aᴴ).trace := by
    rw [← trace_conjTranspose]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hre {X : Matrix Ω Ω ℂ} (hX : Xᴴ = X) : X.trace = (X.trace.re : ℂ) := by
    have h := trace_conjTranspose X
    rw [hX] at h
    exact (Complex.conj_eq_iff_re.mp h.symm).symm
  have r1 := hre (X := A * Aᴴ) (by simp)
  have r2 := hre (X := A * Aᴴ * (A * Aᴴ)) (by simp)
  have r3 := hre (X := A * A * Aᴴ * Aᴴ) (by simp [Matrix.mul_assoc])
  have r2' : (A * Aᴴ * A * Aᴴ).trace = (A * Aᴴ * (A * Aᴴ)).trace := by
    simp only [Matrix.mul_assoc]
  have n1 (z : ℂ) : ((‖z‖ : ℂ)) ^ 2 = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have n2 (z : ℂ) : ((z.re : ℝ) : ℂ) = (z + star z) / 2 := by
    rw [Complex.re_eq_add_conj, Complex.star_def]
  simp only [e_ha, e_aha, e_haa, e_hha, e_ahha, e_haha, e_hhaa, t1, t2, t3, r2']
  rw [fourthMomentTrace]
  push_cast
  rw [← r1, ← r2, ← r3, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, n1, n1, n2, n2]
  simp only [star_mul', star_pow, star_star]
  ring

theorem fourthMomentTrace_one :
    fourthMomentTrace (1 : Matrix Ω Ω ℂ) = Fintype.card Ω * (Fintype.card Ω + 1) *
      (Fintype.card Ω + 2) * (Fintype.card Ω + 3) := by
  simp [fourthMomentTrace, trace_one]
  norm_cast
  ring

/-- **Fourth moment.** The mean of `|⟨ψ|A|ψ⟩|⁴` over `ψ = U e_a` with `U` Haar distributed. -/
theorem integral_norm_quadForm_pow_four (A : Matrix Ω Ω ℂ) (a : Ω) :
    ∫ U : unitaryGroup Ω ℂ, ‖star ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1) ⬝ᵥ
        A *ᵥ ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1)‖ ^ 4 ∂(unitaryHaar Ω) =
      fourthMomentTrace A / (Fintype.card Ω * (Fintype.card Ω + 1) * (Fintype.card Ω + 2) *
        (Fintype.card Ω + 3)) := by
  let K : Matrix (Fin 4 → Ω) (Fin 4 → Ω) ℂ :=
    Matrix.of fun x y ↦ ∏ j, (![A, A, Aᴴ, Aᴴ] j) (x j) (y j)
  -- the fourth power as a trace on four copies
  have hpow (u : Ω → ℂ) : ((‖star u ⬝ᵥ A *ᵥ u‖ ^ 4 : ℝ) : ℂ) =
      (K * TensorPower.coherentProj 4 u).trace := by
    have h1 (X : Matrix Ω Ω ℂ) : star u ⬝ᵥ X *ᵥ u =
        ∑ p : Ω × Ω, star (u p.1) * X p.1 p.2 * u p.2 := by
      simp only [dotProduct, mulVec, Finset.mul_sum, Fintype.sum_prod_type, Pi.star_apply,
        mul_assoc]
    have h2 : star u ⬝ᵥ Aᴴ *ᵥ u = star (star u ⬝ᵥ A *ᵥ u) := by
      rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, conjTranspose_conjTranspose]
    have h3 : (K * TensorPower.coherentProj 4 u).trace =
        ∏ j, star u ⬝ᵥ (![A, A, Aᴴ, Aᴴ] j) *ᵥ u := by
      simp only [h1, Fintype.prod_sum]
      rw [← (Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ ↦ Ω) (fun _ ↦ Ω)).symm.sum_comp,
        Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, K, of_apply,
        TensorPower.coherentProj, vecMulVec_apply, TensorPower.tensorVec, Pi.star_apply, star_prod]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by simp; ring
    rw [h3, Fin.prod_univ_four]
    change _ = (star u ⬝ᵥ A *ᵥ u) * (star u ⬝ᵥ A *ᵥ u) * (star u ⬝ᵥ Aᴴ *ᵥ u) *
      (star u ⬝ᵥ Aᴴ *ᵥ u)
    rw [h2]
    have n1 (z : ℂ) : ((‖z‖ : ℂ)) ^ 2 = z * star z := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    push_cast
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, n1]
    ring
  -- the sum over the permutations
  have hsym (L : Fin 4 → Matrix Ω Ω ℂ) :
      ((Matrix.of fun x y : Fin 4 → Ω ↦ ∏ j, L j (x j) (y j)) *
        PermutationRepresentation.symProj (TensorPower.copyPerm Ω 4)).trace =
        (24 : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin 4), ∑ y : Fin 4 → Ω, ∏ j, L j (y (σ j)) (y j) := by
    rw [PermutationRepresentation.symProj, Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum]
    simp only [trace_mul_permOp, smul_eq_mul, Fintype.card_perm, Fintype.card_fin]
    norm_num [Nat.factorial]
  have hK : (K * PermutationRepresentation.symProj (TensorPower.copyPerm Ω 4)).trace =
      (24 : ℂ)⁻¹ * (fourthMomentTrace A : ℂ) := by
    rw [← sum_perm_trace_eq, ← hsym]
  have hone : (PermutationRepresentation.symProj (TensorPower.copyPerm Ω 4)).trace =
      (24 : ℂ)⁻¹ * (fourthMomentTrace (1 : Matrix Ω Ω ℂ) : ℂ) := by
    have h : (Matrix.of fun x y : Fin 4 → Ω ↦
        ∏ j, (![1, 1, 1ᴴ, 1ᴴ] j : Matrix Ω Ω ℂ) (x j) (y j)) = 1 := by
      ext x y
      have h' (j : Fin 4) : (![1, 1, 1ᴴ, 1ᴴ] j : Matrix Ω Ω ℂ) = 1 := by
        fin_cases j <;> simp
      simp only [of_apply, h', Matrix.one_apply, Fintype.prod_boole, ← funext_iff]
    rw [← sum_perm_trace_eq, ← hsym, h, Matrix.one_mul]
  -- the average of the trace
  have hint : ∫ U : unitaryGroup Ω ℂ, (K * TensorPower.coherentProj 4
      ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1)).trace ∂(unitaryHaar Ω) =
      (K * TensorPower.unitaryTwirl (TensorPower.coherentProj 4 (Pi.single a 1))).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h := TensorPower.integral_mul_mul_apply K 1 _
        (TensorPower.integrable_twirlIntegrand (TensorPower.coherentProj 4 (Pi.single a 1)))
        (T := TensorPower.unitaryTwirl (TensorPower.coherentProj 4 (Pi.single a 1)))
        (fun _ _ ↦ rfl) x x
      simp only [Matrix.mul_one] at h
      rw [h]
      simp only [TensorPower.coherentProj_mulVec]
    · intro x _
      simp only [TensorPower.coherentProj_mulVec, Matrix.mul_apply (M := K)]
      exact integrable_finsetSum _ fun y _ ↦
        (TensorPower.integrable_twirlIntegrand _ y x).const_mul _
  have hC : ((∫ U : unitaryGroup Ω ℂ, ‖star ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1) ⬝ᵥ
      A *ᵥ ((U : Matrix Ω Ω ℂ) *ᵥ Pi.single a 1)‖ ^ 4 ∂(unitaryHaar Ω) : ℝ) : ℂ) =
      (fourthMomentTrace A / (Fintype.card Ω * (Fintype.card Ω + 1) * (Fintype.card Ω + 2) *
        (Fintype.card Ω + 3)) : ℝ) := by
    rw [← integral_complex_ofReal]
    simp only [hpow]
    rw [hint, TensorPower.unitaryTwirl_coherentProj, Matrix.mul_smul, trace_smul, hK, hone,
      fourthMomentTrace_one, smul_eq_mul]
    push_cast
    field_simp
  exact_mod_cast hC

end StabilizerEntropy
