/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import QICLean.Algebra.PartialTrace
public import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Algebra.Hermitian.OrthogonalProjection
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.Analysis.Norm.RootChannel
import QICLean.Analysis.TraceNorm.Variational

/-!
# From product operators to all operators of two systems

A linear functional on the operators of `p ⊗ q` that is at most `ε ‖X‖ ‖Y‖` on the products `X ⊗ Y`
is at most `D² ε ‖Z‖` on the operators `(P ⊗ 1) Z (P ⊗ 1)`, where `P` is a projection of rank `D` of
the first factor. With `P = 1` this bounds the trace norm of a matrix whose pairing with every
product operator is small, in particular of `ρ - ρ_p ⊗ ρ_q` when the correlations between the two
factors are small.

## Main results

* `Matrix.norm_map_conj_isometry_le`, `Matrix.norm_map_conj_projection_le`: the bound on a
  subspace of the first factor.
* `Matrix.traceNorm_le_of_forall_kronecker`: the bound on the trace norm.

## References

* M. B. Hastings, *An area law for one-dimensional quantum systems*, arXiv:0705.2024, where a
  decay of correlations is combined with a truncation of the Schmidt rank.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
  [DecidableEq p] [DecidableEq q] [DecidableEq r]

private theorem norm_single_one_le_one (i j : r) : ‖(single i j 1 : Matrix r r ℂ)‖ ≤ 1 := by
  refine l2_opNorm_le_one_of_conjTranspose_mul_self_le_one ?_
  have h : (single i j (1 : ℂ))ᴴ * single i j 1 = single j j 1 := by simp
  rw [h]
  have h' : IsStarProjection (single j j (1 : ℂ)) :=
    ⟨by simp [IsIdempotentElem], by simp [IsSelfAdjoint, star_eq_conjTranspose]⟩
  exact h'.norm_le

/-- A functional that is at most `ε ‖X‖ ‖Y‖` on the products `X ⊗ Y` is at most `D² ε ‖Z‖` on
`(W Wᴴ ⊗ 1) Z (W Wᴴ ⊗ 1)` for an isometry `W` from a space of dimension `D` to the first factor. -/
theorem norm_map_conj_isometry_le (F : Matrix (p × q) (p × q) ℂ →ₗ[ℂ] ℂ) {ε : ℝ}
    (hF : ∀ X Y, ‖F (X ⊗ₖ Y)‖ ≤ ε * ‖X‖ * ‖Y‖) (hε : 0 ≤ ε) {W : Matrix p r ℂ} (hW : ‖W‖ ≤ 1)
    (Z : Matrix (p × q) (p × q) ℂ) :
    ‖F (((W * Wᴴ) ⊗ₖ (1 : Matrix q q ℂ)) * Z * ((W * Wᴴ) ⊗ₖ (1 : Matrix q q ℂ)))‖ ≤
      (Fintype.card r : ℝ) ^ 2 * ε * ‖Z‖ := by
  set K := (Wᴴ ⊗ₖ (1 : Matrix q q ℂ)) * Z * (W ⊗ₖ (1 : Matrix q q ℂ)) with hK
  have hW' : ‖Wᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have hKn : ‖K‖ ≤ ‖Z‖ := by
    have h1 := (l2_opNorm_kronecker_one_le (κ := q) W).trans hW
    have h2 := (l2_opNorm_kronecker_one_le (κ := q) Wᴴ).trans hW'
    refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h1).trans ?_)
    exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h2)
  have hsum : K = ∑ i, ∑ j, single i j (1 : ℂ) ⊗ₖ K.submatrix (i, ·) (j, ·) := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp [Matrix.sum_apply, single_apply, ite_and]
  have hdec : ((W * Wᴴ) ⊗ₖ (1 : Matrix q q ℂ)) * Z * ((W * Wᴴ) ⊗ₖ (1 : Matrix q q ℂ)) =
      ∑ i, ∑ j, (W * single i j (1 : ℂ) * Wᴴ) ⊗ₖ K.submatrix (i, ·) (j, ·) := by
    have h1 : (W * Wᴴ) ⊗ₖ (1 : Matrix q q ℂ) =
        (W ⊗ₖ (1 : Matrix q q ℂ)) * (Wᴴ ⊗ₖ (1 : Matrix q q ℂ)) := by
      rw [← mul_kronecker_mul, Matrix.one_mul]
    calc _ = (W ⊗ₖ (1 : Matrix q q ℂ)) * K * (Wᴴ ⊗ₖ (1 : Matrix q q ℂ)) := by
          rw [h1, hK]; simp only [Matrix.mul_assoc]
      _ = _ := by
          conv_lhs => rw [hsum]
          simp only [Matrix.mul_sum, Matrix.sum_mul, ← mul_kronecker_mul, Matrix.one_mul,
            Matrix.mul_one]
  rw [hdec, map_sum]
  have hterm (i j : r) :
      ‖F ((W * single i j (1 : ℂ) * Wᴴ) ⊗ₖ K.submatrix (i, ·) (j, ·))‖ ≤ ε * ‖Z‖ := by
    have h1 : ‖W * single i j (1 : ℂ) * Wᴴ‖ ≤ 1 :=
      l2_opNorm_mul_le_one _ _ (l2_opNorm_mul_le_one _ _ hW (norm_single_one_le_one i j)) hW'
    have h2 : ‖K.submatrix (i, ·) (j, ·)‖ ≤ ‖Z‖ :=
      (l2_opNorm_submatrix_le_of_injective _ (Prod.mk_right_injective i)
        (Prod.mk_right_injective j)).trans hKn
    refine (hF _ _).trans ?_
    gcongr
    exact mul_le_of_le_one_right hε h1
  calc _ ≤ ∑ _i : r, ∑ _j : r, ε * ‖Z‖ := by
        refine norm_sum_le_of_le _ fun i _ ↦ ?_
        rw [map_sum]
        exact norm_sum_le_of_le _ fun j _ ↦ hterm i j
    _ = _ := by simp; ring

/-- A functional that is at most `ε ‖X‖ ‖Y‖` on the products `X ⊗ Y` is at most `D² ε ‖Z‖` on
`(P ⊗ 1) Z (P ⊗ 1)` for a projection `P` of rank `D` of the first factor. -/
theorem norm_map_conj_projection_le (F : Matrix (p × q) (p × q) ℂ →ₗ[ℂ] ℂ) {ε : ℝ}
    (hF : ∀ X Y, ‖F (X ⊗ₖ Y)‖ ≤ ε * ‖X‖ * ‖Y‖) (hε : 0 ≤ ε) {P : Matrix p p ℂ}
    (hP : IsStarProjection P) (Z : Matrix (p × q) (p × q) ℂ) :
    ‖F ((P ⊗ₖ (1 : Matrix q q ℂ)) * Z * (P ⊗ₖ (1 : Matrix q q ℂ)))‖ ≤
      (Matrix.rank P : ℝ) ^ 2 * ε * ‖Z‖ := by
  obtain ⟨n, W, hW, rfl⟩ := hP.exists_matrix_range_isometry
  have hn : (W * Wᴴ).rank = n := by
    rw [rank_self_mul_conjTranspose, ← rank_conjTranspose_mul_self, hW, rank_one, Fintype.card_fin]
  have h := norm_map_conj_isometry_le F hF hε (IsIsometry.l2_opNorm_le_one hW) Z
  rw [Fintype.card_fin] at h
  rwa [hn]

/-- A matrix on `p ⊗ q` whose trace against every product `X ⊗ Y` is at most `ε ‖X‖ ‖Y‖` has trace
norm at most `(dim p)² ε`. -/
theorem traceNorm_le_of_forall_kronecker {A : Matrix (p × q) (p × q) ℂ} {ε : ℝ}
    (hA : ∀ X Y, ‖(A * (X ⊗ₖ Y)).trace‖ ≤ ε * ‖X‖ * ‖Y‖) (hε : 0 ≤ ε) :
    traceNorm A ≤ (Fintype.card p : ℝ) ^ 2 * ε := by
  obtain ⟨U, hU, hUA⟩ := exists_mem_unitaryGroup_trace_conjTranspose_mul_eq A
  let F : Matrix (p × q) (p × q) ℂ →ₗ[ℂ] ℂ := traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ A
  have h := norm_map_conj_isometry_le F hA hε (W := (1 : Matrix p p ℂ))
    (IsStarProjection.one _).norm_le Uᴴ
  have hUn : ‖Uᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact IsIsometry.l2_opNorm_le_one (mem_unitaryGroup_iff'.mp hU)
  have hF : F Uᴴ = (traceNorm A : ℂ) := by
    change (A * Uᴴ).trace = _
    rw [← Complex.conj_ofReal, ← Complex.star_def, ← hUA, ← trace_conjTranspose,
      conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm]
  simp only [conjTranspose_one, Matrix.mul_one, one_kronecker_one, Matrix.one_mul] at h
  rw [hF, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg A)] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) hUn)

end Matrix
