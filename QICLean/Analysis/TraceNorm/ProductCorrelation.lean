/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import QICLean.Analysis.Norm.SchattenNorm
public import QICLean.Analysis.Norm.Grothendieck.Kronecker
import Mathlib.LinearAlgebra.Matrix.Bilinear
import QICLean.Algebra.Hermitian.OrthogonalProjection
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.Analysis.Norm.RootChannel
import QICLean.Analysis.TraceNorm.Variational

/-!
# From product operators to all operators of two systems

A linear functional on the operators of `p ⊗ q` that is at most `ε ‖X‖ ‖Y‖` on the products `X ⊗ Y`
is at most `min(d², 2d) ε ‖Z‖` on the operators `(P ⊗ 1) Z (P ⊗ 1)`, where `P` has rank `D`
and `d = min(D, dim q)`. With `P = 1` this bounds the trace norm of a matrix whose pairing
with every product operator is small. It applies to `ρ - ρ_p ⊗ ρ_q` when correlations are small.

## Main results

* `Matrix.norm_map_conj_isometry_le_testCost`, `Matrix.norm_map_conj_projection_le_testCost`
  give a bound on a subspace of the first factor.
* `Matrix.traceNorm_le_of_forall_product_unitaries`: the bound on the trace norm.

## References

* M. B. Hastings, *An area law for one-dimensional quantum systems*, arXiv:0705.2024, where a
  decay of correlations is combined with a truncation of the Schmidt rank.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

open Grothendieck

variable {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
  [DecidableEq p] [DecidableEq q] [DecidableEq r]

/-- A functional bounded by `ε ‖X‖ ‖Y‖` on products is at most `min(d², 2d) ε ‖Z‖` on
`(W Wᴴ ⊗ 1) Z (W Wᴴ ⊗ 1)` for a contraction `W` with `d = min(dim r, dim q)`. -/
theorem norm_map_conj_isometry_le_testCost (F : Matrix (p × q) (p × q) ℂ →ₗ[ℂ] ℂ) {ε : ℝ}
    (hF : ∀ X Y, ‖F (X ⊗ₖ Y)‖ ≤ ε * ‖X‖ * ‖Y‖) (hε : 0 ≤ ε) {W : Matrix p r ℂ} (hW : ‖W‖ ≤ 1)
    (Z : Matrix (p × q) (p × q) ℂ) :
    ‖F (((W * Wᴴ) ⊗ₖ (1 : Matrix q q ℂ)) * Z * ((W * Wᴴ) ⊗ₖ (1 : Matrix q q ℂ)))‖ ≤
      testCost (min (Fintype.card r) (Fintype.card q)) * ε * ‖Z‖ := by
  set K := (Wᴴ ⊗ₖ (1 : Matrix q q ℂ)) * Z * (W ⊗ₖ (1 : Matrix q q ℂ)) with hK
  have hW' : ‖Wᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have hKn : ‖K‖ ≤ ‖Z‖ := by
    have h1 := (l2_opNorm_kronecker_one_le (κ := q) W).trans hW
    have h2 := (l2_opNorm_kronecker_one_le (κ := q) Wᴴ).trans hW'
    refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h1).trans ?_)
    exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h2)
  let G : Matrix (r × q) (r × q) ℂ →ₗ[ℂ] ℂ :=
    F ∘ₗ mulRightLinearMap _ ℂ (Wᴴ ⊗ₖ (1 : Matrix q q ℂ)) ∘ₗ
      mulLeftLinearMap _ ℂ (W ⊗ₖ (1 : Matrix q q ℂ))
  have hG : ∀ X Y, ‖G (X ⊗ₖ Y)‖ ≤ ε * ‖X‖ * ‖Y‖ := by
    intro X Y
    change ‖F ((W ⊗ₖ (1 : Matrix q q ℂ)) * (X ⊗ₖ Y) * (Wᴴ ⊗ₖ (1 : Matrix q q ℂ)))‖ ≤ _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    refine (hF _ _).trans ?_
    have h : ‖W * X * Wᴴ‖ ≤ ‖X‖ := by
      refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hW').trans ?_)
      exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hW)
    gcongr
  have he : G K = F (((W * Wᴴ) ⊗ₖ (1 : Matrix q q ℂ)) * Z * ((W * Wᴴ) ⊗ₖ (1 : Matrix q q ℂ))) := by
    have h : (W * Wᴴ) ⊗ₖ (1 : Matrix q q ℂ) =
        (W ⊗ₖ (1 : Matrix q q ℂ)) * (Wᴴ ⊗ₖ (1 : Matrix q q ℂ)) := by
      rw [← mul_kronecker_mul, Matrix.one_mul]
    simp only [G, LinearMap.comp_apply, mulRightLinearMap_apply, mulLeftLinearMap_apply,
      hK, h, Matrix.mul_assoc]
  rw [← he]
  exact (norm_map_le hε hG K).trans
    (mul_le_mul_of_nonneg_left hKn (mul_nonneg (testCost_nonneg _) hε))

/-- A functional that is at most `ε ‖X‖ ‖Y‖` on the products `X ⊗ Y` is at most `D² ε ‖Z‖` on
`(W Wᴴ ⊗ 1) Z (W Wᴴ ⊗ 1)` for an isometry `W` from a space of dimension `D` to the first factor. -/
theorem norm_map_conj_isometry_le (F : Matrix (p × q) (p × q) ℂ →ₗ[ℂ] ℂ) {ε : ℝ}
    (hF : ∀ X Y, ‖F (X ⊗ₖ Y)‖ ≤ ε * ‖X‖ * ‖Y‖) (hε : 0 ≤ ε) {W : Matrix p r ℂ} (hW : ‖W‖ ≤ 1)
    (Z : Matrix (p × q) (p × q) ℂ) :
    ‖F (((W * Wᴴ) ⊗ₖ (1 : Matrix q q ℂ)) * Z * ((W * Wᴴ) ⊗ₖ (1 : Matrix q q ℂ)))‖ ≤
      (Fintype.card r : ℝ) ^ 2 * ε * ‖Z‖ := by
  refine (norm_map_conj_isometry_le_testCost F hF hε hW Z).trans ?_
  gcongr
  exact testCost_le_sq (min_le_left _ _)

/-- A functional bounded by `ε ‖X‖ ‖Y‖` on products is at most `min(d², 2d) ε ‖Z‖` on
`(P ⊗ 1) Z (P ⊗ 1)` for a projection `P` of rank `D`, with `d = min(D, dim q)`. -/
theorem norm_map_conj_projection_le_testCost (F : Matrix (p × q) (p × q) ℂ →ₗ[ℂ] ℂ) {ε : ℝ}
    (hF : ∀ X Y, ‖F (X ⊗ₖ Y)‖ ≤ ε * ‖X‖ * ‖Y‖) (hε : 0 ≤ ε) {P : Matrix p p ℂ}
    (hP : IsStarProjection P) (Z : Matrix (p × q) (p × q) ℂ) :
    ‖F ((P ⊗ₖ (1 : Matrix q q ℂ)) * Z * (P ⊗ₖ (1 : Matrix q q ℂ)))‖ ≤
      testCost (min (Matrix.rank P) (Fintype.card q)) * ε * ‖Z‖ := by
  obtain ⟨n, W, hW, rfl⟩ := hP.exists_matrix_range_isometry
  have hn : (W * Wᴴ).rank = n := by
    rw [rank_self_mul_conjTranspose, ← rank_conjTranspose_mul_self, hW, rank_one, Fintype.card_fin]
  have h := norm_map_conj_isometry_le_testCost F hF hε (IsIsometry.l2_opNorm_le_one hW) Z
  rw [Fintype.card_fin] at h
  rwa [hn]

/-- A functional that is at most `ε ‖X‖ ‖Y‖` on the products `X ⊗ Y` is at most `D² ε ‖Z‖` on
`(P ⊗ 1) Z (P ⊗ 1)` for a projection `P` of rank `D` of the first factor. -/
theorem norm_map_conj_projection_le (F : Matrix (p × q) (p × q) ℂ →ₗ[ℂ] ℂ) {ε : ℝ}
    (hF : ∀ X Y, ‖F (X ⊗ₖ Y)‖ ≤ ε * ‖X‖ * ‖Y‖) (hε : 0 ≤ ε) {P : Matrix p p ℂ}
    (hP : IsStarProjection P) (Z : Matrix (p × q) (p × q) ℂ) :
    ‖F ((P ⊗ₖ (1 : Matrix q q ℂ)) * Z * (P ⊗ₖ (1 : Matrix q q ℂ)))‖ ≤
      (Matrix.rank P : ℝ) ^ 2 * ε * ‖Z‖ := by
  refine (norm_map_conj_projection_le_testCost F hF hε hP Z).trans ?_
  gcongr
  exact testCost_le_sq (min_le_left _ _)

/-- A matrix on `p ⊗ q` whose trace against every product `X ⊗ Y` is at most `ε ‖X‖ ‖Y‖` has trace
norm at most `min(d², 2d) ε` with `d` the smaller dimension. -/
theorem traceNorm_le_of_forall_kronecker_testCost {A : Matrix (p × q) (p × q) ℂ} {ε : ℝ}
    (hA : ∀ X Y, ‖(A * (X ⊗ₖ Y)).trace‖ ≤ ε * ‖X‖ * ‖Y‖) (hε : 0 ≤ ε) :
    traceNorm A ≤ testCost (min (Fintype.card p) (Fintype.card q)) * ε := by
  obtain ⟨U, hU, hUA⟩ := exists_mem_unitaryGroup_trace_conjTranspose_mul_eq A
  let F : Matrix (p × q) (p × q) ℂ →ₗ[ℂ] ℂ := traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ A
  have h := norm_map_le (F := F) hε hA Uᴴ
  have hUn : ‖Uᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact IsIsometry.l2_opNorm_le_one (mem_unitaryGroup_iff'.mp hU)
  have hF : F Uᴴ = (traceNorm A : ℂ) := by
    change (A * Uᴴ).trace = _
    rw [← Complex.conj_ofReal, ← Complex.star_def, ← hUA, ← trace_conjTranspose,
      conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm]
  rw [hF, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg A)] at h
  exact h.trans (mul_le_of_le_one_right (mul_nonneg (testCost_nonneg _) hε) hUn)

/-- Product unitary tests suffice to control the trace norm. -/
theorem traceNorm_le_of_forall_product_unitaries {A : Matrix (p × q) (p × q) ℂ} {ε : ℝ}
    (hA : ∀ U : unitaryGroup p ℂ, ∀ V : unitaryGroup q ℂ,
      ‖(A * (U.val ⊗ₖ V.val)).trace‖ ≤ ε) (hε : 0 ≤ ε) :
    traceNorm A ≤ testCost (min (Fintype.card p) (Fintype.card q)) * ε := by
  let F : Matrix (p × q) (p × q) ℂ →ₗ[ℂ] ℂ := traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ A
  exact traceNorm_le_of_forall_kronecker_testCost (norm_map_kronecker_le (F := F) hA) hε

/-- A matrix on `p ⊗ q` whose trace against every product `X ⊗ Y` is at most `ε ‖X‖ ‖Y‖` has trace
norm at most `(dim p)² ε`. -/
theorem traceNorm_le_of_forall_kronecker {A : Matrix (p × q) (p × q) ℂ} {ε : ℝ}
    (hA : ∀ X Y, ‖(A * (X ⊗ₖ Y)).trace‖ ≤ ε * ‖X‖ * ‖Y‖) (hε : 0 ≤ ε) :
    traceNorm A ≤ (Fintype.card p : ℝ) ^ 2 * ε := by
  refine (traceNorm_le_of_forall_kronecker_testCost hA hε).trans ?_
  gcongr
  exact testCost_le_sq (min_le_left _ _)

end Matrix
