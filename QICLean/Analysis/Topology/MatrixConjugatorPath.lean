/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UnitInterval
public import QICLean.Init.EmptyIndex
import QICLean.Algebra.MatrixAlgebra.MatrixUnitConjugator

/-!
# A continuous path of conjugations is conjugation by a continuous path of matrices

Let `α_t(M) = Y_t M Y_t⁻¹`, `t ∈ [0,1]`, be continuous in `t` for each `M`. The matrices `Y_t` are
determined up to scalars, and they can be chosen continuous in `t`.

Applied to an invertible matrix `W`, the matrix-unit conjugator of `α_t` is
`(Y_t⁻¹ W)₀₀ Y_t`, continuous in `t`. For `W = Y_s` the coefficient is nonzero if `s` is close to
`t`, uniformly on `[0,1]`. So one starts from `Y_0` and applies the matrix-unit conjugators of the
parameters `min t (k/n)`, `k = 1, …, n`.
-/

public section

open scoped Matrix

namespace Matrix

/-- **A continuous path of conjugations is conjugation by a continuous path of matrices.**
If `α_t(M) = Y_t M Y_t⁻¹` depends continuously on `t ∈ [0,1]` for each `M`, there are invertible
matrices `X_t`, continuous in `t`, with `α_t(M) X_t = X_t M`. -/
theorem exists_continuous_conjugator_path {D : ℕ} (hD : 0 < D)
    (α : unitInterval → Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ)
    (hα : ∀ M, Continuous fun t ↦ α t M)
    (h : ∀ t, ∃ Y : GL (Fin D) ℂ, ∀ M, α t M = Y * M * (Y⁻¹ : GL (Fin D) ℂ)) :
    ∃ X : unitInterval → Matrix (Fin D) (Fin D) ℂ, Continuous X ∧ (∀ t, (X t).det ≠ 0) ∧
      ∀ t M, α t M * X t = X t * M := by
  choose Y hY using h
  let o : Fin D := ⟨0, hD⟩
  let q (p : unitInterval × unitInterval) : ℂ :=
    (α p.1 (single o o 1) * α p.2 (single o o 1)).trace
  have hq : Continuous q :=
    (((hα _).comp continuous_fst).matrix_mul ((hα _).comp continuous_snd)).matrix_trace
  have hqY (s t : unitInterval) : q (s, t) =
      ((((Y s)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * Y t) o o *
        ((((Y t)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * Y s) o o := by
    have hE (N M : Matrix (Fin D) (Fin D) ℂ) :
        (single o o 1 * N * single o o 1 * M).trace = N o o * M o o := by
      rw [single_mul_mul_single, trace_single_mul]
      simp
    rw [← hE]
    simp only [q, hY, Matrix.mul_assoc]
    rw [trace_mul_comm (Y s : Matrix (Fin D) (Fin D) ℂ)]
    simp only [Matrix.mul_assoc]
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hq) 1 one_pos
  have hne {s t : unitInterval} (hst : dist s t < δ) :
      ((((Y s)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * Y t) o o ≠ 0 := by
    intro h0
    have h1 : dist (q (s, t)) (q (s, s)) < 1 :=
      hclose (by simpa [Prod.dist_eq, dist_comm] using hst)
    rw [hqY, hqY, h0] at h1
    simp at h1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let c (k : ℕ) (t : unitInterval) : unitInterval :=
    min t ⟨min 1 (k / (n + 1)), by positivity, min_le_left _ _⟩
  have hc (k : ℕ) : Continuous (c k) := continuous_id.min continuous_const
  have hstep (k : ℕ) (t : unitInterval) : dist (c (k + 1) t) (c k t) < δ := by
    refine lt_of_le_of_lt ?_ hn
    rw [Subtype.dist_eq, Real.dist_eq]
    have h0 (x : ℝ) : |x - x| ≤ 1 / ((n : ℝ) + 1) := by
      rw [sub_self, abs_zero]
      positivity
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (h0 _) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (h0 _) ?_)
    rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
  have key (k : ℕ) : ∃ P : unitInterval → Matrix (Fin D) (Fin D) ℂ, Continuous P ∧
      ∀ t, ∃ a : ℂ, a ≠ 0 ∧ P t = a • (Y (c k t) : Matrix (Fin D) (Fin D) ℂ) := by
    induction k with
    | zero =>
      refine ⟨fun _ ↦ Y 0, continuous_const, fun t ↦ ⟨1, one_ne_zero, ?_⟩⟩
      have : c 0 t = 0 := le_antisymm ((min_le_right _ _).trans (by simp)) bot_le
      rw [this, one_smul]
    | succ k ih =>
      obtain ⟨P, hP, hPY⟩ := ih
      refine ⟨fun t ↦ matrixUnitConjugator (α (c (k + 1) t)) (P t) o, ?_, fun t ↦ ?_⟩
      · exact continuous_matrix fun i j ↦
          (((hα _).comp (hc _)).matrix_mul hP).matrix_elem i o
      · obtain ⟨a, ha, hPt⟩ := hPY t
        refine ⟨_, mul_ne_zero ha (hne (hstep k t)), ?_⟩
        exact (matrixUnitConjugator_eq_smul _ _ _ _ (hY _)).trans (by
          rw [hPt, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul])
  obtain ⟨P, hP, hPY⟩ := key (n + 1)
  have hlast (t : unitInterval) : c (n + 1) t = t := by
    refine min_eq_left (Subtype.coe_le_coe.mp ?_)
    simpa [div_self (Nat.cast_add_one_ne_zero (R := ℝ) n)] using unitInterval.le_one t
  refine ⟨P, hP, fun t ↦ ?_, fun t M ↦ ?_⟩ <;> obtain ⟨a, ha, hPt⟩ := hPY t <;>
    rw [hPt, hlast]
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ha) (Y t).det_ne_zero
  · rw [hY, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (_ * M), Units.inv_mul,
      Matrix.mul_one]

end Matrix
