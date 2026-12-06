/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# Continuity of the nuclear norm in matrix coordinates

A finite matrix-unit expansion bounds the nuclear norm by a weighted sum
of the entry magnitudes. With the reverse triangle inequality this gives
continuity in the usual coordinate topology, without choosing a matrix
norm instance.
-/

open scoped Matrix BigOperators
open Filter Topology

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The reverse triangle inequality for the rectangular nuclear norm. -/
theorem abs_rectangularTraceNorm_sub_le (A B : Matrix m n ℂ) :
    |rectangularTraceNorm A - rectangularTraceNorm B| ≤ rectangularTraceNorm (A - B) := by
  have h (X Y : Matrix m n ℂ) :
      rectangularTraceNorm X - rectangularTraceNorm Y ≤ rectangularTraceNorm (X - Y) := by
    have := rectangularTraceNorm_add_le (X - Y) Y
    rw [sub_add_cancel] at this
    linarith
  refine abs_le.mpr ⟨?_, h A B⟩
  have hz : rectangularTraceNorm (B - A) = rectangularTraceNorm (A - B) := by
    rw [← neg_sub A B, ← neg_one_smul ℂ, rectangularTraceNorm_smul, norm_neg, norm_one, one_mul]
  linarith [h B A]

/-- A coordinate bound obtained by expanding in matrix units. -/
theorem rectangularTraceNorm_le_weighted_sum_entries [DecidableEq m] (A : Matrix m n ℂ) :
    rectangularTraceNorm A ≤ ∑ i, ∑ j, ‖A i j‖ *
      rectangularTraceNorm (single i j (1 : ℂ)) := by
  conv_lhs => rw [matrix_eq_sum_single A]
  refine (rectangularTraceNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (rectangularTraceNorm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
  simpa only [smul_single, smul_eq_mul, mul_one] using
    rectangularTraceNorm_smul (A i j) (single i j (1 : ℂ))

/-- The nuclear norm is continuous on rectangular matrices in the coordinate
topology, including when either index type is empty. -/
theorem continuous_rectangularTraceNorm :
    Continuous (rectangularTraceNorm : Matrix m n ℂ → ℝ) := by
  classical
  refine continuous_iff_continuousAt.mpr fun A ↦ ?_
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  let g : Matrix m n ℂ → ℝ := fun X ↦
    ∑ i, ∑ j, ‖X i j - A i j‖ * rectangularTraceNorm (single i j (1 : ℂ))
  have hg : Continuous g := by
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_id.matrix_elem i j).sub continuous_const).norm.mul
        continuous_const
  have hg0 : Tendsto g (𝓝 A) (𝓝 0) := by
    simpa [g] using (hg.continuousAt (x := A)).tendsto
  refine squeeze_zero (fun X ↦ abs_nonneg _) (fun X ↦ ?_) hg0
  exact (abs_rectangularTraceNorm_sub_le X A).trans
    (rectangularTraceNorm_le_weighted_sum_entries (X - A))

end Matrix
