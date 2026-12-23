/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import QICLean.Analysis.Norm.SchattenNorm
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Continuity of the nuclear norm in matrix coordinates

A finite matrix-unit expansion bounds the nuclear norm by a weighted sum
of the entry magnitudes. With the reverse triangle inequality this gives
continuity in the usual coordinate topology, without fixing a choice of
matrix norm.
-/

@[expose] public section

open scoped Matrix BigOperators
open Filter Topology

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The reverse triangle inequality for the rectangular nuclear norm. -/
theorem abs_traceNorm_sub_le (A B : Matrix m n ℂ) :
    |traceNorm A - traceNorm B| ≤ traceNorm (A - B) := by
  have h (X Y : Matrix m n ℂ) :
      traceNorm X - traceNorm Y ≤ traceNorm (X - Y) := by
    have := traceNorm_add_le (X - Y) Y
    rw [sub_add_cancel] at this
    linarith
  refine abs_le.mpr ⟨?_, h A B⟩
  have hz : traceNorm (B - A) = traceNorm (A - B) := by
    rw [← neg_sub A B, ← neg_one_smul ℂ, traceNorm_smul, norm_neg, norm_one, one_mul]
  linarith [h B A]

/-- A coordinate bound obtained by expanding in matrix units. -/
theorem traceNorm_le_weighted_sum_entries [DecidableEq m] (A : Matrix m n ℂ) :
    traceNorm A ≤ ∑ i, ∑ j, ‖A i j‖ *
      traceNorm (single i j (1 : ℂ)) := by
  conv_lhs => rw [matrix_eq_sum_single A]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (traceNorm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
  simpa only [smul_single, smul_eq_mul, mul_one] using
    traceNorm_smul (A i j) (single i j (1 : ℂ))

/-- The nuclear norm is continuous on rectangular matrices in the coordinate
topology, including when either index type is empty. -/
theorem continuous_traceNorm :
    Continuous (traceNorm : Matrix m n ℂ → ℝ) := by
  classical
  refine continuous_iff_continuousAt.mpr fun A ↦ ?_
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  let g : Matrix m n ℂ → ℝ := fun X ↦
    ∑ i, ∑ j, ‖X i j - A i j‖ * traceNorm (single i j (1 : ℂ))
  have hg : Continuous g := by
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_id.matrix_elem i j).sub continuous_const).norm.mul
        continuous_const
  have hg0 : Tendsto g (𝓝 A) (𝓝 0) := by
    simpa [g] using (hg.continuousAt (x := A)).tendsto
  refine squeeze_zero (fun X ↦ abs_nonneg _) (fun X ↦ ?_) hg0
  exact (abs_traceNorm_sub_le X A).trans
    (traceNorm_le_weighted_sum_entries (X - A))

end Matrix
