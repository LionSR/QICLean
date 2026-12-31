/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.EvenPowers
public import QICLean.Probability.HilbertKernel

/-!
# Log-supermodularity of stationary amplitudes

The diagonal of an even power tends to the square of the amplitude
when the fixed space of the square is a line. No rate of convergence is
required for the log-supermodularity inequality to pass to the limit.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace ProbabilityTheory

variable {α E : Type*} [DistribLattice α] [LocallyFiniteOrder α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {b : HilbertBasis α ℝ E} {T : E →L[ℝ] E} {w : E}

omit [DistribLattice α] [LocallyFiniteOrder α] in
/-- Each return amplitude tends to the corresponding stationary mass
along the even powers of a symmetric contraction with one fixed line
for its square. -/
theorem _root_.HilbertBasis.tendsto_diagonal_even (b : HilbertBasis α ℝ E)
    (hT : T.toLinearMap.IsSymmetric) (h : ∀ y, ‖T y‖ ≤ ‖y‖)
    (hw : ‖w‖ = 1) (hTw : T w = w)
    (hline : ∀ y, T (T y) = y → ∃ c : ℝ, y = c • w) (i : α) :
    Tendsto (fun n : ℕ ↦ ⟪b i, (T ^ (n + n)) (b i)⟫_ℝ) atTop (𝓝 ((b.repr w i) ^ 2)) := by
  have ht := ContinuousLinearMap.tendsto_even_pow_of_fixed_line hT h hw hTw hline (b i)
  have hc : Tendsto (fun _ : ℕ ↦ b i) atTop (𝓝 (b i)) := tendsto_const_nhds
  simpa only [real_inner_smul_right, real_inner_comm (b i) w, b.repr_apply_apply, sq]
    using hc.inner (𝕜 := ℝ) ht

/-- Log-supermodularity passes from the kernel of a symmetric contraction
to a nonnegative stationary unit vector spanning the fixed space of
the square. The vector may have zeros. -/
theorem IsMTP2.stationary
    (hK : IsMTP2 (fun z : α × α ↦ ⟪b z.1, T (b z.2)⟫_ℝ))
    (hT : T.toLinearMap.IsSymmetric) (h : ∀ y, ‖T y‖ ≤ ‖y‖)
    (hw : ‖w‖ = 1) (hTw : T w = w)
    (hline : ∀ y, T (T y) = y → ∃ c : ℝ, y = c • w)
    (hpos : ∀ i, 0 ≤ b.repr w i) :
    IsMTP2 (fun i ↦ b.repr w i) := by
  have hp : IsMTP2 (fun i ↦ (b.repr w i) ^ 2) := by
    refine isMTP2_of_tendsto (l := atTop)
      (f := fun n : ℕ ↦ fun i ↦ ⟪b i, (T ^ (n + n)) (b i)⟫_ℝ) (fun i ↦ ?_) ?_
    · exact b.tendsto_diagonal_even hT h hw hTw hline i
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have he := hK.inner_pow (n + n) (by omega)
      exact ⟨fun i ↦ he.1 (i, i), fun i j ↦ he.2 (i, i) (j, j)⟩
  refine ⟨hpos, fun i j ↦ le_of_sq_le_sq ?_ (mul_nonneg (hpos _) (hpos _))⟩
  rw [mul_pow, mul_pow]
  exact hp.2 i j

end ProbabilityTheory
