/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.SpinWaveWeights
public import QICLean.Analysis.Projection.Geometry
import QICLean.Algebra.Combinatorics.ZModCyclicSums
import Mathlib.Tactic.Linarith

/-!
# A local gap from the overlap of adjacent projections

In the square of the Hamiltonian only neighboring projections can contribute
negatively. The sharp path inequality controls these terms. The coefficient `c`
bounds the negative part of the anticommutator as a bilinear form in the norms
of the two projected vectors. For the exchange ferromagnet, `c = 1`.
-/

@[expose] public section

open scoped InnerProductSpace
open Real Finset

namespace ProjectionGeometry

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A chain of `k` projections with adjacent overlap at most `c / 2` in the
negative direction has gap at least `1 - c cos (π / (k+1))` above the kernel. -/
theorem quadraticForm_sum_projections_of_path_overlap (p : ℕ → E →ₗ[𝕜] E)
    {k : ℕ} (hk : 2 ≤ k) (hp : ∀ i < k, (p i).IsSymmetricProjection)
    (hfar : ∀ i j : ℕ, i + 2 ≤ j → j < k → ∀ x, p i (p j x) = p j (p i x))
    {c : ℝ} (hc : 0 ≤ c)
    (hnear : ∀ i : ℕ, i + 1 < k → ∀ x, -c * (‖p i x‖ * ‖p (i + 1) x‖) ≤
      2 * RCLike.re ⟪p i x, p (i + 1) x⟫_𝕜) (x : E) :
    (1 - c * cos (π / (k + 1))) * RCLike.re ⟪(∑ i ∈ range k, p i) x, x⟫_𝕜 ≤
      RCLike.re ⟪(∑ i ∈ range k, p i) x, (∑ i ∈ range k, p i) x⟫_𝕜 := by
  let a (i : ℕ) := ‖p i x‖
  let B (i j : ℕ) := RCLike.re ⟪p i x, p j x⟫_𝕜
  have hdiag (i : ℕ) : B i i = a i ^ 2 := inner_self_eq_norm_sq (𝕜 := 𝕜) _
  have hmean : RCLike.re ⟪(∑ i ∈ range k, p i) x, x⟫_𝕜 = ∑ i ∈ range k, a i ^ 2 := by
    rw [LinearMap.sum_apply, sum_inner, map_sum]
    exact sum_congr rfl fun i hi ↦ by
      rw [← (hp i (mem_range.mp hi)).re_inner_apply_apply_self]
      exact hdiag i
  have hsq : RCLike.re ⟪(∑ i ∈ range k, p i) x, (∑ i ∈ range k, p i) x⟫_𝕜 =
      ∑ i ∈ range k, ∑ j ∈ range k, B i j := by
    rw [LinearMap.sum_apply, sum_inner, map_sum]
    exact sum_congr rfl fun i _ ↦ by rw [inner_sum, map_sum]
  have hsym (i j : ℕ) : B i j + B j i = 2 * B i j := by
    rw [show B j i = B i j from inner_re_symm (𝕜 := 𝕜) _ _, two_mul]
  have hadj : -c * (∑ i ∈ range (k - 1), a i * a (i + 1)) ≤
      ∑ i ∈ range (k - 1), (B i (i + 1) + B (i + 1) i) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    rw [hsym]
    exact hnear i (by have := mem_range.mp hi; omega) x
  have hrest : 0 ≤ ∑ d ∈ Ico 2 k, ∑ i ∈ range (k - d),
      (B i (i + d) + B (i + d) i) := by
    refine sum_nonneg fun d hd ↦ sum_nonneg fun i hi ↦ ?_
    rw [hsym]
    obtain ⟨hd1, hd2⟩ := mem_Ico.mp hd
    have hi' := mem_range.mp hi
    exact mul_nonneg zero_le_two ((hp i (by omega)).re_inner_apply_apply_nonneg_of_commute
      (hp (i + d) (by omega)) (hfar i _ (by omega) (by omega)) x)
  rw [hmean, hsq, ZModCyclicSums.sum_range_range_eq, sum_congr rfl (fun i _ ↦ hdiag i),
    sum_eq_sum_Ico_succ_bot (show 1 < k from hk)]
  linarith only [hadj, hrest, mul_le_mul_of_nonneg_left
    (SpinWave.path_mode_le_cos a (by omega : 1 ≤ k)) hc]

end ProjectionGeometry
