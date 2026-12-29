/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.SpinWaveWeights
public import QICLean.Spectral.Gap.SpinWave.CyclicMoments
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

/-- An upper bound on the scalar path form for the neighboring overlaps
yields a lower bound on the gap of the sum of projections. -/
theorem quadraticForm_sum_projections_of_weighted_path_overlap (p : ℕ → E →ₗ[𝕜] E)
    {k : ℕ} (hk : 2 ≤ k) (hp : ∀ i < k, (p i).IsSymmetricProjection)
    (hfar : ∀ i j : ℕ, i + 2 ≤ j → j < k → ∀ x, p i (p j x) = p j (p i x))
    {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ a : ℕ → ℝ, ∑ i ∈ range (k - 1), c i * (a i * a (i + 1)) ≤
      C * ∑ i ∈ range k, a i ^ 2)
    (hnear : ∀ i : ℕ, i + 1 < k → ∀ x, -c i * (‖p i x‖ * ‖p (i + 1) x‖) ≤
      2 * RCLike.re ⟪p i x, p (i + 1) x⟫_𝕜) (x : E) :
    (1 - C) * RCLike.re ⟪(∑ i ∈ range k, p i) x, x⟫_𝕜 ≤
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
  have hadj : -(∑ i ∈ range (k - 1), c i * (a i * a (i + 1))) ≤
      ∑ i ∈ range (k - 1), (B i (i + 1) + B (i + 1) i) := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun i hi ↦ ?_
    rw [hsym, ← neg_mul]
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
  linarith only [hadj, hrest, hc a]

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
  refine quadraticForm_sum_projections_of_weighted_path_overlap p hk hp hfar
    (c := fun _ ↦ c) ?_ hnear x
  intro a
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (SpinWave.path_mode_le_cos a (by omega : 1 ≤ k)) hc

variable {N : ℕ}

/-- Distinct offsets before a complete turn give distinct sites. -/
theorem cyclic_add_cast_ne (s : ZMod N) {i j : ℕ} (hi : i < N) (hj : j < N) (he : i ≠ j) :
    s + i ≠ s + j := by
  intro h
  have h' := congrArg ZMod.val (add_left_cancel h)
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at h'
  exact he h'

/-- Weighted path comparison applied at any chosen origin of the ring. -/
theorem quadraticForm_cyclicWindowSum_of_weighted_overlap
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (p : ZMod N → V →ₗ[ℂ] V) (hp : ∀ i, (p i).IsSymmetricProjection)
    (hfar : ∀ d : ℕ, 2 ≤ d → d + 2 ≤ N → ∀ i : ZMod N, ∀ x,
      p i (p (i + d) x) = p (i + d) (p i x))
    {k : ℕ} (hk : 2 ≤ k) (hN : k + 1 ≤ N) (s : ZMod N)
    {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ a : ℕ → ℝ, ∑ i ∈ range (k - 1), c i * (a i * a (i + 1)) ≤
      C * ∑ i ∈ range k, a i ^ 2)
    (hnear : ∀ (i : ℕ) (x : V), -c i * (‖p (s + i) x‖ * ‖p (s + i + 1) x‖) ≤
      2 * (⟪p (s + i) x, p (s + i + 1) x⟫_ℂ).re) (x : V) :
    (1 - C) * (⟪cyclicWindowSum p k s x, x⟫_ℂ).re ≤
      (⟪cyclicWindowSum p k s x, cyclicWindowSum p k s x⟫_ℂ).re := by
  rw [cyclicWindowSum_eq_sum_range]
  refine quadraticForm_sum_projections_of_weighted_path_overlap
    (fun i : ℕ ↦ p (s + (i : ZMod N))) hk (fun _ _ ↦ hp _) ?_ hc ?_ x
  · intro i j hij hj y
    have hc := hfar (j - i) (by omega) (by omega) (s + (i : ZMod N)) y
    rwa [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (by omega : i ≤ j)] at hc
  · intro i _ y
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact hnear _ y


/-- On a ring, an adjacent overlap bound by one half suffices for every open
window to have gap at least the spin-wave threshold. -/
theorem quadraticForm_cyclicWindowSum_of_overlap
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (p : ZMod N → V →ₗ[ℂ] V) (hp : ∀ i, (p i).IsSymmetricProjection)
    (hfar : ∀ d : ℕ, 2 ≤ d → d + 2 ≤ N → ∀ i : ZMod N, ∀ x,
      p i (p (i + d) x) = p (i + d) (p i x))
    (hnear : ∀ (i : ZMod N) (x : V), -(‖p i x‖ * ‖p (i + 1) x‖) ≤
      2 * (⟪p i x, p (i + 1) x⟫_ℂ).re)
    {k : ℕ} (hk : 2 ≤ k) (hN : k + 1 ≤ N) (s : ZMod N) (x : V) :
    (1 - cos (π / (k + 1))) * (⟪cyclicWindowSum p k s x, x⟫_ℂ).re ≤
      (⟪cyclicWindowSum p k s x, cyclicWindowSum p k s x⟫_ℂ).re := by
  refine quadraticForm_cyclicWindowSum_of_weighted_overlap p hp hfar hk hN s
    (c := fun _ ↦ 1) ?_ ?_ x
  · intro a
    simp only [one_mul]
    exact SpinWave.path_mode_le_cos a (by omega : 1 ≤ k)
  intro i y
  rw [neg_one_mul]
  exact hnear _ y

end ProjectionGeometry
