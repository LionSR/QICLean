/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Analysis.Real.SpinWaveWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An odd path with alternating overlaps

The largest eigenvalue of a symmetric tridiagonal matrix of odd order with
alternating off-diagonal entries follows from Gover, Theorem 2.3
(doi:10.1016/0024-3795(94)90481-2). Here a direct quadratic-form proof
eliminates the even sites. On the remaining sites the Dirichlet path
inequality applies. The relative loss in the gap is quadratic in the
alternation, uniformly in the path length.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace ProjectionGeometry.SpinWave

private theorem sum_pairs (m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (2 * m), f i = ∑ j ∈ range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

private theorem eliminate_even (X Y : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m)
    {A B C : ℝ} (hp : 0 ≤ A * B) (hc : 0 < C)
    (hb : A ^ 2 + B ^ 2 + 2 * (A * B) * cos (π / (m + 1)) ≤ 4 * C ^ 2) :
    ∑ j ∈ range m, (A * (X j * Y j) + B * (Y j * X (j + 1))) ≤
      C * ((∑ j ∈ range (m + 1), X j ^ 2) + ∑ j ∈ range m, Y j ^ 2) := by
  let L (j : ℕ) := if j = 0 then 0 else B * Y (j - 1)
  let R (j : ℕ) := if j = m then 0 else A * Y j
  have hL (f : ℕ → ℝ → ℝ) (hf : f 0 0 = 0) :
      ∑ j ∈ range (m + 1), f j (L j) = ∑ j ∈ range m, f (j + 1) (B * Y j) := by
    rw [sum_range_succ']
    simp only [L, ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, hf, add_zero]
  have hR (f : ℕ → ℝ → ℝ) (hf : f m 0 = 0) :
      ∑ j ∈ range (m + 1), f j (R j) = ∑ j ∈ range m, f j (A * Y j) := by
    rw [sum_range_succ, show R m = 0 by simp [R], hf, add_zero]
    exact sum_congr rfl fun j hj ↦ by rw [show R j = A * Y j by simp [R, (mem_range.mp hj).ne]]
  have hLR : ∑ j ∈ range (m + 1), L j * R j =
      A * B * ∑ j ∈ range (m - 1), Y j * Y (j + 1) := by
    rw [hR (fun j r ↦ L j * r) (by simp)]
    conv_lhs => rw [← Nat.sub_add_cancel hm, sum_range_succ']
    rw [show L 0 = 0 by simp [L], zero_mul, add_zero, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [L, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    ring
  have hsq : ∑ j ∈ range (m + 1), (L j + R j) ^ 2 ≤ 4 * C ^ 2 * ∑ j ∈ range m, Y j ^ 2 := by
    simp only [add_sq, sum_add_distrib, show ∀ j, 2 * L j * R j = 2 * (L j * R j) by
      intro j; ring]
    rw [← mul_sum, hLR, hL (fun _ l ↦ l ^ 2) (by norm_num), hR (fun _ r ↦ r ^ 2) (by norm_num)]
    simp only [mul_pow, ← mul_sum]
    linarith only [mul_le_mul_of_nonneg_right hb (sum_nonneg
      (s := range m) (fun j _ ↦ sq_nonneg (Y j))),
      mul_le_mul_of_nonneg_left (path_mode_le_cos Y hm) hp]
  have hy := sum_nonneg (s := range (m + 1)) fun j _ ↦
    sq_nonneg (2 * C * X j - (L j + R j))
  simp only [sub_sq, mul_add (2 * (2 * C * _)) (L _) (R _), sum_add_distrib, sum_sub_distrib] at hy
  rw [hL (fun j l ↦ 2 * (2 * C * X j) * l) (by simp),
    hR (fun j r ↦ 2 * (2 * C * X j) * r) (by simp)] at hy
  have hm' (j : ℕ) : 2 * (2 * C * X (j + 1)) * (B * Y j) +
      2 * (2 * C * X j) * (A * Y j) =
      4 * C * (A * (X j * Y j) + B * (Y j * X (j + 1))) := by ring
  rw [← sum_add_distrib, sum_congr rfl (fun j _ ↦ hm' j), ← mul_sum] at hy
  simp only [mul_pow, ← mul_sum] at hy
  apply le_of_mul_le_mul_left _ (show 0 < 4 * C by positivity)
  linarith only [hy, hsq]

/-- The loss in the path gap for alternating overlaps of strength
`1+t` and `1-t` is at most `2t²` of the uniform path gap. -/
theorem alternating_path_le {k : ℕ} (hk : 2 ≤ k) (ho : Odd k) {t : ℝ} (ht : t ^ 2 ≤ 1)
    {c : ℕ → ℝ} (he : ∀ j, c (2 * j) = 1 + t) (hf : ∀ j, c (2 * j + 1) = 1 - t)
    (v : ℕ → ℝ) :
    ∑ i ∈ range (k - 1), c i * (v i * v (i + 1)) ≤
      (1 - (1 - 2 * t ^ 2) * (1 - cos (π / (k + 1)))) * ∑ i ∈ range k, v i ^ 2 := by
  obtain ⟨m, rfl⟩ := ho
  have hm : 1 ≤ m := by omega
  let q := cos (π / ((2 * m + 1 : ℕ) + 1 : ℝ))
  have hq : 1 / 2 ≤ q := by
    rw [← cos_pi_div_three]
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
    exact div_le_div_of_nonneg_left pi_pos.le (by norm_num)
      (by exact_mod_cast (by omega : 3 ≤ 2 * m + 1 + 1))
  have hu : q ≤ 1 := cos_le_one _
  have hcos : cos (π / (m + 1)) = 2 * q ^ 2 - 1 := by
    unfold q
    rw [← cos_two_mul]
    push_cast
    congr 1
    field_simp
    ring
  let C := 1 - (1 - 2 * t ^ 2) * (1 - q)
  have hc : 0 < C := by
    unfold C
    linarith only [hq, mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hu)]
  have hb : (1 + t) ^ 2 + (1 - t) ^ 2 + 2 * ((1 + t) * (1 - t)) * cos (π / (m + 1)) ≤
      4 * C ^ 2 := by
    rw [hcos]
    unfold C
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hu))
      (show 0 ≤ 3 * q - 1 by linarith), sq_nonneg (t ^ 2 * (1 - q))]
  have h := eliminate_even (fun j ↦ v (2 * j)) (fun j ↦ v (2 * j + 1)) hm (by linarith) hc hb
  rw [Nat.add_sub_cancel, sum_pairs, sum_range_succ, sum_pairs,
    sum_add_distrib (f := fun j ↦ v (2 * j) ^ 2), add_right_comm]
  simp only [he, hf]
  rw [sum_range_succ (fun j ↦ v (2 * j) ^ 2)] at h
  simpa only [Nat.mul_succ, q, C] using h

end ProjectionGeometry.SpinWave
