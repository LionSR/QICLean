/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.CenteredEstimate
public import QICLean.Analysis.Real.IntervalSineThreshold
import QICLean.Spectral.Gap.PositiveSquareGap
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Stability at the spin-wave threshold

On a low-energy vector, normalize the mean bond energy to one. If the local
gap falls short of the critical value by at most `η`, the strict remainder in
the weighted estimate controls a pair of consecutive projection increments.
All estimates are uniform in the length of the ring and the dimension of the
Hilbert space.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open Real LinearMap Finset

namespace ProjectionGeometry.SpinWave

theorem threshold_pos {k : ℕ} (hk : 2 ≤ k) : 0 < intervalGapThreshold k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  unfold intervalGapThreshold
  refine sub_pos.mpr ((cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)).trans_eq cos_zero)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pi_pos]

namespace CenteredEstimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {A : ℕ → E →ₗ[ℂ] E} {H : E →ₗ[ℂ] E} {l : ℕ} {x : E}
  {r : ℕ → ℝ} {μ : ℝ} (w : CenteredEstimate A H l x r 1 μ)

include w

private theorem mass_upper {t γ : ℝ} (hk : 2 ≤ r l) (ht : (r l + 1) * t = π / 2)
    (hγ : 7 / 4 * sin t ^ 2 ≤ γ) :
    mass A x (fun i ↦ weight t (r i)) l ≤ γ * ‖excited (A (l + 1)) x‖ ^ 2 := by
  have hn : 0 < r l + 1 := by linarith
  have ht0 : 0 < t := pos_of_mul_pos_right (by rw [ht]; positivity) hn.le
  have ht' : t ≤ 6 / 5 * sin t := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [ht, pi_lt_d2, sin_half_step_lower (by linarith : 3 ≤ r l + 1) ht]
  have htγ : t ^ 2 ≤ γ := by
    linarith only [pow_le_pow_left₀ ht0.le ht' 2, sq_nonneg (sin t), hγ]
  have he : (∑ i ∈ range (l + 1), (↑((fun _ : ℕ ↦ (1 : ℝ)) i) : ℂ) • shell A x i) =
      excited (A (l + 1)) x := by
    simp only [Complex.ofReal_one, one_smul, shell, sum_range_sub (fun i ↦ excited (A i) x),
      w.excited_zero, sub_zero]
  rw [← he, w.norm_trial_sq, mass, mass, Finset.mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [one_pow, one_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ htγ) (sq_nonneg _)
  have hr := w.length_ge i
  have hm := w.length_mono (Nat.le_of_lt_succ (mem_range.mp hi))
  refine pow_le_pow_left₀ (weight_pos (by linarith) (by linarith) ht).le ?_ _
  exact (div_le_iff₀ (by linarith)).mpr ((sin_le (by nlinarith)).trans_eq (mul_comm _ _))

/-- The total surplus is small if the global energy and the local shortfall
are both at most `η`. This form keeps the length dependence explicit. -/
theorem surplus_bound {k : ℕ} (hk : 2 ≤ k) (hl : r l = k)
    (hμ : 0 ≤ μ) (hx : H x = (μ : ℂ) • x) {η ε : ℝ} (hη : μ ≤ η)
    (hsmall : 8 * η ≤ intervalGapThreshold k)
    (herr : 65536 * η ≤ intervalGapThreshold k * ε ^ 2)
    (gap : ∀ y, (intervalGapThreshold k - η) * (⟪A (l + 1) y, y⟫_ℂ).re ≤
      (⟪A (l + 1) y, A (l + 1) y⟫_ℂ).re) :
    ∑ i ∈ range (l + 1), r i ^ 2 * surplus A x r 1 μ i ≤ k ^ 3 * ε ^ 2 / 256 := by
  have hp := nonneg_iff_isPositive.mp (w.nonneg le_rfl)
  have hq (y : E) (hy : y ∈ (ker (A (l + 1)))ᗮ) :
      (intervalGapThreshold k - η) * ‖y‖ ^ 2 ≤ (⟪A (l + 1) y, y⟫_ℂ).re := by
    rw [hp.isSymmetric]
    exact hp.forall_hasEigenvalue_iff_re_inner.mp
      (hp.forall_hasEigenvalue_of_quadraticForm_sq_ge gap) y hy
  have hk' : (2 : ℝ) ≤ r l := by rw [hl]; exact_mod_cast hk
  have hn : 0 < r l + 1 := by linarith
  let t := π / (2 * (r l + 1))
  have ht : (r l + 1) * t = π / 2 := by unfold t; field_simp
  have hg : intervalGapThreshold k = 2 * sin t ^ 2 := by
    unfold intervalGapThreshold
    rw [← hl, threshold_eq ht]
  have hμ' : (r l + 1) ^ 2 * μ ≤ 5 / 2 := by
    have h := mul_le_mul_of_nonneg_left (hη.trans (show η ≤ intervalGapThreshold k / 8 by linarith))
      (sq_nonneg (r l + 1))
    rw [hg] at h
    linarith only [h, threshold_bound hn ht]
  obtain ⟨hm, hb⟩ := w.trial_remainder hk' one_pos hμ hx ht (by linarith) hμ' hq
  rw [← hg] at hb
  have hg0 := threshold_pos hk
  have hU : mass A x (fun i ↦ weight t (r i)) l ≤ k := by
    have hγ : 7 / 4 * sin t ^ 2 ≤ intervalGapThreshold k - η := by linarith
    exact (w.mass_upper hk' ht hγ).trans ((w.terminal_le hq).trans_eq (by rw [mul_one, hl]))
  have h2 := mul_le_mul_of_nonneg_right
    (show intervalGapThreshold k + 2 * μ - (intervalGapThreshold k - η) ≤
      3 * η by linarith) hm.le
  have h3 := (hb.trans h2).trans (mul_le_mul_of_nonneg_left hU (by linarith))
  rw [hl, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h3
  rw [hl] at hk'
  have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ) + 1)
    (by linarith : (k : ℝ) + 1 ≤ 3 / 2 * k) 2
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ η * k by
    have : 0 ≤ η := by linarith
    positivity)
  have h6 := mul_le_mul_of_nonneg_left (show 62208 * η ≤ intervalGapThreshold k * ε ^ 2 by linarith)
    (show 0 ≤ (k : ℝ) ^ 3 by positivity)
  apply le_of_mul_le_mul_left _ hg0
  linarith only [h3, h5, h6]

omit w [FiniteDimensional ℂ E] in
/-- A pair of consecutive lengths in the outer quarter of the interval.
The predecessor is omitted for the single length at `k = 2`. -/
theorem good_pair {b k : ℕ} (hb : b = 1 ∨ b = 2) (hk : 2 ≤ k) (hl : k = b + 2 * l)
    {Y : ℕ → ℝ} (hY : ∀ i ≤ l, 0 ≤ Y i) {ε : ℝ}
    (hs : ∑ i ∈ range (l + 1), ((b + 2 * i : ℕ) : ℝ) ^ 2 * Y i ≤ k ^ 3 * ε ^ 2 / 256) :
    ∃ i ≤ l, 3 * k ≤ 4 * (b + 2 * i) ∧ ∀ j ≤ i, i ≤ j + 1 → Y j ≤ ε ^ 2 := by
  let Z (i : ℕ) := ((b + 2 * i : ℕ) : ℝ) ^ 2 * Y i
  let V (i : ℕ) := if i = 0 then (0 : ℝ) else Z (i - 1)
  let T := Icc (l - k / 8) l
  have hZ (i : ℕ) (hi : i ≤ l) : 0 ≤ Z i := mul_nonneg (sq_nonneg _) (hY i hi)
  have hV (i : ℕ) (hi : i ≤ l) : 0 ≤ V i := by
    unfold V
    split
    · exact le_rfl
    exact hZ _ (by omega)
  have hsub : T ⊆ range (l + 1) := by
    intro i hi
    have := mem_Icc.mp hi
    exact mem_range.mpr (by omega)
  have hcard : k ≤ 8 * (#T : ℝ) := by
    norm_cast
    rw [Nat.card_Icc]
    omega
  have hsum : (∑ i ∈ T, (Z i + V i)) ≤ ∑ _i ∈ T, (k : ℝ) ^ 2 * ε ^ 2 / 16 := by
    have hu : ∑ i ∈ range (l + 1), V i ≤ ∑ i ∈ range (l + 1), Z i := by
      rw [sum_range_succ' V, sum_range_succ Z]
      simp only [V, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true]
      exact add_le_add le_rfl (hZ l le_rfl)
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ ↦
      add_nonneg (hZ i (Nat.le_of_lt_succ (mem_range.mp hi)))
        (hV i (Nat.le_of_lt_succ (mem_range.mp hi))))).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    change ∑ i ∈ range (l + 1), Z i ≤ _ at hs
    linarith only [hu, hs, mul_le_mul_of_nonneg_right hcard
      (show 0 ≤ (k : ℝ) ^ 2 * ε ^ 2 by positivity)]
  obtain ⟨i, hi, h⟩ := exists_le_of_sum_le
    (show T.Nonempty from ⟨l, mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩⟩) hsum
  obtain ⟨hil, hiu⟩ := mem_Icc.mp hi
  refine ⟨i, hiu, by omega, fun j hj hji ↦ ?_⟩
  have hz : Z j ≤ Z i + V i := by
    rcases hj.eq_or_lt with rfl | hj'
    · exact le_add_of_nonneg_right (hV _ hiu)
    rw [show V i = Z j by simp [V, show i ≠ 0 by omega, show i - 1 = j by omega]]
    exact le_add_of_nonneg_left (hZ _ hiu)
  have hm : k / 4 ≤ ((b + 2 * j : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    exact_mod_cast (by omega : k ≤ (b + 2 * j) * 4)
  apply le_of_mul_le_mul_left _ (show 0 < ((b + 2 * j : ℕ) : ℝ) ^ 2 by
    exact pow_pos (by have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
                      linarith) 2)
  exact (hz.trans h).trans (by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 2)
      (sq_nonneg ε)])

theorem shell_error (hx : H x = (μ : ℂ) • x) {ε : ℝ} (hε : 0 ≤ ε) (i : ℕ) (hi : i ≤ l)
    (hY : surplus A x r 1 μ i ≤ ε ^ 2) :
    ‖shell A x i - (r i : ℂ) • A (i + 1) x‖ ≤ r i * ε := by
  have hr : 0 < r i := lt_of_lt_of_le zero_lt_one (w.length_ge i)
  have hlo := w.shell_lower hi hx
  rw [w.mean i hi] at hlo
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), inner_smul_left, Complex.conj_ofReal,
    RCLike.re_to_complex, Complex.re_ofReal_mul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  unfold surplus excess correction at hY
  field_simp at hY
  linarith only [mul_le_mul_of_nonneg_left hlo hr.le, hY,
    mul_le_mul_of_nonneg_left (w.second i hi) (sq_nonneg (r i))]

end CenteredEstimate
end ProjectionGeometry.SpinWave
