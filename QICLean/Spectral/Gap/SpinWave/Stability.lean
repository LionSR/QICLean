/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Spectral.Gap.SpinWave.CenteredEstimate
import QICLean.Spectral.Gap.PositiveSquareGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Stability at the spin-wave threshold

On a low-energy vector, normalize the mean bond energy to one. If the local
gap falls short of the critical value by at most `η`, the strict remainder in
the weighted estimate bounds the squared error in every projection increment.
All estimates are uniform in the length of the ring and the dimension of the
Hilbert space.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open Real LinearMap Finset

namespace ProjectionGeometry.SpinWave

/-- Local critical gap for a window of `k` bonds. -/
def threshold (k : ℕ) : ℝ := 1 - cos (π / (k + 1))

theorem threshold_pos {k : ℕ} (hk : 2 ≤ k) : 0 < threshold k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  unfold threshold
  refine sub_pos.mpr ((cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)).trans_eq cos_zero)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pi_pos]

namespace CenteredEstimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {A : ℕ → E →ₗ[ℂ] E} {H : E →ₗ[ℂ] E} {l : ℕ} {x : E}
  {r : ℕ → ℝ} {μ : ℝ} (w : CenteredEstimate A H l x r 1 μ)

include w

private theorem mass_upper {t : ℝ} (ht : (r l + 1) * t = π / 2) :
    mass A x (fun i ↦ weight t (r i)) l ≤ ‖excited (A (l + 1)) x‖ ^ 2 := by
  have he : (∑ i ∈ range (l + 1), (↑((fun _ : ℕ ↦ (1 : ℝ)) i) : ℂ) • shell A x i) =
      excited (A (l + 1)) x := by
    simp only [Complex.ofReal_one, one_smul, shell, sum_range_sub (fun i ↦ excited (A i) x),
      w.excited_zero, sub_zero]
  rw [← he, w.norm_trial_sq]
  refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hr := w.length_ge i
  have hm := w.length_mono (Nat.le_of_lt_succ (mem_range.mp hi))
  refine pow_le_pow_left₀ (weight_pos (by linarith) (by linarith) ht).le ?_ _
  exact (div_le_one (by linarith)).mpr ((sin_le_one _).trans hr)

/-- The total surplus is small if the global energy and the local shortfall
are both at most `η`. This form keeps the length dependence explicit. -/
theorem surplus_bound {k : ℕ} (hk : 2 ≤ k) (hl : r l = k)
    (hμ : 0 ≤ μ) (hx : H x = (μ : ℂ) • x) {η ε : ℝ} (hη : μ ≤ η)
    (hsmall : 8 * η ≤ threshold k)
    (herr : 6 * k * (k + 1 : ℝ) ^ 4 * η ≤ threshold k ^ 2 * ε ^ 2)
    (gap : ∀ y, (threshold k - η) * (⟪A (l + 1) y, y⟫_ℂ).re ≤
      (⟪A (l + 1) y, A (l + 1) y⟫_ℂ).re) (i : ℕ) (hi : i ≤ l) :
    surplus A x r 1 μ i ≤ ε ^ 2 := by
  have hp := nonneg_iff_isPositive.mp (w.nonneg le_rfl)
  have hq (y : E) (hy : y ∈ (ker (A (l + 1)))ᗮ) :
      (threshold k - η) * ‖y‖ ^ 2 ≤ (⟪A (l + 1) y, y⟫_ℂ).re := by
    rw [hp.isSymmetric]
    exact hp.forall_hasEigenvalue_iff_re_inner.mp
      (hp.forall_hasEigenvalue_of_quadraticForm_sq_ge gap) y hy
  have hk' : (2 : ℝ) ≤ r l := by rw [hl]; exact_mod_cast hk
  have hn : 0 < r l + 1 := by linarith
  let t := π / (2 * (r l + 1))
  have ht : (r l + 1) * t = π / 2 := by unfold t; field_simp
  have hg : threshold k = 2 * sin t ^ 2 := by unfold threshold; rw [← hl, threshold_eq ht]
  have hμ' : (r l + 1) ^ 2 * μ ≤ 5 / 2 := by
    have h := mul_le_mul_of_nonneg_left (hη.trans (show η ≤ threshold k / 8 by linarith))
      (sq_nonneg (r l + 1))
    rw [hg] at h
    linarith only [h, threshold_bound hn ht]
  obtain ⟨hm, hb⟩ := w.trial_remainder hk' one_pos hμ hx ht (by linarith) hμ' hq
  rw [← hg] at hb
  have hY := single_le_sum (f := surplus A x r 1 μ)
    (s := range (l + 1)) (fun j hj ↦
      let hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      (sub_nonneg.mpr (w.second j hj')).trans (w.surplus_le_of_square hx j hj'))
    (mem_range.mpr (Nat.lt_succ_of_le hi))
  have hg0 := threshold_pos hk
  have hU : threshold k * mass A x (fun i ↦ weight t (r i)) l ≤ 2 * k := by
    have hle := mul_le_mul_of_nonneg_left (w.mass_upper ht) (show 0 ≤ threshold k by positivity)
    linarith only [hle, w.terminal_le hq, hl, mul_le_mul_of_nonneg_right
      (show 2 * η ≤ threshold k by linarith) (sq_nonneg ‖excited (A (l + 1)) x‖)]
  have h1 := (mul_le_mul_of_nonneg_left hY (show 0 ≤ threshold k / (r l + 1) ^ 4 by
    positivity)).trans hb
  have h2 := mul_le_mul_of_nonneg_right (show threshold k + 2 * μ - (threshold k - η) ≤
    3 * η by linarith) hm.le
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hg0.le
  have h4 := mul_le_mul_of_nonneg_left hU (show 0 ≤ 3 * η by linarith)
  rw [hl] at h3
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h3
  apply le_of_mul_le_mul_left _ (pow_pos hg0 2)
  linarith only [h3, mul_le_mul_of_nonneg_left h4 (show 0 ≤ (k + 1 : ℝ) ^ 4 by positivity), herr]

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
