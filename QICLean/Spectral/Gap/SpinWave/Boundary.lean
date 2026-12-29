/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.NestedWindows
public import QICLean.Analysis.Real.SpinWaveWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two new boundary bonds of a centered window

The estimate on the square of each partial Hamiltonian retains the contribution
of a pair of distant bonds. This controls simultaneous occupation of the next
two boundary bonds, which could otherwise double the cost of a change in weight.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open LinearMap

namespace ProjectionGeometry.SpinWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The squared norm `D` of one difference of projections, normalized by the square of
the number of bonds, less the reference energy `e`, with an error proportional to the
eigenvalue `μ` and to the squared norm `B` of the projection. -/
def excess (m e μ B D : ℝ) : ℝ := D / m ^ 2 - e + 4 * μ * B / m

private theorem square_le (z u : E) (a : ℝ) :
    2 * a * (⟪z, u⟫_ℂ).re ≤ ‖u‖ ^ 2 + a ^ 2 * ‖z‖ ^ 2 := by
  have h := sq_nonneg ‖(a : ℂ) • z - u‖
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
    Complex.re_ofReal_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith

/-- An improvement `s` over the ordinary bound on the second moment is inherited
by the mass of the corresponding difference of projections. -/
theorem excess_lower {m μ e B B₀ s : ℝ} {u z : E}
    (hm : 1 ≤ m) (hμ : 0 ≤ μ) (hsmall : m * μ ≤ 1) (he : 0 ≤ e) (hs : 0 ≤ s)
    (hB₀ : 0 ≤ B₀) (hB : B = B₀ + ‖u‖ ^ 2)
    (hlo : m * e - μ * B₀ ≤ (⟪z, u⟫_ℂ).re)
    (hhi : ‖z‖ ^ 2 ≤ e + (m - 1) * μ * e - s) :
    s ≤ excess m e μ B (‖u‖ ^ 2) := by
  have hm0 : 0 < m := by linarith
  have hz : ‖z‖ ^ 2 ≤ 2 * e := by nlinarith [mul_le_mul_of_nonneg_right hsmall he]
  have hm2 : m ^ 2 * e ≤ 2 * B := by
    have h1 := mul_le_mul_of_nonneg_left hlo hm0.le
    have h2 := mul_le_mul_of_nonneg_left hz (sq_nonneg (m / 2))
    have h3 := mul_le_mul_of_nonneg_right hsmall hB₀
    linarith [square_le z u (m / 2)]
  have h3 := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ m * μ by positivity)
  have h4 := mul_le_mul_of_nonneg_left hlo hm0.le
  have h5 := mul_le_mul_of_nonneg_left hhi (sq_nonneg m)
  have h6 := mul_le_mul_of_nonneg_left (show B₀ ≤ B by linarith [sq_nonneg ‖u‖])
    (show 0 ≤ m * μ by positivity)
  unfold excess
  field_simp
  linarith only [h3, h4, h5, h6, square_le z u m,
    show 0 ≤ m ^ 2 * μ * e by positivity]

private theorem penalty_bound {m F Y c e : ℝ}
    (hm : 1 ≤ m) (hF : 0 ≤ F) (hY : (4 * m - 2) * F ≤ Y)
    (h : ∀ a : ℝ, 0 < a → c ≤ 2 * e + Y + (1 + a) * (Y + 2 * F) +
      (1 + 1 / a) * (4 * F)) :
    c ≤ 2 * e + penalty m * Y := by
  have hm0 : 0 < 4 * m - 2 := by linarith
  rw [penalty, min_mul_of_nonneg _ _ (by nlinarith : 0 ≤ Y), ← min_add_add_left]
  refine le_min ?_ ?_
  · linarith [h 1 one_pos, mul_le_mul_of_nonneg_right hm hF]
  · have h1 := h (1 / 4) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 hm0.le
    rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ hm0]
    linarith

private theorem difference_norm {m e μ B D : ℝ} {u v : E}
    (huv : ⟪u, v⟫_ℂ = 0) :
    ‖(((m + 2)⁻¹ : ℝ) : ℂ) • v - ((m⁻¹ : ℝ) : ℂ) • u‖ ^ 2 =
      2 * e + (excess m e μ B (‖u‖ ^ 2) + excess (m + 2) e μ D (‖v‖ ^ 2)) -
      4 * μ * B / m - 4 * μ * D / (m + 2) := by
  simp only [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, inner_smul_left, inner_smul_right, inner_eq_zero_symm.mpr huv, mul_zero,
    map_zero, excess]
  simp only [div_eq_mul_inv, inv_pow]
  ring

private theorem difference_estimate {m e μ B D : ℝ} (hm : 1 ≤ m)
    (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hBD : B ≤ D) {u v z : E}
    (huv : ⟪u, v⟫_ℂ = 0) (hu : (⟪z, u⟫_ℂ).re ≤ μ * B - m * e)
    (hv : (m + 2) * e - μ * B ≤ (⟪z, v⟫_ℂ).re) :
    let r := (((m + 2)⁻¹ : ℝ) : ℂ) • v - ((m⁻¹ : ℝ) : ℂ) • u
    let Y := excess m e μ B (‖u‖ ^ 2) + excess (m + 2) e μ D (‖v‖ ^ 2)
    ‖r‖ ^ 2 ≤ 2 * e + Y ∧ ‖r - z‖ ^ 2 ≤ Y - 2 * e + ‖z‖ ^ 2 := by
  intro r Y
  have hm0 : 0 < m := by linarith
  have hD : 0 ≤ D := hB.trans hBD
  have hn : ‖r‖ ^ 2 = 2 * e + Y - 4 * μ * B / m - 4 * μ * D / (m + 2) :=
    difference_norm huv
  refine ⟨by rw [hn]; exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity)),
    ?_⟩
  have hv' : e - μ * D / (m + 2) ≤ (m + 2)⁻¹ * (⟪z, v⟫_ℂ).re := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left hBD hμ]
  have hu' : m⁻¹ * (⟪z, u⟫_ℂ).re ≤ μ * B / m - e := by
    field_simp
    linarith
  have ha : 0 ≤ μ * B / m := by positivity
  have hb : 0 ≤ μ * D / (m + 2) := by positivity
  rw [norm_sub_sq (𝕜 := ℂ), hn, inner_re_symm, RCLike.re_to_complex,
    show r = (((m + 2)⁻¹ : ℝ) : ℂ) • v - ((m⁻¹ : ℝ) : ℂ) • u from rfl, inner_sub_right,
    Complex.sub_re, inner_smul_right, inner_smul_right,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  simp only [div_eq_mul_inv] at hv' hu' ha hb ⊢
  linarith only [hv', hu', ha, hb]


variable [FiniteDimensional ℂ E]

/-- **The boundary cross term.** The product of the two new bonds is controlled by
the sum of the two excesses. Taking two different Young inequalities gives the
smaller of the coefficients `9` and `9 (m+2)/(4m-2)`. -/
theorem boundary_cross {m e μ B D : ℝ} (hm : 1 ≤ m) (hμ : 0 ≤ μ)
    (hB : 0 ≤ B) (hBD : B ≤ D) {L R : E →ₗ[ℂ] E}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hl : L ≤ 1) (hr : R ≤ 1) (hc : Commute L R)
    {u v x : E} (huv : ⟪u, v⟫_ℂ = 0)
    (hu : (⟪(L + R) x, u⟫_ℂ).re ≤ μ * B - m * e)
    (hv : (m + 2) * e - μ * B ≤ (⟪(L + R) x, v⟫_ℂ).re)
    (ht : ‖(L + R) x‖ ^ 2 ≤ 2 * e + 2 * (⟪(L * R) x, x⟫_ℂ).re)
    (hY : (4 * m - 2) * (⟪(L * R) x, x⟫_ℂ).re ≤
      excess m e μ B (‖u‖ ^ 2) + excess (m + 2) e μ D (‖v‖ ^ 2)) :
    -(⟪(L + R) u, v⟫_ℂ).re ≤ conductance m * e + conductance m / 2 * penalty m *
      (excess m e μ B (‖u‖ ^ 2) + excess (m + 2) e μ D (‖v‖ ^ 2)) := by
  let p := (↑(m⁻¹) : ℂ) • u
  let q := (↑((m + 2)⁻¹) : ℂ) • v
  let Y := excess m e μ B (‖u‖ ^ 2) + excess (m + 2) e μ D (‖v‖ ^ 2)
  let F := (⟪(L * R) x, x⟫_ℂ).re
  have hF : 0 ≤ F :=
    (nonneg_iff_isPositive.mp (mul_nonneg_of_commute hL hR hc)).re_inner_nonneg_left x
  obtain ⟨h1, h2⟩ := difference_estimate hm hμ hB hBD huv hu hv
  have h3 : ‖q - p - (L + R) x‖ ^ 2 ≤ Y + 2 * F :=
    h2.trans (by change Y - 2 * e + _ ≤ _; unfold F; linarith only [ht])
  have h4 : -4 * (⟪(L + R) p, q⟫_ℂ).re ≤ 2 * e + penalty m * Y := by
    refine penalty_bound hm hF hY fun a ha ↦ ?_
    exact (neg_four_re_inner_add_le hL hR hl hr hc p q x ha).trans
      (add_le_add_left (add_le_add h1 (mul_le_mul_of_nonneg_left h3 (by positivity))) _)
  have hm0 : 0 < m := by linarith
  simp only [p, q, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul] at h4
  field_simp at h4
  change _ ≤ conductance m * e + conductance m / 2 * penalty m * Y
  unfold conductance
  linarith only [h4]

end ProjectionGeometry.SpinWave
