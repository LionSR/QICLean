/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.WindowMass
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
eigenvalue `μ` and to the squared norm `B` of the preceding projection. -/
def excess (m e μ B D : ℝ) : ℝ := D / m ^ 2 - e + μ * correction m e B

/-- An improvement `s` over the ordinary bound on the second moment is inherited
by the mass of the corresponding difference of projections. -/
theorem excess_lower {m μ e B s : ℝ} {u z : E}
    (hm : 1 ≤ m) (hlo : m * e - μ * B ≤ (⟪z, u⟫_ℂ).re)
    (hhi : ‖z‖ ^ 2 ≤ e + (m - 1) * μ * e - s) :
    s ≤ excess m e μ B (‖u‖ ^ 2) := by
  have hm0 : 0 < m := by linarith
  have h1 := mul_le_mul_of_nonneg_left hlo hm0.le
  have h2 := mul_le_mul_of_nonneg_left hhi (sq_nonneg m)
  unfold excess correction
  field_simp
  linarith only [h1, h2, square_le z u m]

private theorem penalty_bound {m F Y c e : ℝ}
    (hm : 1 ≤ m) (hF : 0 ≤ F) (hY : (4 * m - 2) * F ≤ Y)
    (h : ∀ a : ℝ, 0 < a → a ≤ 1 → c ≤ 2 * e + Y + (1 + a) * (Y + 2 * F) +
      (1 + 1 / a) * (4 * F)) :
    c ≤ 2 * e + penalty m * Y := by
  have hm0 : 0 < 4 * m - 2 := by linarith
  rw [penalty, min_mul_of_nonneg _ _ (by nlinarith : 0 ≤ Y), ← min_add_add_left]
  refine le_min ?_ ?_
  · linarith [h 1 one_pos le_rfl, mul_le_mul_of_nonneg_right hm hF]
  · have h1 := h (1 / 4) (by norm_num) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 hm0.le
    rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ hm0]
    linarith

private theorem difference_norm {m e μ B D : ℝ} {u v : E}
    (huv : ⟪u, v⟫_ℂ = 0) :
    ‖(((m + 2)⁻¹ : ℝ) : ℂ) • v - ((m⁻¹ : ℝ) : ℂ) • u‖ ^ 2 =
      2 * e + (excess m e μ B (‖u‖ ^ 2) + excess (m + 2) e μ D (‖v‖ ^ 2)) -
      μ * (correction m e B + correction (m + 2) e D) := by
  simp only [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, inner_smul_left, inner_smul_right, inner_eq_zero_symm.mpr huv, mul_zero,
    map_zero, excess]
  simp only [div_eq_mul_inv, inv_pow]
  ring

private theorem difference_estimate {m e μ B B' : ℝ} (hm : 1 ≤ m)
    (he : 0 ≤ e) (hμ : 0 ≤ μ) {u v z : E} (hB : B' = B + ‖u‖ ^ 2)
    (huv : ⟪u, v⟫_ℂ = 0) (hu : (⟪z, u⟫_ℂ).re ≤ μ * B' - m * e)
    (hv : (m + 2) * e - μ * B' ≤ (⟪z, v⟫_ℂ).re) :
    let r := (((m + 2)⁻¹ : ℝ) : ℂ) • v - ((m⁻¹ : ℝ) : ℂ) • u
    let Y := excess m e μ B (‖u‖ ^ 2) + excess (m + 2) e μ B' (‖v‖ ^ 2)
    ‖r - z‖ ^ 2 ≤ Y - 2 * e + ‖z‖ ^ 2 + 2 * μ * ‖u‖ ^ 2 / m := by
  intro r Y
  have hm0 : 0 < m := by linarith
  have hn : ‖r‖ ^ 2 = 2 * e + Y - μ * (correction m e B + correction (m + 2) e B') :=
    difference_norm huv
  have hv' : e - μ * B' / (m + 2) ≤ (m + 2)⁻¹ * (⟪z, v⟫_ℂ).re := by
    field_simp
    linarith
  have hu' : m⁻¹ * (⟪z, u⟫_ℂ).re ≤ μ * B' / m - e := by
    field_simp
    linarith
  rw [norm_sub_sq (𝕜 := ℂ), hn, inner_re_symm, RCLike.re_to_complex,
    show r = (((m + 2)⁻¹ : ℝ) : ℂ) • v - ((m⁻¹ : ℝ) : ℂ) • u from rfl, inner_sub_right,
    Complex.sub_re, inner_smul_right, inner_smul_right,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  unfold correction
  rw [hB] at hv' hu' ⊢
  simp only [div_eq_mul_inv] at hv' hu' ⊢
  linarith only [hv', hu', show 0 ≤ μ * m * e by positivity]

variable [FiniteDimensional ℂ E]

/-- **The boundary cross term.** The product of the two new bonds is controlled by
the sum of the two excesses. Taking two different Young inequalities gives the
smaller of the coefficients `9` and `9 (m+2)/(4m-2)`. -/
theorem boundary_cross {m e μ B D : ℝ} (hm : 1 ≤ m) (he : 0 ≤ e) (hμ : 0 ≤ μ)
    {L R : E →ₗ[ℂ] E}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hl : L ≤ 1) (hr : R ≤ 1) (hc : Commute L R)
    {u v x : E} (hB : D = B + ‖u‖ ^ 2) (huv : ⟪u, v⟫_ℂ = 0)
    (hu : (⟪(L + R) x, u⟫_ℂ).re ≤ μ * D - m * e)
    (hv : (m + 2) * e - μ * D ≤ (⟪(L + R) x, v⟫_ℂ).re)
    (ht : ‖(L + R) x‖ ^ 2 ≤ 2 * e + 2 * (⟪(L * R) x, x⟫_ℂ).re)
    (hY : (4 * m - 2) * (⟪(L * R) x, x⟫_ℂ).re ≤
      excess m e μ B (‖u‖ ^ 2) + excess (m + 2) e μ D (‖v‖ ^ 2)) :
    -(⟪(L + R) u, v⟫_ℂ).re ≤ conductance m * e + conductance m / 2 * penalty m *
      (excess m e μ B (‖u‖ ^ 2) + excess (m + 2) e μ D (‖v‖ ^ 2)) -
      μ * edgeCorrection m e B D (‖u‖ ^ 2) := by
  let p := (↑(m⁻¹) : ℂ) • u
  let q := (↑((m + 2)⁻¹) : ℂ) • v
  let Y := excess m e μ B (‖u‖ ^ 2) + excess (m + 2) e μ D (‖v‖ ^ 2)
  let F := (⟪(L * R) x, x⟫_ℂ).re
  have hF : 0 ≤ F :=
    (nonneg_iff_isPositive.mp (mul_nonneg_of_commute hL hR hc)).re_inner_nonneg_left x
  have hm0 : 0 < m := by linarith
  have h1 : ‖q - p‖ ^ 2 = 2 * e + Y - μ * (correction m e B + correction (m + 2) e D) :=
    difference_norm huv
  have h2 := difference_estimate hm he hμ hB huv hu hv
  have h3 : ‖q - p - (L + R) x‖ ^ 2 ≤ Y + 2 * F + 2 * μ * ‖u‖ ^ 2 / m :=
    h2.trans (by unfold F; linarith only [ht])
  have h4 : -4 * (⟪(L + R) p, q⟫_ℂ).re +
      μ * (correction m e B + correction (m + 2) e D - 4 * ‖u‖ ^ 2 / m) ≤
      2 * e + penalty m * Y := by
    refine penalty_bound hm hF hY fun a ha ha' ↦ ?_
    have h5 := neg_four_re_inner_add_le hL hR hl hr hc p q x ha
    have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + a by positivity)
    have h7 := mul_le_mul_of_nonneg_right ha' (show 0 ≤ μ * ‖u‖ ^ 2 / m by positivity)
    unfold F at h6 ⊢
    simp only [div_eq_mul_inv] at h5 h6 h7 ⊢
    linarith only [h5, h6, h7, h1]
  simp only [p, q, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul] at h4
  change _ ≤ conductance m * e + conductance m / 2 * penalty m * Y -
    μ * edgeCorrection m e B D (‖u‖ ^ 2)
  unfold edgeCorrection conductance
  field_simp at h4 ⊢
  linarith only [h4]

end ProjectionGeometry.SpinWave
