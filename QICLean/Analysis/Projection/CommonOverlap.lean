/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex overlaps in a common disk

If the overlaps of two unit vectors with a reference vector lie
in a common disk, control the whole complex difference of their
mutual overlap from one. The phase is retained.
-/

public section

open Complex
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {x y z : E} {s t δ : ℝ} {c : ℂ}

private theorem common_residual (hz : ‖z‖ = 1) (hx : ‖x‖ ≤ 1)
    (ht : 0 ≤ t) (h : ‖⟪z, x⟫_ℂ - 1‖ ≤ 1 - t) :
    ‖x - (t : ℂ) • z‖ ≤ √(1 - t ^ 2) := by
  have h1 := (re_le_norm (1 - ⟪z, x⟫_ℂ)).trans (by rwa [norm_sub_rev] : ‖1 - ⟪z, x⟫_ℂ‖ ≤ 1 - t)
  rw [sub_re, one_re] at h1
  apply Real.le_sqrt_of_sq_le
  rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm, inner_smul_left, conj_ofReal,
    RCLike.re_to_complex, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, norm_smul,
    hz, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  nlinarith [norm_nonneg x]

/-- If the complex overlaps with a fixed vector differ from one
by at most `1-s` and `1-t`, control the mutual overlap. Equality
is possible already for two real directions symmetric about `z`. -/
theorem norm_inner_sub_one_le_of_common (hz : ‖z‖ = 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : ‖⟪z, x⟫_ℂ - 1‖ ≤ 1 - s) (h' : ‖⟪z, y⟫_ℂ - 1‖ ≤ 1 - t) :
    ‖⟪x, y⟫_ℂ - 1‖ ≤ 1 - s * t + √(1 - s ^ 2) * √(1 - t ^ 2) := by
  have hs' := sub_nonneg.mp ((norm_nonneg _).trans h)
  have ht' := sub_nonneg.mp ((norm_nonneg _).trans h')
  have h1 := (norm_inner_le_norm (𝕜 := ℂ) (x - (s : ℂ) • z) (y - (t : ℂ) • z)).trans
    (mul_le_mul (common_residual hz hx hs h) (common_residual hz hy ht h')
      (norm_nonneg _) (Real.sqrt_nonneg _))
  have h2 : ‖⟪x, z⟫_ℂ - 1‖ ≤ 1 - s := by
    rw [← inner_conj_symm, ← map_one (starRingEnd ℂ), ← map_sub, norm_conj]
    exact h
  have h3 : ⟪x, y⟫_ℂ - 1 =
      ((s : ℂ) * (⟪z, y⟫_ℂ - 1) + t * (⟪x, z⟫_ℂ - 1) - ((1 - s) * (1 - t) : ℝ)) +
        ⟪x - (s : ℂ) • z, y - (t : ℂ) • z⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hz, conj_ofReal]
    push_cast
    ring
  rw [h3]
  refine (norm_add_le _ _).trans (add_le_add ?_ h1)
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, norm_real, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ht'))]
  linarith [mul_le_mul_of_nonneg_left h' hs, mul_le_mul_of_nonneg_left h2 ht]

/-- A common disk of centre `c` and radius `δ`. The bound
depends only on its distance from zero. -/
theorem norm_inner_sub_one_le_of_disk (hz : ‖z‖ = 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (h : ‖⟪z, x⟫_ℂ - c‖ ≤ δ) (h' : ‖⟪z, y⟫_ℂ - c‖ ≤ δ) :
    ‖⟪x, y⟫_ℂ - 1‖ ≤ 2 * (1 - (max 0 (‖c‖ - δ)) ^ 2) := by
  rcases le_or_gt ‖c‖ δ with hd | hd
  · rw [max_eq_left (sub_nonpos.mpr hd)]
    refine (norm_sub_le _ _).trans ?_
    have h1 := (norm_inner_le_norm (𝕜 := ℂ) x y).trans
      (mul_le_mul hx hy (norm_nonneg _) zero_le_one)
    rw [norm_one]
    linarith
  have hδ := (norm_nonneg _).trans h
  have hc₀ := hδ.trans_lt hd
  let u := c / (‖c‖ : ℂ)
  have hu : ‖u‖ = 1 := by simp [u, hc₀.ne']
  have hue : conj u * c = (‖c‖ : ℂ) := by
    rw [show conj u = conj c / (‖c‖ : ℂ) by simp [u], div_mul_eq_mul_div, conj_mul']
    rw [sq, mul_div_cancel_right₀ _ (by exact_mod_cast hc₀.ne')]
  have harg (v : E) (hv : ‖⟪z, v⟫_ℂ - c‖ ≤ δ) :
      ‖⟪u • z, v⟫_ℂ - 1‖ ≤ 1 - (‖c‖ - δ) := by
    rw [inner_smul_left]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (‖c‖ : ℂ) _).trans ?_
    have hp : ‖conj u * ⟪z, v⟫_ℂ - (‖c‖ : ℂ)‖ ≤ δ := by
      rw [← hue, ← mul_sub, norm_mul, norm_conj, hu, one_mul]
      exact hv
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hc)]
    linarith
  have hn : ‖u • z‖ = 1 := by rw [norm_smul, hu, hz, mul_one]
  have h0 := (sub_pos.mpr hd).le
  have h1 := norm_inner_sub_one_le_of_common hn hx hy h0 h0 (harg _ h) (harg _ h')
  have h2 : 0 ≤ 1 - (‖c‖ - δ) ^ 2 := by nlinarith
  rw [Real.mul_self_sqrt h2] at h1
  rw [max_eq_right h0]
  linarith
