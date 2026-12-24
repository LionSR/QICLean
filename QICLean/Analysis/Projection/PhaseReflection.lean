/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Two phase reflections between two lines

Let `u` and `v` be unit vectors with `|⟨u, v⟩| ≥ 1/2`. The operator `1 - b |v⟩⟨v|` with
`|1 - b| = 1` is unitary; it multiplies `v` by a phase and fixes the orthogonal complement of `v`.
The product of one such operator for `v` and one for `u` takes `u` to a multiple of `v`, without
error. This is one step of amplitude amplification with adapted phases.

With `t = |⟨u, v⟩|²` the choice is `b = 1/(2t) + i s`, `|b|² = 1/t`, and `a = 1/(1 - b t)`. The
condition `t ≥ 1/4` is the one for which such a `b` exists.

## Main definitions

* `phaseReflection` — the vector `x - b ⟨v, x⟩ v`.

## Main results

* `exists_phaseReflection_eq` — the two phase reflections.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The operator `1 - b |v⟩⟨v|` applied to `x`. -/
noncomputable def phaseReflection (b : ℂ) (v x : E) : E := x - (b * ⟪v, x⟫_ℂ) • v

theorem norm_phaseReflection_coeff_le {b : ℂ} (hb : ‖1 - b‖ = 1) : ‖b‖ ≤ 2 := by
  have h := norm_sub_le (1 : ℂ) (1 - b)
  rw [sub_sub_cancel, norm_one, hb] at h
  linarith

/-- The coefficients of the two phase reflections. -/
private theorem exists_coeff {t : ℝ} (ht : 1 / 4 ≤ t) :
    ∃ b : ℂ, ‖b‖ ^ 2 * t = 1 ∧ ‖1 - b‖ = 1 ∧ 1 - b * t ≠ 0 ∧ ‖1 - (1 - b * t)⁻¹‖ = 1 := by
  have ht0 : 0 < t := by linarith
  set s := √(1 / t - 1 / (4 * t ^ 2)) with hs
  have hs2 : s ^ 2 = 1 / t - 1 / (4 * t ^ 2) := Real.sq_sqrt (by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) ht0]
    nlinarith)
  let b : ℂ := ⟨1 / (2 * t), s⟩
  have hb : ‖b‖ ^ 2 = 1 / t := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    simp only [b, hs2]
    field_simp; ring
  have hb1 : ‖1 - b‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    simp only [b, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
      neg_sq, hs2]
    field_simp; ring
  have hbt : ‖1 - b * t‖ ^ 2 = t := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    simp only [b, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
      neg_sq, Complex.re_mul_ofReal, Complex.im_mul_ofReal, mul_pow, hs2]
    field_simp; ring
  have h0 : 1 - b * t ≠ 0 := by
    intro h; rw [h, norm_zero] at hbt; norm_num at hbt; linarith
  have hsq {r : ℝ} (hr : 0 ≤ r) (h : r ^ 2 = 1) : r = 1 := by nlinarith
  refine ⟨b, by rw [hb]; field_simp, hsq (norm_nonneg _) hb1, h0, hsq (norm_nonneg _) ?_⟩
  have e : 1 - (1 - b * t)⁻¹ = -(b * t) * (1 - b * t)⁻¹ := by
    have := mul_inv_cancel₀ h0
    linear_combination -this
  rw [e, norm_mul, norm_neg, norm_inv, mul_pow, inv_pow, hbt, norm_mul, mul_pow, hb,
    Complex.norm_real, Real.norm_of_nonneg ht0.le]
  field_simp

/-- **Two phase reflections take `u` to the line of `v`.** For unit vectors with overlap at least
`1/2` there are phases `1 - b`, `1 - a` such that a phase reflection for `v` followed by one for `u`
takes `u` to a unit multiple of `v`. -/
theorem exists_phaseReflection_eq {u v : E} (hu : ‖u‖ = 1)
    (h : 1 / 2 ≤ ‖⟪v, u⟫_ℂ‖) : ∃ a b μ : ℂ, ‖1 - a‖ = 1 ∧ ‖1 - b‖ = 1 ∧ ‖μ‖ = 1 ∧
      phaseReflection a u (phaseReflection b v u) = μ • v := by
  set c := ⟪v, u⟫_ℂ with hc
  obtain ⟨b, hb, hb1, h0, ha⟩ := exists_coeff (t := ‖c‖ ^ 2) (by nlinarith)
  refine ⟨(1 - b * (‖c‖ ^ 2 : ℝ))⁻¹, b, -(b * c), ha, hb1, ?_, ?_⟩
  · have : ‖b * c‖ ^ 2 = 1 := by rw [norm_mul, mul_pow, hb]
    rw [norm_neg]
    nlinarith [norm_nonneg (b * c)]
  · have huv : ⟪u, v⟫_ℂ = conj c := (inner_conj_symm u v).symm
    have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
    have hcc : c * conj c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.sq_norm]
    have e : ⟪u, u - (b * c) • v⟫_ℂ = 1 - b * (‖c‖ ^ 2 : ℝ) := by
      rw [inner_sub_right, inner_smul_right, huu, huv, mul_assoc, hcc]
    rw [phaseReflection, phaseReflection, ← hc, e, inv_mul_cancel₀ h0]
    module
