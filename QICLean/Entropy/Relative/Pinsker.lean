/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.EffectRelativeEntropy
public import QICLean.Analysis.Norm.SchattenNorm
import QICLean.Analysis.TraceNorm.TraceDistance
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.TraceNorm.JordanSupport

/-!
# Pinsker's inequality

For density matrices with `ker σ ⊆ ker ρ`, `D(ρ‖σ) ≥ ½ ‖ρ - σ‖₁²`. The support projection `P` of
`(ρ - σ)⁺` satisfies `tr ρP - tr σP = ½ ‖ρ - σ‖₁`, so the bound by one effect operator reduces it
to the inequality `2 (a - b)² ≤ a ln (a/b) + (1 - a) ln ((1 - a)/(1 - b))` for two outcomes.

## Main results

* `two_mul_sub_sq_le_binaryRelativeEntropy`: Pinsker's inequality for two outcomes.
* `Matrix.half_mul_traceNorm_sub_sq_le_quantumRelativeEntropy`: Pinsker's inequality.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Real

private theorem convexOn_neg_binEntropy_sub :
    ConvexOn ℝ (Set.Icc 0 1) fun x : ℝ ↦ -binEntropy x - 2 * x ^ 2 := by
  have hd1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ -binEntropy x - 2 * x ^ 2)
      (-(log (1 - x) - log x) - 4 * x) x := fun x hx ↦
    ((hasDerivAt_binEntropy hx.1.ne' hx.2.ne).neg.sub
      ((hasDerivAt_pow 2 x).const_mul 2)).congr_deriv (by push_cast; ring)
  have hd2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ -(log (1 - x) - log x) - 4 * x)
      ((1 - x)⁻¹ + x⁻¹ - 4) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ log (1 - x)) (-1 / (1 - x)) x :=
      ((hasDerivAt_id x).const_sub 1).log (sub_ne_zero.mpr hx.2.ne')
    exact (((h1.sub (hasDerivAt_log hx.1.ne')).neg).sub
      ((hasDerivAt_id x).const_mul 4)).congr_deriv (by ring)
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (f' := fun x ↦ -(log (1 - x) - log x) - 4 * x) (f'' := fun x ↦ (1 - x)⁻¹ + x⁻¹ - 4)
    (by fun_prop) ?_ ?_ ?_ <;> rw [interior_Icc]
  · exact fun x hx ↦ (hd1 x hx).hasDerivWithinAt
  · exact fun x hx ↦ (hd2 x hx).hasDerivWithinAt
  · intro x hx
    have h0 : 0 < x := hx.1
    have h1 : 0 < 1 - x := sub_pos.mpr hx.2
    have h : (1 - x)⁻¹ + x⁻¹ - 4 = (1 - 2 * x) ^ 2 / ((1 - x) * x) := by field_simp; ring
    rw [h]
    positivity

/-- **Pinsker's inequality for two outcomes.** For probabilities `a, b` such that `b = 0` forces
`a = 0` and `b = 1` forces `a = 1`, `2 (a - b)²` is at most the binary relative entropy. -/
theorem two_mul_sub_sq_le_binaryRelativeEntropy {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (h0 : b = 0 → a = 0) (h1 : b = 1 → a = 1) :
    2 * (a - b) ^ 2 ≤ binaryRelativeEntropy a b := by
  rcases hb.1.eq_or_lt with hb0 | hb0
  · obtain rfl := hb0.symm; simp [h0 rfl, binaryRelativeEntropy]
  rcases hb.2.eq_or_lt with hb1 | hb1
  · subst hb1; simp [h1 rfl, binaryRelativeEntropy]
  have hd : HasDerivAt (fun x : ℝ ↦ -binEntropy x - 2 * x ^ 2)
      (-(log (1 - b) - log b) - 4 * b) b :=
    ((hasDerivAt_binEntropy hb0.ne' hb1.ne).neg.sub
      ((hasDerivAt_pow 2 b).const_mul 2)).congr_deriv (by push_cast; ring)
  have htan : (-binEntropy b - 2 * b ^ 2) + (-(log (1 - b) - log b) - 4 * b) * (a - b) ≤
      -binEntropy a - 2 * a ^ 2 := by
    rcases lt_trichotomy a b with hab | rfl | hab
    · have h := convexOn_neg_binEntropy_sub.slope_le_of_hasDerivAt ha hb hab hd
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hab)] at h
      linarith
    · simp
    · have h := convexOn_neg_binEntropy_sub.le_slope_of_hasDerivAt hb ha hab hd
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hab)] at h
      linarith
  have hlog : ∀ x y : ℝ, y ≠ 0 → x * log (x / y) = x * log x - x * log y := fun x y hy ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [log_div hx hy, mul_sub]
  rw [binaryRelativeEntropy, hlog _ _ hb0.ne', hlog _ _ (sub_ne_zero.mpr hb1.ne')]
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub] at htan
  simp only [negMulLog] at htan
  nlinarith [htan]

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Pinsker's inequality.** For density matrices `ρ, σ` with `ker σ ⊆ ker ρ`, the domain on
which the relative entropy is finite, `½ ‖ρ - σ‖₁² ≤ D(ρ‖σ)`. -/
theorem half_mul_traceNorm_sub_sq_le_quantumRelativeEntropy {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (hsupp : ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) :
    1 / 2 * traceNorm (ρ - σ) ^ 2 ≤ quantumRelativeEntropy ρ σ := by
  have hX := hρ.isHermitian.sub hσ.isHermitian
  set P := hX.posPartSupportProj with hPdef
  have hP : P.PosSemidef := hX.posPartSupportProj_posSemidef
  have hP1 : (1 - P).PosSemidef := Matrix.le_iff.mp hX.posPartSupportProj_le_one
  have hdiff : (ρ * P).trace.re - (σ * P).trace.re = traceNorm (ρ - σ) / 2 := by
    rw [← traceDistance_eq_traceNorm, ← (re_trace_posPart_eq_traceDistance hρ.isHermitian
      hσ.isHermitian (hρ1.trans hσ1.symm)).1, ← hX.posPartSupportProj_mul_self,
      Matrix.mul_sub, trace_sub, Complex.sub_re, Matrix.trace_mul_comm ρ,
      Matrix.trace_mul_comm σ]
  have hmem : ∀ {τ : Matrix n n ℂ}, τ.PosSemidef → τ.trace = 1 →
      (τ * P).trace.re ∈ Set.Icc (0 : ℝ) 1 := fun {τ} hτ hτ1 ↦ by
    refine ⟨hτ.re_trace_mul_nonneg hP, ?_⟩
    have h := hτ.re_trace_mul_nonneg hP1
    rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, hτ1, Complex.one_re] at h
    linarith
  -- An effect without weight in `σ` has no weight in `ρ`.
  have hzero : ∀ {Q : Matrix n n ℂ}, Q.PosSemidef → (σ * Q).trace.re = 0 →
      (ρ * Q).trace.re = 0 := fun {Q} hQ h ↦ by
    have hσQ : σ * Q = 0 := hσ.mul_eq_zero_of_trace_mul_eq_zero hQ
      (Complex.ext h (by simpa using (Complex.nonneg_iff.mp (hσ.trace_mul_nonneg hQ)).2.symm))
    have hρQ : ρ * Q = 0 := by
      ext i j
      exact congrFun (hsupp (fun k ↦ Q k j) (funext fun k ↦ congrFun (congrFun hσQ k) j)) i
    simp [hρQ]
  have hcompl : ∀ {τ : Matrix n n ℂ}, τ.trace = 1 →
      (τ * (1 - P)).trace.re = 1 - (τ * P).trace.re := fun {τ} hτ1 ↦ by
    rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, hτ1, Complex.one_re]
  have hbin := two_mul_sub_sq_le_binaryRelativeEntropy (hmem hρ hρ1) (hmem hσ hσ1) (hzero hP)
    fun h ↦ by
      have := hzero hP1 (by rw [hcompl hσ1, h, sub_self])
      rw [hcompl hρ1] at this
      linarith
  rw [hdiff] at hbin
  calc 1 / 2 * traceNorm (ρ - σ) ^ 2 = 2 * (traceNorm (ρ - σ) / 2) ^ 2 := by ring
    _ ≤ _ := hbin.trans
      (binaryRelativeEntropy_le_quantumRelativeEntropy hP hP1 hρ hρ1 hσ hσ1 hsupp)

end Matrix
