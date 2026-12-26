/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Normed
import QICLean.Analysis.Exponential.TraceExponentialPerturbation

/-!
# Exponentials with nonnegative entries

If the entries of a complex matrix `M` off the diagonal are real and nonnegative and the diagonal
entries are real, then all entries of `e^M` are nonnegative. Consequently, if `|Aᵢⱼ| ≤ Bᵢⱼ`, then
`|Tr A e^M| ≤ Tr B e^M`.

## Main results

* `Matrix.exp_apply_nonneg`
* `Matrix.norm_trace_mul_le`
-/

@[expose] public section

open scoped ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem exp_apply_nonneg_of_nonneg {M : Matrix n n ℂ} (hM : ∀ i j, 0 ≤ M i j) (i j : n) :
    0 ≤ NormedSpace.exp M i j := by
  have hpow : ∀ (k : ℕ) (i j : n), 0 ≤ (M ^ k) i j := fun k ↦ by
    induction k with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (hM l j)
  open scoped Matrix.Norms.Operator in
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M
  have hij := Pi.hasSum.mp (Pi.hasSum.mp hs i) j
  refine hij.nonneg fun k ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  refine mul_nonneg ?_ (hpow k i j)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.zero_le_real]
  positivity

/-- If the entries of `M` off the diagonal are nonnegative and its diagonal entries are real, then
the entries of `e^M` are nonnegative. -/
theorem exp_apply_nonneg {M : Matrix n n ℂ} (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hdiag : ∀ i, (M i i).im = 0) (i j : n) : 0 ≤ NormedSpace.exp M i j := by
  -- a multiple of the identity makes the diagonal nonnegative
  set c : ℝ := ∑ k, |(M k k).re| with hc
  have h := exp_apply_nonneg_of_nonneg (M := M + c • 1) (fun a b ↦ ?_) i j
  · rw [exp_add_smul_one, Matrix.smul_apply, Complex.real_smul] at h
    have h' := mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (Real.exp_pos c).le)) h
    rwa [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.exp_pos c).ne',
      Complex.ofReal_one, one_mul] at h'
  · by_cases hab : a = b
    · subst hab
      have h1 : |(M a a).re| ≤ c :=
        Finset.single_le_sum (f := fun k ↦ |(M k k).re|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ a)
      rw [Complex.nonneg_iff]
      constructor
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Complex.add_re,
          Complex.real_smul, mul_one, Complex.ofReal_re]
        linarith [neg_abs_le (M a a).re]
      · simp [hdiag a]
    · simpa [Matrix.one_apply_ne hab] using hoff a b hab

omit [DecidableEq n] in
/-- If `|Aᵢⱼ| ≤ Bᵢⱼ` for all entries, then `|Tr A E| ≤ Tr B E` for every matrix `E` with
nonnegative entries. -/
theorem norm_trace_mul_le {A B E : Matrix n n ℂ} (hAB : ∀ i j, (‖A i j‖ : ℂ) ≤ B i j)
    (hE : ∀ i j, 0 ≤ E i j) : (‖(A * E).trace‖ : ℂ) ≤ (B * E).trace := by
  have hEn : ∀ i j, E i j = (‖E i j‖ : ℂ) := fun i j ↦
    (Complex.norm_of_nonneg' (hE i j)).symm
  have h1 : ‖(A * E).trace‖ ≤ ∑ i, ∑ j, ‖A i j‖ * ‖E j i‖ := by
    rw [trace]
    refine norm_sum_le_of_le _ fun i _ ↦ ?_
    rw [diag_apply, Matrix.mul_apply]
    exact norm_sum_le_of_le _ fun j _ ↦ (norm_mul _ _).le
  refine (Complex.real_le_real.mpr h1).trans ?_
  rw [trace, Complex.ofReal_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Complex.ofReal_mul, ← hEn]
  exact mul_le_mul_of_nonneg_right (hAB i j) (hE j i)

end Matrix
