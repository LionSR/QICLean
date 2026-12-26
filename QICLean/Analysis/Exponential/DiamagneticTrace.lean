/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.TraceExponentialPerturbation
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The diamagnetic inequality for the partition function

Let `H₀` be a Hermitian matrix whose off-diagonal entries are real and nonpositive, and let `H`
be a matrix with the diagonal of `H₀` and `|H i j| ≤ |H₀ i j|`. Then for every `β ≥ 0`,
`Re Tr e^{-β H} ≤ Tr e^{-β H₀}`: phases on the hopping amplitudes can only lower the partition
function. Shifting by a multiple `c` of the identity makes `c - H₀` entrywise nonnegative and
dominate `c - H` entrywise; the domination passes to every power and so to the exponential
series.

For the quantum rotor networks of arXiv:2609.18969, lines 72--75, `H₀` is the charge-basis
Hamiltonian without loop flux and `H` the one with link phases, and the inequality is the bound
`⟨s⟩ = Z(W)/Z(0) ≤ 1` that line 177 of that source reads off exact diagonalization.

## Main results

* `Matrix.norm_pow_apply_le_re` — entrywise domination passes to powers.
* `Matrix.norm_trace_exp_le_re` — and to the trace of the exponential.
* `Matrix.re_trace_exp_neg_smul_le` — the diamagnetic inequality for the partition function.
-/

@[expose] public section

open scoped Matrix ComplexOrder

/-- A complex number `z ≤ 0` has real part `-‖z‖`. -/
theorem Complex.re_eq_neg_norm_of_nonpos {z : ℂ} (hz : z ≤ 0) : z.re = -‖z‖ := by
  obtain ⟨hre, him⟩ := Complex.le_def.mp hz
  simp only [Complex.zero_re, Complex.zero_im] at hre him
  have : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hre]
  simp

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `N` has real entries with `|M i j| ≤ N i j`, then every power `N ^ k` has real entries
with `|(M ^ k) i j| ≤ (N ^ k) i j`. -/
theorem norm_pow_apply_le_re {M N : Matrix n n ℂ} (hN : ∀ i j, (N i j).im = 0)
    (hMN : ∀ i j, ‖M i j‖ ≤ (N i j).re) (k : ℕ) :
    (∀ i j, ((N ^ k) i j).im = 0) ∧ ∀ i j, ‖(M ^ k) i j‖ ≤ ((N ^ k) i j).re := by
  induction k with
  | zero =>
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> by_cases h : i = j <;> simp [h]
  | succ k ih =>
    obtain ⟨him, hle⟩ := ih
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [pow_succ, Matrix.mul_apply, Complex.im_sum]
      exact Finset.sum_eq_zero fun l _ ↦ by simp [Complex.mul_im, him i l, hN l j]
    · rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Complex.re_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_mul, Complex.mul_re, him i l, hN l j, zero_mul, sub_zero]
      exact mul_le_mul (hle i l) (hMN l j) (norm_nonneg _) ((norm_nonneg _).trans (hle i l))

/-- If `N` has real entries with `|M i j| ≤ N i j`, then `|Tr e^M| ≤ Tr e^N`. -/
theorem norm_trace_exp_le_re {M N : Matrix n n ℂ} (hN : ∀ i j, (N i j).im = 0)
    (hMN : ∀ i j, ‖M i j‖ ≤ (N i j).re) :
    ‖(NormedSpace.exp M).trace‖ ≤ (NormedSpace.exp N).trace.re := by
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  have hM := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).matrix_trace
  have hNs := (Complex.reCLM.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) N).matrix_trace)
  have hbound : ∀ k : ℕ, ‖((k.factorial⁻¹ : ℝ) • M ^ k).trace‖ ≤
      Complex.reCLM (((k.factorial⁻¹ : ℝ) • N ^ k).trace) := by
    intro k
    obtain ⟨him, hle⟩ := norm_pow_apply_le_re hN hMN k
    have hf : (0 : ℝ) ≤ (k.factorial⁻¹ : ℝ) := by positivity
    rw [trace_smul, trace_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hf,
      Complex.reCLM_apply, Complex.smul_re, smul_eq_mul]
    gcongr
    rw [trace, trace, Complex.re_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hle i i)
  have hsum : Summable fun k : ℕ ↦ ‖((k.factorial⁻¹ : ℝ) • M ^ k).trace‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hNs.summable
  have e1 : (NormedSpace.exp M).trace = ∑' k : ℕ, ((k.factorial⁻¹ : ℝ) • M ^ k).trace :=
    hM.tsum_eq.symm
  have e2 : (NormedSpace.exp N).trace.re =
      ∑' k : ℕ, Complex.reCLM (((k.factorial⁻¹ : ℝ) • N ^ k).trace) :=
    hNs.tsum_eq.symm
  rw [e1, e2]
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hbound hNs.summable)

/-- **Diamagnetic inequality for the partition function.** If `H₀` is Hermitian with
nonpositive off-diagonal entries and `H` has the diagonal of `H₀` and `|H i j| ≤ |H₀ i j|`, then
`Re Tr e^{-β H} ≤ Re Tr e^{-β H₀}` for every `β ≥ 0`.

For the rotor networks of arXiv:2609.18969 this is `⟨s⟩ = Z(W)/Z(0) ≤ 1`, which line 177 of that
source states from exact diagonalization only. -/
theorem re_trace_exp_neg_smul_le {H₀ H : Matrix n n ℂ} (h₀ : H₀.IsHermitian)
    (hdiag : ∀ i, H i i = H₀ i i) (hoff : ∀ i j, i ≠ j → H₀ i j ≤ 0)
    (hnorm : ∀ i j, ‖H i j‖ ≤ ‖H₀ i j‖) {β : ℝ} (hβ : 0 ≤ β) :
    (NormedSpace.exp (-β • H)).trace.re ≤ (NormedSpace.exp (-β • H₀)).trace.re := by
  set c : ℝ := ∑ i, ‖H₀ i i‖
  have hc : ∀ i, ‖H₀ i i‖ ≤ c := fun i ↦
    Finset.single_le_sum (f := fun i ↦ ‖H₀ i i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have hreal : ∀ i, (H₀ i i).im = 0 := fun i ↦ by
    have h := congrArg Complex.im (h₀.apply i i)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hshift : ∀ A : Matrix n n ℂ,
      -β • A = β • ((c : ℂ) • (1 : Matrix n n ℂ) - A) + (-(β * c)) • (1 : Matrix n n ℂ) := by
    intro A
    ext i j
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h]
  rw [hshift H, hshift H₀, exp_add_smul_one, exp_add_smul_one, trace_smul, trace_smul,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hdiagN : ∀ (A : Matrix n n ℂ) (i : n), A i i = H₀ i i →
      (β • ((c : ℂ) • (1 : Matrix n n ℂ) - A)) i i = ((β * (c - (H₀ i i).re) : ℝ) : ℂ) := by
    intro A i hA
    rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, hA]
    apply Complex.ext <;> simp [hreal]
  have hoffN : ∀ (A : Matrix n n ℂ) (i j : n), i ≠ j →
      (β • ((c : ℂ) • (1 : Matrix n n ℂ) - A)) i j = -((β : ℂ) * A i j) := by
    intro A i j h
    rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply_ne h]
    simp
  refine (Complex.re_le_norm _).trans (norm_trace_exp_le_re (fun i j ↦ ?_) fun i j ↦ ?_)
  · by_cases h : i = j
    · subst h; rw [hdiagN H₀ i rfl, Complex.ofReal_im]
    · have him := (Complex.le_def.mp (hoff i j h)).2
      simp only [Complex.zero_im] at him
      rw [hoffN H₀ i j h]
      simp [him]
  · by_cases h : i = j
    · subst h
      have hle : (H₀ i i).re ≤ c := (Complex.re_le_norm _).trans (hc i)
      rw [hdiagN H i (hdiag i), hdiagN H₀ i rfl, Complex.norm_real, Complex.ofReal_re,
        Real.norm_eq_abs]
      exact le_of_eq (abs_of_nonneg (mul_nonneg hβ (by linarith)))
    · rw [hoffN H i j h, hoffN H₀ i j h, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hβ, Complex.neg_re, Complex.re_ofReal_mul,
        Complex.re_eq_neg_norm_of_nonpos (hoff i j h)]
      nlinarith [hnorm i j]

end Matrix
