/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ReflectionPositivity.SpinCorrelation
import QICLean.Analysis.Exponential.EntrywiseNonneg
import QICLean.ManyBody.ReflectionPositivity.SpinRotation

/-!
# Correlation inequalities between spin directions

If `|J²| ≤ J¹`, the matrix `e^{-βH}` has nonnegative entries in the basis in which the `S³ₓ` are
diagonal, and the entries of `S²ₓS²ᵧ` are bounded by those of `S¹ₓS¹ᵧ`. Hence
`|⟨S²ₓS²ᵧ⟩| ≤ ⟨S¹ₓS¹ᵧ⟩`. By rotations of the spins, `J³ ≥ J¹ ≥ |J²|` implies that the correlations
in the third direction dominate the others.

The source uses the Trotter formula; here it is enough that the entries of `-βH` off the diagonal
are nonnegative.

## Main results

* `ManyBody.abs_spinCorrelation_one_le`: `|⟨S²ₓS²ᵧ⟩| ≤ ⟨S¹ₓS¹ᵧ⟩`.
* `ManyBody.abs_spinCorrelation_zero_le_two`: `|⟨S¹ₓS¹ᵧ⟩| ≤ ⟨S³ₓS³ᵧ⟩`.
* `ManyBody.casimir_div_three_le`: `S(S+1)/3 ≤ ⟨(S³ₓ)²⟩`.

## References

* J. E. Björnberg and D. Ueltschi, *Reflection positivity and infrared bounds for quantum spin
  systems*, arXiv:2204.12896, Lemma `lem corr ineq`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem spinMatrix_zero_nonneg (n : ℕ) (a b : Fin (n + 1)) : 0 ≤ spinMatrix n 0 a b := by
  rw [spinMatrix_zero_apply, Complex.zero_le_real]
  have h : ∀ i, 0 ≤ spinWeight n i := fun i ↦ Real.sqrt_nonneg _
  have := h a
  have := h b
  split_ifs <;> positivity

private theorem norm_spinMatrix_one_le (n : ℕ) (a b : Fin (n + 1)) :
    (‖spinMatrix n 1 a b‖ : ℂ) ≤ spinMatrix n 0 a b := by
  have h : ∀ i, 0 ≤ spinWeight n i := fun i ↦ Real.sqrt_nonneg _
  have h1 := h a
  have h2 := h b
  rw [spinMatrix_zero_apply, spinMatrix_one_apply, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.real_le_real, Real.norm_eq_abs, abs_div, abs_two]
  gcongr
  rw [abs_le]
  constructor <;> split_ifs <;> linarith

private theorem spinOp_zero_nonneg (n : ℕ) (x : V) (σ τ : V → Fin (n + 1)) :
    0 ≤ spinOp n 0 x σ τ := by
  rw [spinOp, onSite_apply]
  split_ifs
  · exact spinMatrix_zero_nonneg n _ _
  · exact le_rfl

private theorem norm_spinOp_one_le (n : ℕ) (x : V) (σ τ : V → Fin (n + 1)) :
    (‖spinOp n 1 x σ τ‖ : ℂ) ≤ spinOp n 0 x σ τ := by
  rw [spinOp, spinOp, onSite_apply, onSite_apply]
  split_ifs
  · exact norm_spinMatrix_one_le n _ _
  · simp

private theorem spinOp_one_conj (n : ℕ) (x : V) (σ τ : V → Fin (n + 1)) :
    (starRingEnd ℂ) (spinOp n 1 x σ τ) = -spinOp n 1 x σ τ := by
  rw [spinOp, onSite_apply]
  split_ifs
  · rw [spinMatrix_one_apply, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
  · simp

private theorem spinOp_two_apply_ne (n : ℕ) (x : V) {σ τ : V → Fin (n + 1)} (h : σ ≠ τ) :
    spinOp n 2 x σ τ = 0 := by
  rw [spinOp, onSite_apply]
  split_ifs with h1
  · rw [spinMatrix_two, diagonal_apply_ne]
    exact fun h2 ↦ h (funext fun y ↦ if hy : y = x then hy ▸ h2 else h1 y hy)
  · rfl

private theorem spinOp_zero_mul_nonneg (n : ℕ) (x y : V) (σ τ : V → Fin (n + 1)) :
    0 ≤ (spinOp n 0 x * spinOp n 0 y) σ τ := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun ρ _ ↦
    mul_nonneg (spinOp_zero_nonneg n x σ ρ) (spinOp_zero_nonneg n y ρ τ)

private theorem norm_spinOp_one_mul_le (n : ℕ) (x y : V) (σ τ : V → Fin (n + 1)) :
    (‖(spinOp n 1 x * spinOp n 1 y) σ τ‖ : ℂ) ≤ (spinOp n 0 x * spinOp n 0 y) σ τ := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (Complex.real_le_real.mpr (norm_sum_le _ _)).trans ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_le_sum fun ρ _ ↦ ?_
  rw [norm_mul, Complex.ofReal_mul]
  exact mul_le_mul (norm_spinOp_one_le n x σ ρ) (norm_spinOp_one_le n y ρ τ)
    (Complex.zero_le_real.mpr (norm_nonneg _)) (spinOp_zero_nonneg n x σ ρ)

private theorem im_spinOp_one_mul (n : ℕ) (x y : V) (σ τ : V → Fin (n + 1)) :
    ((spinOp n 1 x * spinOp n 1 y) σ τ).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun ρ _ ↦ by
    rw [map_mul, spinOp_one_conj, spinOp_one_conj, neg_mul_neg]

/-- Off the diagonal, the entries of `J¹ S¹ₓS¹ᵧ + J² S²ₓS²ᵧ + J³ S³ₓS³ᵧ` are nonnegative. -/
private theorem pair_apply_nonneg (n : ℕ) {j : Fin 3 → ℝ} (hj : |j 1| ≤ j 0) (x y : V)
    {σ τ : V → Fin (n + 1)} (h : σ ≠ τ) :
    0 ≤ ∑ i, (j i : ℂ) * (spinOp n i x * spinOp n i y) σ τ := by
  have h2 : (spinOp n 2 x * spinOp n 2 y) σ τ = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    by_cases h1 : σ = ρ
    · rw [spinOp_two_apply_ne n y (h1 ▸ h), mul_zero]
    · rw [spinOp_two_apply_ne n x h1, zero_mul]
  rw [Fin.sum_univ_three, h2, mul_zero, add_zero]
  have ha := spinOp_zero_mul_nonneg n x y σ τ
  have hab := norm_spinOp_one_mul_le n x y σ τ
  have him := im_spinOp_one_mul n x y σ τ
  set a := (spinOp n 0 x * spinOp n 0 y) σ τ
  set b := (spinOp n 1 x * spinOp n 1 y) σ τ
  have hare : (a.re : ℂ) = a := Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp ha).2)
  have hbre : (b.re : ℂ) = b := Complex.ext rfl (by simpa using him.symm)
  rw [← hare, Complex.real_le_real] at hab
  rw [← hare, ← hbre, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.zero_le_real]
  have h3 : |j 1 * b.re| ≤ j 0 * a.re := by
    rw [abs_mul]
    exact mul_le_mul hj ((Complex.abs_re_le_norm b).trans hab) (abs_nonneg _)
      ((abs_nonneg _).trans hj)
  linarith [neg_abs_le (j 1 * b.re)]

private theorem exp_spinHamiltonian_nonneg (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) {J : Fin 3 → V → V → ℝ}
    (hsymm : ∀ i x y, J i x y = J i y x) (hJ : ∀ x y, |J 1 x y| ≤ J 0 x y) (h : V → ℝ)
    (σ τ : V → Fin (n + 1)) : 0 ≤ NormedSpace.exp (-(β • spinHamiltonian n J h)) σ τ := by
  refine exp_apply_nonneg (fun σ τ hστ ↦ ?_) (fun σ ↦ ?_) σ τ
  · have hd : (∑ x, (h x : ℂ) • spinOp n 2 x) σ τ = 0 := by
      rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun x _ ↦ by
        rw [Matrix.smul_apply, spinOp_two_apply_ne n x hστ, smul_zero]
    have hs : (∑ i, ∑ x, ∑ y, (J i x y : ℂ) • (spinOp n i x * spinOp n i y)) σ τ =
        ∑ x, ∑ y, ∑ i, (J i x y : ℂ) * (spinOp n i x * spinOp n i y) σ τ := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    rw [Matrix.neg_apply, Matrix.smul_apply, spinHamiltonian_eq, Matrix.sub_apply,
      Matrix.neg_apply, hd, sub_zero, smul_neg, neg_neg, hs, Complex.real_smul]
    exact mul_nonneg (Complex.zero_le_real.mpr hβ) (Finset.sum_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ pair_apply_nonneg n (j := fun i ↦ J i x y) (hJ x y) x y hστ)
  · have hH := ((isHermitian_spinHamiltonian n hsymm h).smul (IsSelfAdjoint.all β)).neg
    exact Complex.conj_eq_iff_im.mp (hH.apply σ σ)

/-- **Correlation inequality** (arXiv:2204.12896, Lemma `lem corr ineq`): if `|J²| ≤ J¹`, then
`|⟨S²ₓS²ᵧ⟩| ≤ ⟨S¹ₓS¹ᵧ⟩`, for any magnetic field in the third direction. -/
theorem abs_spinCorrelation_one_le (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) {J : Fin 3 → V → V → ℝ}
    (hsymm : ∀ i x y, J i x y = J i y x) (hJ : ∀ x y, |J 1 x y| ≤ J 0 x y) (h : V → ℝ) (x y : V) :
    |spinCorrelation n β J h 1 x y| ≤ spinCorrelation n β J h 0 x y := by
  have hZ := partitionFunction_pos n β hsymm h
  rw [← mul_le_mul_iff_right₀ hZ, partitionFunction_mul_spinCorrelation n β hsymm]
  nth_rewrite 1 [← abs_of_pos hZ]
  rw [← abs_mul, partitionFunction_mul_spinCorrelation n β hsymm]
  refine (Complex.abs_re_le_norm _).trans ?_
  have := norm_trace_mul_le (norm_spinOp_one_mul_le n x y)
    (exp_spinHamiltonian_nonneg n hβ hsymm hJ h)
  exact (Complex.le_def.mp this).1

/-- If `J³ ≥ |J¹|`, then `|⟨S¹ₓS¹ᵧ⟩| ≤ ⟨S³ₓS³ᵧ⟩` without magnetic field. -/
theorem abs_spinCorrelation_zero_le_two (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) {J : Fin 3 → V → V → ℝ}
    (hsymm : ∀ i x y, J i x y = J i y x) (hJ : ∀ x y, |J 0 x y| ≤ J 2 x y) (x y : V) :
    |spinCorrelation n β J 0 0 x y| ≤ spinCorrelation n β J 0 2 x y := by
  -- exchange the directions 1 and 3, then 2 and 3
  let Ja : Fin 3 → V → V → ℝ := fun i ↦ J (Equiv.swap ((1 : Fin 3) + 1) (1 + 2) i)
  let Jb : Fin 3 → V → V → ℝ := fun i ↦ Ja (Equiv.swap ((0 : Fin 3) + 1) (0 + 2) i)
  have h0 : spinCorrelation n β J 0 0 x y = spinCorrelation n β Jb 0 1 x y :=
    (spinCorrelation_swap n β J 1 0 x y).trans (spinCorrelation_swap n β Ja 0 2 x y)
  have h2 : spinCorrelation n β J 0 2 x y = spinCorrelation n β Jb 0 0 x y :=
    (spinCorrelation_swap n β J 1 2 x y).trans (spinCorrelation_swap n β Ja 0 0 x y)
  rw [h0, h2]
  exact abs_spinCorrelation_one_le n hβ (fun i ↦ hsymm _) hJ 0 x y

/-- The Casimir relation `∑ᵢ ⟨(Sⁱₓ)²⟩ = S(S+1)` with `S = n/2`. -/
theorem sum_spinCorrelation_self (n : ℕ) (β : ℝ) {J : Fin 3 → V → V → ℝ}
    (hsymm : ∀ i x y, J i x y = J i y x) (h : V → ℝ) (x : V) :
    ∑ i, spinCorrelation n β J h i x x = (n : ℝ) / 2 * ((n : ℝ) / 2 + 1) := by
  have hZ := partitionFunction_pos n β hsymm h
  have hc : ∑ i, spinOp n i x * spinOp n i x = ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1)) • 1 := by
    simp only [spinOp, ← map_mul, ← map_sum, spinMatrix_casimir, map_smul, map_one]
  have hr : (n : ℂ) / 2 * ((n : ℂ) / 2 + 1) = (((n : ℝ) / 2 * ((n : ℝ) / 2 + 1) : ℝ) : ℂ) := by
    push_cast; rfl
  refine mul_left_cancel₀ hZ.ne' ?_
  rw [Finset.mul_sum]
  simp only [partitionFunction_mul_spinCorrelation n β hsymm]
  rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hc, hr, Matrix.smul_mul, Matrix.one_mul,
    trace_smul, smul_eq_mul, Complex.re_ofReal_mul, partitionFunction, neg_smul, mul_comm]

/-- `S(S+1)/3 ≤ ⟨(S³ₓ)²⟩` when `J³ ≥ J¹ ≥ |J²|`, without magnetic field. -/
theorem casimir_div_three_le (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) {J : Fin 3 → V → V → ℝ}
    (hsymm : ∀ i x y, J i x y = J i y x) (h1 : ∀ x y, |J 1 x y| ≤ J 0 x y)
    (h2 : ∀ x y, J 0 x y ≤ J 2 x y) (x : V) :
    (n : ℝ) / 2 * ((n : ℝ) / 2 + 1) / 3 ≤ spinCorrelation n β J 0 2 x x := by
  have hsum := sum_spinCorrelation_self n β hsymm 0 x
  rw [Fin.sum_univ_three] at hsum
  have h3 := (abs_le.mp (abs_spinCorrelation_one_le n hβ hsymm h1 0 x x)).2
  have h4 := (abs_le.mp (abs_spinCorrelation_zero_le_two n hβ hsymm (fun x y ↦ by
    rw [abs_of_nonneg ((abs_nonneg _).trans (h1 x y))]; exact h2 x y) x x)).2
  linarith

end ManyBody
