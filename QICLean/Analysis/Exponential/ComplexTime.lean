/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.HermitianUnitaryPath
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Isometry.FramePerturbation
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Complex-time evolution between separated spectral sectors

Work in an orthonormal eigenbasis. The complex phase on a rectangular set of
transitions factors into a row multiplier and a column multiplier. Splitting at
the largest column energy gives the full spectral decay without a rank factor.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {H W : Matrix n n ℂ} {a : n → ℝ}

/-- The entire extension of Heisenberg evolution. -/
noncomputable def complexTime (H A : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  NormedSpace.exp (z • (Complex.I • H)) * A * NormedSpace.exp ((-z) • (Complex.I • H))

theorem differentiable_complexTime (H A : Matrix n n ℂ) :
    Differentiable ℂ (complexTime H A) := by
  have h : Differentiable ℂ fun z : ℂ ↦ NormedSpace.exp (z • (Complex.I • H)) :=
    fun z ↦ (hasDerivAt_exp_smul_const _ z).differentiableAt
  exact (h.mul (differentiable_const A)).mul (h.comp differentiable_id.neg)

@[simp]
theorem complexTime_zero (H A : Matrix n n ℂ) : complexTime H A 0 = A := by
  simp [complexTime]

theorem complexTime_real (H A : Matrix n n ℂ) (t : ℝ) :
    complexTime H A t = hermitianUnitaryPath H t * A * hermitianUnitaryPath H (-t) := by
  simp only [complexTime, hermitianUnitaryPath, ← Complex.ofReal_neg, Complex.coe_smul]

/-- Unitary change of coordinates preserves the operator norm. -/
theorem l2_opNorm_unitaryCompression_eq (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1)
    (A : Matrix n n ℂ) : ‖Wᴴ * A * W‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_isometricCompression_le W hW A) ?_
  have h := l2_opNorm_isometricCompression_le Wᴴ (by rwa [conjTranspose_conjTranspose])
    (Wᴴ * A * W)
  rwa [conjTranspose_conjTranspose, ← mul_assoc W, ← mul_assoc W, hW', one_mul,
    mul_assoc A, hW', mul_one] at h

private theorem exp_mul_basis (he : ∀ k, H *ᵥ W.col k = (a k : ℂ) • W.col k) (z : ℂ) :
    NormedSpace.exp (z • (Complex.I • H)) * W =
      W * diagonal (fun k ↦ Complex.exp (z * a k * Complex.I)) := by
  ext i j
  rw [mul_diagonal, mul_comm]
  have hs : (z • (Complex.I • H)) *ᵥ W.col j = (z * a j * Complex.I) • W.col j := by
    rw [smul_mulVec, smul_mulVec, he, smul_smul, smul_smul]
    congr 1
    ring
  exact congrFun (SpectralFilter.exp_mulVec_of_mulVec_eq_smul _ hs) i

/-- In an eigenbasis the evolution multiplies each entry by a complex phase. -/
theorem complexTime_apply (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1)
    (he : ∀ k, H *ᵥ W.col k = (a k : ℂ) • W.col k)
    (A : Matrix n n ℂ) (z : ℂ) (i j : n) :
    (Wᴴ * complexTime H A z * W) i j =
      Complex.exp (z * (a i - a j) * Complex.I) * (Wᴴ * A * W) i j := by
  have hl : Wᴴ * NormedSpace.exp (z • (Complex.I • H)) =
      diagonal (fun k ↦ Complex.exp (z * a k * Complex.I)) * Wᴴ := by
    rw [← one_mul (diagonal _), ← hW]
    simp only [Matrix.mul_assoc]
    rw [← mul_assoc W, ← exp_mul_basis he z, mul_assoc, hW', mul_one]
  rw [complexTime, ← mul_assoc Wᴴ, ← mul_assoc Wᴴ, hl,
    mul_assoc _ (NormedSpace.exp _) W, exp_mul_basis he (-z), ← mul_assoc, mul_assoc (diagonal _),
    mul_assoc (diagonal _), mul_diagonal, diagonal_mul]
  rw [mul_right_comm _ ((Wᴴ * A * W) i j), ← Complex.exp_add]
  congr 2
  ring

/-- The modulus is determined by the imaginary time and the signed energy. -/
theorem norm_complex_phase (z : ℂ) (b : ℝ) :
    ‖Complex.exp (z * b * Complex.I)‖ = Real.exp (-b * z.im) := by
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  congr 1
  ring

/-- Sharp norm of the phase multiplier on an ordered block of energy differences. -/
theorem norm_phase_block_le {η : ℝ} {z : ℂ} (hz : 0 ≤ z.im)
    (R C : n → Prop) [DecidablePred R] [DecidablePred C] (a b : n → ℝ)
    (hsep : ∀ i j, R i → C j → η ≤ a i - b j) (A F : Matrix n n ℂ)
    (hF : ∀ i j, F i j = if R i ∧ C j then
      Complex.exp (z * (a i - b j) * Complex.I) * A i j else 0) :
    ‖F‖ ≤ Real.exp (-η * z.im) * ‖A‖ := by
  by_cases hex : (Finset.univ.filter C).Nonempty
  · obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image _ b hex
    let d (i : n) := if R i then Complex.exp (z * ↑(a i - b k) * Complex.I) else 0
    let e (j : n) := if C j then Complex.exp (z * ↑(b k - b j) * Complex.I) else 0
    have heq : F = diagonal d * A * diagonal e := by
      ext i j
      rw [hF, mul_diagonal, diagonal_mul]
      unfold d e
      by_cases hi : R i <;> by_cases hj : C j <;> simp only [hi, hj, and_self, ite_true,
        ite_false, false_and, and_false, zero_mul, mul_zero]
      rw [mul_right_comm _ (A i j), ← Complex.exp_add]
      push_cast
      congr 2
      ring
    have hd : ‖diagonal d‖ ≤ Real.exp (-η * z.im) := by
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
      intro i
      unfold d
      split
      next hi =>
        rw [norm_complex_phase, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_right (neg_le_neg (hsep i k hi (Finset.mem_filter.mp hk).2)) hz
      simpa using (Real.exp_pos (-η * z.im)).le
    have he : ‖diagonal e‖ ≤ 1 := by
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      unfold e
      split
      next hj =>
        rw [norm_complex_phase, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
          (sub_nonneg.mpr (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)))) hz
      simp
    rw [heq]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) he).trans
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))))
  have hzero : F = 0 := by
    ext i j
    have hj : ¬C j := fun h ↦ hex ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    simp [hF, hj]
  rw [hzero, norm_zero]
  positivity

end Matrix
