/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.AnalyticClustering
public import QICLean.ManyBody.Hamiltonian.ComplexBlocks
import QICLean.Analysis.Projection.MatrixStarProjection
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Abel

/-!
# An analytic signal for a low-energy correlation

Subtract the band-to-band transitions before analytic continuation. A phase separates
them from excitations when the band has width. In a flat band the internal block is
constant and can be removed identically. The jump of the resulting function on the
real axis is controlled by the two real-time commutators.
-/

@[expose] public section

open Matrix SineStrip
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {H P : Matrix n n ℂ}
  {w γ : ℝ} {z : ℂ}
variable {A B : Matrix n n ℂ} {η μ v C : ℝ} {c : ℂ}
local notation "M" => Matrix n n ℂ

/-- Analytic extension with value twice the desired correlation at zero when
`A` and `B` commute. The odd part is independent of `c`. -/
noncomputable def correlationSignal (μ : ℝ) (c : ℂ) (H P A B : M) (z : ℂ) : M :=
  Complex.exp (-z * μ * Complex.I) • (P * complexTime H A (-z) * (1 - P) * B * P) +
  Complex.exp (z * μ * Complex.I) •
    (P * B * complexTime H A z * P - P * complexTime H A z * P * B * P) +
  (2 * c) • (P * A * P * B * P - P * B * P * A * P)

theorem correlationSignal_zero (μ : ℝ) (c : ℂ) (H P : M) (hc : Commute A B) :
    correlationSignal μ c H P A B 0 = (2 : ℂ) • bandCorrelation c P A B := by
  simp only [correlationSignal, neg_zero, zero_mul, Complex.exp_zero, one_smul, complexTime_zero,
    bandCorrelation, mul_sub, sub_mul, mul_one, mul_assoc P A B, hc.eq, mul_assoc P B A,
    smul_add, mul_smul, two_smul]

theorem differentiable_correlationSignal (μ : ℝ) (c : ℂ) (H P A B : M) :
    Differentiable ℂ (correlationSignal μ c H P A B) := by
  have hd := differentiable_complexTime H A
  unfold correlationSignal
  fun_prop

/-- The jump is a difference of two compressed commutators with phases. -/
theorem correlationSignal_sub (μ : ℝ) (c : ℂ) (H P A B : M) (z : ℂ) :
    correlationSignal μ c H P A B z - correlationSignal μ c H P A B (-z) =
    Complex.exp (-z * μ * Complex.I) •
      (P * (complexTime H A (-z) * B - B * complexTime H A (-z)) * P) -
    Complex.exp (z * μ * Complex.I) •
      (P * (complexTime H A z * B - B * complexTime H A z) * P) := by
  simp only [correlationSignal, neg_neg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_assoc, smul_sub]
  abel

private theorem norm_left_le (hP : IsStarProjection P) (A : M) : ‖P * A‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP.norm_le)

private theorem norm_right_le (hP : IsStarProjection P) (A : M) : ‖A * P‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hP.norm_le)

theorem norm_correlationSignal_sub_le (hP : IsStarProjection P)
    (μ : ℝ) (c : ℂ) (H A B : M) (t : ℝ) :
    ‖correlationSignal μ c H P A B t - correlationSignal μ c H P A B (-↑t)‖ ≤
      ‖heisenbergEvolution H (-t) A * B - B * heisenbergEvolution H (-t) A‖ +
      ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ := by
  rw [correlationSignal_sub, ← Complex.ofReal_neg, complexTime_real, complexTime_real]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, norm_complex_phase, Complex.ofReal_im, mul_zero, Real.exp_zero, one_mul]
  exact add_le_add ((norm_right_le hP _).trans (norm_left_le hP _))
    ((norm_right_le hP _).trans (norm_left_le hP _))

/-- Spectral decay of the analytic signal, down to half the difference between
the gap and the width. Symmetrization in a flat band uses the whole gap. -/
theorem IsLowEnergyPatch.hasSpectralDecay_correlationSignal (hP : IsLowEnergyPatch H P w γ)
    (hH : H.IsHermitian) (hη : 0 < η) (hγ : μ + η ≤ γ)
    (hμ : (c = 0 ∧ η + w ≤ μ) ∨ (c = 1 / 2 ∧ w = 0 ∧ μ = 0)) (A B : M) :
    HasSpectralDecay (correlationSignal μ c H P A B) η (3 * (‖A‖ * ‖B‖)) := by
  refine ⟨differentiable_correlationSignal _ _ _ _ _ _, fun z hz ↦ ?_⟩
  have hp := hP.isStarProjection
  let D := ‖A‖ * ‖B‖
  have hD : 0 ≤ D := by unfold D; positivity
  have ha : ‖Complex.exp (-z * μ * Complex.I) •
      (P * complexTime H A (-z) * (1 - P) * B * P)‖ ≤ D * Real.exp (-η * z.im) := by
    rw [norm_smul, norm_complex_phase, Complex.neg_im]
    refine (mul_le_mul_of_nonneg_left ((norm_right_le hp _).trans
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (hP.norm_complexTime_in_le hH A hz) (norm_nonneg B)))) (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show -μ * -z.im + -γ * z.im ≤ -η * z.im by
        linarith [mul_le_mul_of_nonneg_right hγ hz])) hD)
    unfold D
    exact le_of_eq (by ring)
  rcases hμ with ⟨rfl, hμ⟩ | ⟨rfl, rfl, rfl⟩
  · have hc := hP.norm_complexTime_mul_le hH (by linarith) A hz
    have h₁ := (norm_mul_le (P * B) (complexTime H A z * P)).trans
      (mul_le_mul (norm_left_le hp B) hc (norm_nonneg _) (norm_nonneg _))
    have h₂ := (norm_right_le hp _).trans ((norm_mul_le _ B).trans
      (mul_le_mul_of_nonneg_right ((norm_left_le hp _).trans hc) (norm_nonneg B)))
    have hb : ‖P * B * complexTime H A z * P - P * complexTime H A z * P * B * P‖ ≤
        2 * D * Real.exp (w * z.im) := by
      rw [mul_assoc (P * B), mul_assoc P (complexTime H A z) P]
      exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold D; ring))
    rw [correlationSignal, mul_zero, zero_smul, add_zero]
    refine (norm_add_le _ _).trans ((add_le_add ha ?_).trans_eq
      (show D * Real.exp (-η * z.im) + 2 * D * Real.exp (-η * z.im) =
        3 * (‖A‖ * ‖B‖) * Real.exp (-η * z.im) by unfold D; ring))
    rw [norm_smul, norm_complex_phase]
    refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right hμ hz])) (by positivity)
  have hb : ‖P * B * ((1 - P) * complexTime H A z * P)‖ ≤ D * Real.exp (-η * z.im) := by
    refine ((norm_mul_le _ _).trans (mul_le_mul (norm_left_le hp B)
      (hP.norm_complexTime_out_le hH A hz) (norm_nonneg _) (norm_nonneg _))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show -γ * z.im ≤ -η * z.im by linarith [mul_le_mul_of_nonneg_right hγ hz])) hD)
    unfold D
    exact le_of_eq (by ring)
  have he : correlationSignal 0 (1 / 2) H P A B z =
      Complex.exp (-z * (0 : ℝ) * Complex.I) • (P * complexTime H A (-z) * (1 - P) * B * P) +
      P * B * ((1 - P) * complexTime H A z * P) := by
    rw [correlationSignal, hP.complexTime_compression hH A, Complex.ofReal_zero, mul_zero,
      mul_zero, zero_mul, Complex.exp_zero, one_smul,
      show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]
    have ht : (1 - P) * complexTime H A z * P = complexTime H A z * P - P * A * P := by
      rw [sub_mul, one_mul, sub_mul, hP.complexTime_compression hH A]
    rw [ht, mul_sub (P * B) _ (P * A * P)]
    simp only [one_smul, Matrix.mul_assoc]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ha hb).trans ?_)
  change _ ≤ 3 * D * _
  linarith [mul_nonneg hD (Real.exp_pos (-η * z.im)).le]

end ManyBody
