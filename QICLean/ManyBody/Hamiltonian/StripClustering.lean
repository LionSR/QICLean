/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.AnalyticCorrelation
public import QICLean.ManyBody.Hamiltonian.ClusteringRate
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Clustering at the analytic exponent

The exponent is `η / sqrt (η² + v²)` for a commutator amplitude growing at rate `v`.
Use half the difference between the gap and the band width as `η`, or the full
gap for symmetrized ground correlations. The exponent is strictly better than
that of the optimized Gaussian integral whenever `v` is positive.
-/

@[expose] public section

open Matrix SineStrip Real
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace SineStrip

open GaussianFilter

/-- At any positive growth rate the strip gives a strictly larger exponent. -/
theorem clusteringPower_lt_stripPower {η v : ℝ} (hη : 0 < η) (hv : 0 < v) :
    clusteringPower η v < stripPower η v := by
  rcases le_total η v with h | h
  · rw [clusteringPower_of_le hη h, stripPower]
    refine div_lt_div_of_pos_left hη (by positivity) ?_
    nlinarith [pow_le_pow_left₀ hη.le h 2, sq_sqrt (by positivity : 0 ≤ η ^ 2 + v ^ 2)]
  rw [clusteringPower_of_ge h, stripPower, div_lt_div_iff₀ (by positivity) (by positivity)]
  have he := sq_sqrt (by positivity : 0 ≤ η ^ 2 + v ^ 2)
  have hl : η < √(η ^ 2 + v ^ 2) := by nlinarith [sqrt_nonneg (η ^ 2 + v ^ 2)]
  nlinarith [mul_lt_mul_of_pos_left hl (by positivity : 0 < η * √(η ^ 2 + v ^ 2)),
    congrArg (fun r ↦ η * r) he]

end SineStrip

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {H P : Matrix n n ℂ}
  {w γ : ℝ} {z : ℂ}
variable {A B : Matrix n n ℂ} {η μ v C : ℝ} {c : ℂ}
local notation "M" => Matrix n n ℂ

private theorem commute_at_zero (h : ‖heisenbergEvolution H 0 A * B -
    B * heisenbergEvolution H 0 A‖ ≤ 2 * (‖A‖ * ‖B‖) * C * (exp (v * |0|) - 1)) :
    Commute A B := by
  simpa [heisenbergEvolution_zero, Commute, SemiconjBy, sub_eq_zero] using h

private theorem jump_le (hP : IsStarProjection P) (μ : ℝ) (c : ℂ) {t : ℝ} (ht : 0 ≤ t)
    (h₁ : ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      2 * (‖A‖ * ‖B‖) * C * (exp (v * |t|) - 1))
    (h₂ : ‖heisenbergEvolution H (-t) A * B - B * heisenbergEvolution H (-t) A‖ ≤
      2 * (‖A‖ * ‖B‖) * C * (exp (v * |(-t)|) - 1)) :
    ‖correlationSignal μ c H P A B t - correlationSignal μ c H P A B (-↑t)‖ ≤
      4 * (‖A‖ * ‖B‖) * C * (exp (v * t) - 1) := by
  refine (norm_correlationSignal_sub_le hP μ c H A B t).trans ((add_le_add h₂ h₁).trans_eq ?_)
  rw [abs_neg, abs_of_nonneg ht]
  ring

/-- Clustering assuming a propagation estimate only on `[-T,T]`. -/
theorem IsLowEnergyPatch.norm_bandCorrelation_le_window {T : ℝ}
    (hP : IsLowEnergyPatch H P w γ) (hH : H.IsHermitian)
    (hη : 0 < η) (hγ : μ + η ≤ γ)
    (hμ : (c = 0 ∧ η + w ≤ μ) ∨ (c = 1 / 2 ∧ w = 0 ∧ μ = 0))
    (hv : 0 ≤ v) (hC : 0 ≤ C) (hT : 0 < T)
    (hLR : ∀ t : ℝ, |t| ≤ T → ‖heisenbergEvolution H t A * B -
      B * heisenbergEvolution H t A‖ ≤ 2 * (‖A‖ * ‖B‖) * C * (exp (v * |t|) - 1)) :
    ‖bandCorrelation c P A B‖ ≤
      (3 + 9.1 * C * exp (√(η ^ 2 + v ^ 2) * T)) * exp (-(η * T)) * (‖A‖ * ‖B‖) := by
  have hc := commute_at_zero (hLR 0 (by simpa using hT.le))
  have hs := hP.hasSpectralDecay_correlationSignal hH hη hγ hμ A B
  have hb := hs.norm_le_of_window hη hv (by positivity : 0 ≤ 4 * (‖A‖ * ‖B‖) * C) hT
    (fun t ht ↦ jump_le hP.isStarProjection μ c ht.1
      (hLR t (by rw [abs_of_nonneg ht.1]; exact ht.2))
      (hLR (-t) (by rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2)))
  rw [correlationSignal_zero μ c H P hc, norm_smul, Complex.norm_ofNat] at hb
  let r := exp (√(η ^ 2 + v ^ 2) * T)
  have hl : 9 + 28.4 * C * r ≤ (3 + 9.1 * C * r) * π := by
    linarith [pi_gt_three, mul_le_mul_of_nonneg_left pi_gt_d2.le (show 0 ≤ C * r by
      unfold r; positivity), show 0 ≤ C * r by unfold r; positivity]
  have hk := (div_le_iff₀ pi_pos).mpr hl
  have hm := mul_le_mul_of_nonneg_right hk
    (by positivity : 0 ≤ exp (-(η * T)) * (‖A‖ * ‖B‖))
  unfold r at hm
  simp only [div_eq_mul_inv] at hm hb
  linarith

/-- **Rank-independent analytic clustering** for either band selector. -/
theorem IsLowEnergyPatch.norm_bandCorrelation_le_stripPower
    (hP : IsLowEnergyPatch H P w γ) (hH : H.IsHermitian)
    (hη : 0 < η) (hγ : μ + η ≤ γ)
    (hμ : (c = 0 ∧ η + w ≤ μ) ∨ (c = 1 / 2 ∧ w = 0 ∧ μ = 0))
    (hv : 0 ≤ v) (hC : 0 ≤ C)
    (hLR : ∀ t, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      2 * (‖A‖ * ‖B‖) * C * (exp (v * |t|) - 1)) :
    ‖bandCorrelation c P A B‖ ≤ 12 * C ^ stripPower η v * (‖A‖ * ‖B‖) := by
  have hc := commute_at_zero (hLR 0)
  have hs := hP.hasSpectralDecay_correlationSignal hH hη hγ hμ A B
  have hb := hs.norm_le_rpow hη hv (by positivity : 0 ≤ 4 * (‖A‖ * ‖B‖)) hC
    (fun t ht ↦ jump_le hP.isStarProjection μ c ht (hLR t) (hLR (-t)))
  rw [correlationSignal_zero μ c H P hc, norm_smul, Complex.norm_ofNat] at hb
  have hl : 37.4 / π ≤ 12 := (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_d2])
  have hm := mul_le_mul_of_nonneg_right hl
    (by positivity : 0 ≤ C ^ stripPower η v * (‖A‖ * ‖B‖))
  simp only [div_eq_mul_inv] at hm hb
  linarith

/-- Arbitrary low-energy patch with width strictly below the spectral gap. -/
theorem IsLowEnergyPatch.norm_connected_le_stripPower
    (hP : IsLowEnergyPatch H P w γ) (hH : H.IsHermitian)
    (hγ : w < γ) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (hLR : ∀ t, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      2 * (‖A‖ * ‖B‖) * C * (exp (v * |t|) - 1)) :
    ‖P * A * (1 - P) * B * P‖ ≤ 12 * C ^ stripPower ((γ - w) / 2) v * (‖A‖ * ‖B‖) := by
  rw [← bandCorrelation_zero]
  exact hP.norm_bandCorrelation_le_stripPower hH (by linarith : 0 < (γ - w) / 2)
    (μ := (γ + w) / 2) (by linarith) (.inl ⟨rfl, by linarith⟩) hv hC hLR

/-- A flat band has symmetrized correlations controlled by the full gap. -/
theorem IsLowEnergyPatch.norm_symmetrized_le_stripPower
    (hP : IsLowEnergyPatch H P 0 γ) (hH : H.IsHermitian)
    (hγ : 0 < γ) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (hLR : ∀ t, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      2 * (‖A‖ * ‖B‖) * C * (exp (v * |t|) - 1)) :
    ‖bandCorrelation (1 / 2) P A B‖ ≤ 12 * C ^ stripPower γ v * (‖A‖ * ‖B‖) :=
  hP.norm_bandCorrelation_le_stripPower hH hγ (μ := 0) (by simp)
    (.inr ⟨rfl, rfl, rfl⟩) hv hC hLR

/-- The rank-one specialization is the ordinary connected correlation. -/
theorem IsGapped.norm_ground_correlation_le_stripPower {E : ℝ} (hgap : IsGapped H E γ)
    (hH : H.IsHermitian) {Ω : EuclideanSpace ℂ n} (hΩ : ‖Ω‖ = 1)
    (hline : groundSpace H E = Submodule.span ℂ {Ω}) (hγ : 0 < γ) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (hLR : ∀ t, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      2 * (‖A‖ * ‖B‖) * C * (exp (v * |t|) - 1)) :
    ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) (A * B) Ω⟫_ℂ - ⟪Ω, toEuclideanCLM (𝕜 := ℂ) A Ω⟫_ℂ *
      ⟪Ω, toEuclideanCLM (𝕜 := ℂ) B Ω⟫_ℂ‖ ≤
      12 * C ^ stripPower γ v * (‖A‖ * ‖B‖) := by
  rw [← norm_bandCorrelation_vecMulVec (1 / 2) hΩ]
  exact (hgap.isLowEnergyPatch_vecMulVec hH hΩ hline).norm_symmetrized_le_stripPower
    hH hγ hv hC hLR

end ManyBody
