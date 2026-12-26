/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Filter.Gaussian.MatrixIntegral
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import QICLean.Spectral.Filter.Gaussian.SpectralGap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Positive
import QICLean.Spectral.Projection.ContinuousSpectralProjection
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# Gaussian filtering with an approximate ground energy

A Gaussian filter centered at an energy estimate need not fix the ground vector. Its
ground amplitude is retained explicitly. An estimate within half the spectral gap gives
dimension-independent suppression of the orthogonal complement, while a separate
variance-weighted energy accuracy bound keeps the ground amplitude at least `exp (-1/2)`.
No hypothesis on the total ground energy is imposed.

These are spectral ingredients of Huang, arXiv:1406.6355v6, Section 5.4, equation (19)
and Lemma 18. The energy grid is separate.

## Main results

* `GaussianFilter.gaussianIntertwiner_shift_eq_cfc`: the filter centered at `E` is the
  functional calculus `exp (-h (H - E)² / 2)`.
* `GaussianFilter.norm_gaussianIntertwiner_shift_sub_rankOne_le`: suppression of the
  orthogonal complement with an explicit ground amplitude.
* `GaussianFilter.gaussian_ground_amplitude_bounds`: the ground amplitude lies between
  `exp (-1/2)` and one.
* `GaussianFilter.re_inner_normalized_gaussianIntertwiner_le`: the energy of the normalized
  filtered vector.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder MatrixOrder NNReal

namespace GaussianFilter

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem cfc_basis_action {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (f : ℝ → ℝ) (k : n) :
    toEuclideanLin (cfc f H) (hH.eigenvectorBasis k) =
      (f (hH.eigenvalues k) : ℂ) • hH.eigenvectorBasis k := by
  apply WithLp.ofLp_injective 2
  change cfc f H *ᵥ WithLp.ofLp (hH.eigenvectorBasis k) = _
  rw [hH.cfc_mulVec_eigenvectorBasis f k]
  rfl

/-- The Gaussian integral centered at a real energy estimate is the corresponding
continuous functional calculus of the original Hamiltonian. Source: Huang,
arXiv:1406.6355v6, Section 5.4, equation (19). -/
theorem gaussianIntertwiner_shift_eq_cfc (h : ℝ≥0) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (E : ℝ) :
    GaussianFilter.gaussianIntertwiner h (H - (E : ℂ) • 1) 0 1 =
      cfc (fun x : ℝ ↦ Real.exp (-(h : ℝ) * (x - E) ^ 2 / 2)) H := by
  have hshift : GaussianFilter.gaussianIntertwiner h (H - (E : ℂ) • 1) 0 1 =
      GaussianFilter.gaussianIntertwiner h H ((E : ℂ) • 1) 1 := by
    simpa only [Complex.ofReal_neg, neg_smul, add_neg_cancel, sub_eq_add_neg] using
      GaussianFilter.gaussianIntertwiner_add_smul_one h H ((E : ℂ) • 1) 1 (-E)
  rw [hshift]
  have hE : ((E : ℂ) • (1 : Matrix n n ℂ)).IsHermitian :=
    isHermitian_one.smul (by simp [IsSelfAdjoint, Complex.conj_ofReal])
  apply toEuclideanLin.injective
  apply hH.eigenvectorBasis.toBasis.ext
  intro j
  apply InnerProductSpace.ext_inner_left_basis hH.eigenvectorBasis.toBasis
  intro k
  change ⟪hH.eigenvectorBasis k, toEuclideanLin
      (GaussianFilter.gaussianIntertwiner h H ((E : ℂ) • 1) 1) (hH.eigenvectorBasis j)⟫_ℂ =
    ⟪hH.eigenvectorBasis k, toEuclideanLin
      (cfc (fun x : ℝ ↦ Real.exp (-(h : ℝ) * (x - E) ^ 2 / 2)) H)
        (hH.eigenvectorBasis j)⟫_ℂ
  rw [GaussianFilter.inner_gaussianIntertwiner h hH hE 1
    (SpectralFilter.mulVec_eigenvectorBasis_complex hH k)
    (E' := E) (by simp only [Matrix.smul_mulVec, Matrix.one_mulVec]),
    cfc_basis_action, inner_smul_right]
  simp only [toLpLin_one, LinearMap.id_apply]
  have hexp : Complex.exp (-(h : ℂ) * ((hH.eigenvalues k - E : ℝ) : ℂ) ^ 2 / 2) =
      (Real.exp (-(h : ℝ) * (hH.eigenvalues k - E) ^ 2 / 2) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hexp]
  by_cases hkj : k = j
  · subst k
    rfl
  · rw [hH.eigenvectorBasis.orthonormal.inner_eq_zero hkj]
    simp

/-- Gaussian suppression with an approximate energy estimate. The surviving ground
amplitude is explicit; the orthogonal error is at most `exp (-h Δ²/8)` when the estimate
is within half the gap. This is a spectral supporting estimate for Huang,
arXiv:1406.6355v6, Section 5.4, Lemma 18, rather than its normalized energy conclusion. -/
theorem norm_gaussianIntertwiner_shift_sub_rankOne_le (h : ℝ≥0)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {E₀ Δ E : ℝ}
    {Γ : EuclideanSpace ℂ n} (hΓ : ‖Γ‖ = 1)
    (hHΓ : H *ᵥ WithLp.ofLp Γ = (E₀ : ℂ) • WithLp.ofLp Γ)
    (hgap : (H - (E₀ : ℂ) • 1 - (Δ : ℂ) •
      (1 - vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ)))).PosSemidef)
    (hΔ : 0 < Δ) (hE : |E - E₀| ≤ Δ / 2) :
    ‖GaussianFilter.gaussianIntertwiner h (H - (E : ℂ) • 1) 0 1 -
        Real.exp (-(h : ℝ) * (E₀ - E) ^ 2 / 2) •
          vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ))‖ ≤
      Real.exp (-(h : ℝ) * Δ ^ 2 / 8) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-(h : ℝ) * (x - E) ^ 2 / 2)
  let g : ℝ → ℝ := fun x ↦ 1 - if E₀ + Δ ≤ x then 1 else 0
  let z : ℝ := Real.exp (-(h : ℝ) * (E₀ - E) ^ 2 / 2)
  have hcont (φ : ℝ → ℝ) : ContinuousOn φ (spectrum ℝ H) :=
    H.finite_real_spectrum.continuousOn φ
  have hPg : cfc g H = vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ)) := by
    calc
      cfc g H = cfc (fun _ : ℝ ↦ 1) H -
          cfc (fun x : ℝ ↦ if E₀ + Δ ≤ x then 1 else 0) H :=
        _root_.cfc_sub _ _ H (hcont _) (hcont _)
      _ = _ := by
        rw [_root_.cfc_const 1 H hH.isSelfAdjoint]
        simpa only [map_one, Matrix.spectralProjectionGE] using
          hH.complement_spectralProjectionGE_eq_rankOne hΓ hHΓ hgap hΔ
  have hscaled : cfc (fun x ↦ z * g x) H =
      z • vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ)) := by
    rw [_root_.cfc_const_mul z g H (hcont _), hPg]
  rw [gaussianIntertwiner_shift_eq_cfc h hH E]
  change ‖cfc f H - z • vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ))‖ ≤ _
  rw [← hscaled, ← _root_.cfc_sub _ _ H (hcont _) (hcont _)]
  apply norm_cfc_le (Real.exp_pos _).le
  intro x hx
  obtain ⟨k, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hx
  rcases GaussianFilter.eigenvector_ground_or_gap hH hΓ hHΓ hgap hΔ k with
    ⟨hground, -⟩ | ⟨henergy, -⟩
  · simp only [hground, f, g, z, show ¬ E₀ + Δ ≤ E₀ by linarith,
      ite_false, sub_zero, mul_one, sub_self, norm_zero]
    exact (Real.exp_pos _).le
  · have hthreshold : E₀ + Δ ≤ hH.eigenvalues k := by linarith
    have hdist : Δ / 2 ≤ hH.eigenvalues k - E := by
      have := (le_abs_self (E - E₀)).trans hE
      linarith
    have hsq : (Δ / 2) ^ 2 ≤ (hH.eigenvalues k - E) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdist 2
    have hmul := mul_le_mul_of_nonneg_left hsq h.val_nonneg
    simp only [f, g, hthreshold, ite_true, sub_self, mul_zero, sub_zero,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -(h : ℝ) * (Δ / 2) ^ 2 / 2 := by
        convert! div_le_div_of_nonneg_right (neg_le_neg hmul)
          (by norm_num : 0 ≤ (2 : ℝ)) using 1 <;> ring!
      _ = _ := by ring

/-- A variance-weighted energy error at most one retains ground amplitude between
`exp (-1/2)` and one. Source: Huang, arXiv:1406.6355v6, Section 5.4, equation (19)
and Lemma 18. -/
theorem gaussian_ground_amplitude_bounds (h : ℝ≥0) {E₀ E : ℝ}
    (hE : (h : ℝ) * (E₀ - E) ^ 2 ≤ 1) :
    Real.exp (-(1 : ℝ) / 2) ≤ Real.exp (-(h : ℝ) * (E₀ - E) ^ 2 / 2) ∧
      Real.exp (-(h : ℝ) * (E₀ - E) ^ 2 / 2) ≤ 1 := by
  constructor
  · apply Real.exp_le_exp.mpr
    linarith
  · apply Real.exp_le_one_iff.mpr
    have hnonneg : 0 ≤ (h : ℝ) * (E₀ - E) ^ 2 := by positivity
    linarith

/-- Above half the gap, a Gaussian weight suppresses the energy: for `x ≥ Δ / 2` and `h Δ² ≥ 4`,
`x exp (-h x²) ≤ (Δ / 2) exp (-h Δ² / 4)`. -/
private theorem mul_exp_neg_mul_sq_le {h Δ x : ℝ} (hΔ : 0 < Δ) (hh : 4 ≤ h * Δ ^ 2)
    (hx : Δ / 2 ≤ x) :
    x * Real.exp (-(h * x ^ 2)) ≤ Δ / 2 * Real.exp (-(h * Δ ^ 2 / 4)) := by
  have hx1 : x = Δ / 2 * (2 * x / Δ) := by field_simp
  set s : ℝ := 2 * x / Δ
  have hs : 1 ≤ s := (one_le_div hΔ).mpr (by linarith)
  have hsexp : s ≤ Real.exp (h * Δ ^ 2 / 4 * (s ^ 2 - 1)) := by
    refine (by linarith [Real.add_one_le_exp (s - 1)] : s ≤ Real.exp (s - 1)).trans
      (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_nonneg (by linarith : 0 ≤ h * Δ ^ 2 / 4 - 1) (by nlinarith : 0 ≤ s ^ 2 - 1)]
  calc x * Real.exp (-(h * x ^ 2))
      = Δ / 2 * (s * Real.exp (-(h * (Δ / 2 * s) ^ 2))) := by rw [hx1]; ring
    _ ≤ Δ / 2 * (Real.exp (h * Δ ^ 2 / 4 * (s ^ 2 - 1)) *
          Real.exp (-(h * (Δ / 2 * s) ^ 2))) := by gcongr
    _ = Δ / 2 * Real.exp (-(h * Δ ^ 2 / 4)) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- **Energy after the Gaussian filter** (Huang, arXiv:1406.6355v6, Lemma 18). Let `Γ` be the
ground vector of `H` with energy `E₀` and gap `Δ`, let `Φ` be a unit vector with
`|⟨Γ, Φ⟩| ≥ 19/20`, and let the variance be `h = q / Δ²` with `q = 4 log (1 / η) + 24` and
`0 < η ≤ 1`. If `|E₀ - E| ≤ Δ / √q`, the normalized filtered vector `φ` has energy at most
`E₀ + η Δ / 100`. The filter centred at `E` is the Gaussian integral of eq. (19). -/
theorem re_inner_normalized_gaussianIntertwiner_le (h : ℝ≥0) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {E₀ Δ E η : ℝ} {Γ Φ : EuclideanSpace ℂ n} (hΓ : ‖Γ‖ = 1)
    (hHΓ : H *ᵥ WithLp.ofLp Γ = (E₀ : ℂ) • WithLp.ofLp Γ)
    (hgap : (H - (E₀ : ℂ) • 1 - (Δ : ℂ) •
      (1 - vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ)))).PosSemidef)
    (hΔ : 0 < Δ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hh : (h : ℝ) * Δ ^ 2 = 4 * Real.log (1 / η) + 24) (hE : (h : ℝ) * (E₀ - E) ^ 2 ≤ 1)
    (hΦ : ‖Φ‖ = 1) (hover : 19 / 20 ≤ ‖⟪Γ, Φ⟫_ℂ‖) :
    let y := toEuclideanLin (GaussianFilter.gaussianIntertwiner h (H - (E : ℂ) • 1) 0 1) Φ
    1 / 2 ≤ ‖y‖ ∧
      (⟪‖y‖⁻¹ • y, toEuclideanLin H (‖y‖⁻¹ • y)⟫_ℂ).re ≤ E₀ + η * Δ / 100 := by
  intro y
  let f : ℝ → ℝ := fun x ↦ Real.exp (-(h : ℝ) * (x - E) ^ 2 / 2)
  have hcont (φ : ℝ → ℝ) : ContinuousOn φ (spectrum ℝ H) := H.finite_real_spectrum.continuousOn φ
  have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rwa [le_div_iff₀ hη0, one_mul])
  have hy : y = toEuclideanLin (cfc f H) Φ := by
    simp only [y, gaussianIntertwiner_shift_eq_cfc h hH E, f]
  have hF : (cfc f H).IsHermitian := cfc_predicate f H
  -- The energy estimate is within half the gap.
  have hEhalf : |E₀ - E| ≤ Δ / 2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h1 : (24 : ℝ) * (E₀ - E) ^ 2 ≤ Δ ^ 2 := by
      calc (24 : ℝ) * (E₀ - E) ^ 2 ≤ (h * Δ ^ 2) * (E₀ - E) ^ 2 := by
            rw [hh]; gcongr; linarith
        _ = Δ ^ 2 * (h * (E₀ - E) ^ 2) := by ring
        _ ≤ Δ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hE
    nlinarith [sq_nonneg Δ]
  -- The norm: the ground component survives.
  have hynorm : 1 / 2 ≤ ‖y‖ := by
    have hFΓ : toEuclideanLin (cfc f H) Γ = (f E₀ : ℂ) • Γ := by
      apply WithLp.ofLp_injective 2
      exact cfc_mulVec_of_mulVec_eq_smul hH f hHΓ
    have hinner : ⟪Γ, y⟫_ℂ = (f E₀ : ℂ) * ⟪Γ, Φ⟫_ℂ := by
      rw [hy, ← (isSymmetric_toEuclideanLin_iff.mpr hF) Γ Φ, hFΓ, inner_smul_left,
        Complex.conj_ofReal]
    have hf := (gaussian_ground_amplitude_bounds h hE).1
    have hexp : (10 : ℝ) / 19 ≤ Real.exp (-(1 : ℝ) / 2) := by
      have := Real.add_one_le_exp (-(1 : ℝ) / 8)
      calc (10 : ℝ) / 19 ≤ (-(1 : ℝ) / 8 + 1) ^ 4 := by norm_num
        _ ≤ Real.exp (-(1 : ℝ) / 8) ^ 4 := pow_le_pow_left₀ (by norm_num) this 4
        _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
    calc (1 : ℝ) / 2 = 10 / 19 * (19 / 20) := by norm_num
      _ ≤ f E₀ * ‖⟪Γ, Φ⟫_ℂ‖ := mul_le_mul (hexp.trans hf) hover (by norm_num) (Real.exp_pos _).le
      _ = ‖⟪Γ, y⟫_ℂ‖ := by
          rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ ‖y‖ := by simpa [hΓ] using norm_inner_le_norm (𝕜 := ℂ) Γ y
  refine ⟨hynorm, ?_⟩
  -- The energy: `(x - E₀) f(x)²` is at most `Δ exp (-h Δ² / 4)` on the spectrum.
  set c : ℝ := Δ * Real.exp (-((h : ℝ) * Δ ^ 2 / 4))
  have hc : 0 ≤ c := by positivity
  have hpt : ∀ x ∈ spectrum ℝ H, f x * (x - E₀) * f x ≤ c := by
    intro x hx
    obtain ⟨k, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hx
    set l := hH.eigenvalues k with hl
    have hff (x : ℝ) : f x * f x = Real.exp (-((h : ℝ) * (x - E) ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_right_comm, hff]
    rcases hl ▸ GaussianFilter.eigenvector_ground_or_gap hH hΓ hHΓ hgap hΔ k with
      ⟨hground, -⟩ | ⟨henergy, -⟩
    · rw [hground, sub_self, mul_zero]; exact hc
    · have h1 := abs_le.mp hEhalf
      have h2 : l - E₀ ≤ 2 * (l - E) := by linarith [h1.1, h1.2]
      have h3 := mul_exp_neg_mul_sq_le (h := h) (x := l - E) hΔ (by rw [hh]; linarith)
        (by linarith [h1.1, h1.2])
      calc _ ≤ Real.exp (-((h : ℝ) * (l - E) ^ 2)) * (2 * (l - E)) := by gcongr
        _ = 2 * ((l - E) * Real.exp (-((h : ℝ) * (l - E) ^ 2))) := by ring
        _ ≤ 2 * (Δ / 2 * Real.exp (-((h : ℝ) * Δ ^ 2 / 4))) := by gcongr
        _ = c := by ring
  have henergy : (⟪y, toEuclideanLin H y⟫_ℂ).re - E₀ * ‖y‖ ^ 2 ≤ c := by
    have hmat : cfc f H * (H - (E₀ : ℂ) • 1) * cfc f H =
        cfc (fun x ↦ f x * (x - E₀) * f x) H := by
      have hsub : H - (E₀ : ℂ) • 1 = cfc (fun x : ℝ ↦ x - E₀) H := by
        rw [_root_.cfc_sub _ _ H (hcont _) (hcont _), cfc_id' ℝ H hH.isSelfAdjoint,
          _root_.cfc_const E₀ H hH.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
      rw [hsub, ← _root_.cfc_mul _ _ H (hcont _) (hcont _),
        ← _root_.cfc_mul _ _ H (hcont _) (hcont _)]
    have hle : cfc (fun x ↦ f x * (x - E₀) * f x) H ≤ algebraMap ℝ (Matrix n n ℂ) c :=
      cfc_le_algebraMap _ c H hpt (hcont _) hH.isSelfAdjoint
    have hpos := (isPositive_toEuclideanLin_iff.mpr (Matrix.le_iff.mp hle)).re_inner_nonneg_right Φ
    have hquad : ⟪Φ, toEuclideanLin (cfc f H * (H - (E₀ : ℂ) • 1) * cfc f H) Φ⟫_ℂ =
        ⟪y, toEuclideanLin H y⟫_ℂ - (E₀ : ℂ) * ⟪y, y⟫_ℂ := by
      have hsym := isSymmetric_toEuclideanLin_iff.mpr hF
      have hcomp : toEuclideanLin (cfc f H * (H - (E₀ : ℂ) • 1) * cfc f H) Φ =
          toEuclideanLin (cfc f H) (toEuclideanLin (H - (E₀ : ℂ) • 1) y) := by
        rw [hy]
        apply WithLp.ofLp_injective 2
        simp [mulVec_mulVec, mul_assoc]
      rw [hcomp, ← hsym, ← hy, map_sub, LinearMap.sub_apply, inner_sub_right, map_smul,
        LinearMap.smul_apply, inner_smul_right, toLpLin_one, LinearMap.id_apply]
    rw [← hmat, map_sub, LinearMap.sub_apply, inner_sub_right, hquad, RCLike.re_to_complex,
      Algebra.algebraMap_eq_smul_one, inner_self_eq_norm_sq_to_K] at hpos
    have hcΦ : (⟪Φ, toEuclideanLin (c • (1 : Matrix n n ℂ)) Φ⟫_ℂ).re = c := by
      rw [← Complex.coe_smul, map_smul, LinearMap.smul_apply, inner_smul_right, toLpLin_one,
        LinearMap.id_apply, inner_self_eq_norm_sq_to_K, hΦ]
      simp
    have hr : ((E₀ : ℂ) * ((‖y‖ : ℂ)) ^ 2).re = E₀ * ‖y‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [Complex.sub_re, Complex.sub_re, hcΦ] at hpos
    have hr' : ((E₀ : ℂ) * ((‖y‖ : ℝ) : ℂ) ^ 2).re = E₀ * ‖y‖ ^ 2 := hr
    simp only [Complex.coe_algebraMap] at hpos
    linarith [hr']
  -- Numbers: `4 exp (-q / 4) = 4 η exp (-6) ≤ η / 100`.
  have hcη : 4 * c ≤ η * Δ / 100 := by
    have he6 : Real.exp (-6) ≤ 1 / 400 := by
      rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have := Real.exp_one_gt_d9
      calc (400 : ℝ) ≤ 2.7182818283 ^ 6 := by norm_num
        _ ≤ Real.exp 1 ^ 6 := by gcongr
        _ = Real.exp 6 := by rw [← Real.exp_natCast_mul]; norm_num
    have hce : c = Δ * (η * Real.exp (-6)) := by
      simp only [c]
      rw [hh, show -((4 * Real.log (1 / η) + 24) / 4) = Real.log η + -6 by
        rw [one_div, Real.log_inv]; ring, Real.exp_add, Real.exp_log hη0]
    rw [hce]
    calc 4 * (Δ * (η * Real.exp (-6))) ≤ 4 * (Δ * (η * (1 / 400))) := by gcongr
      _ = _ := by ring
  have hy0 : 0 < ‖y‖ := by linarith
  have hscale : (⟪‖y‖⁻¹ • y, toEuclideanLin H (‖y‖⁻¹ • y)⟫_ℂ).re =
      (‖y‖ ^ 2)⁻¹ * (⟪y, toEuclideanLin H y⟫_ℂ).re := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, inner_smul_left, inner_smul_right]
    simp [Complex.mul_re, sq, mul_assoc]
  have hquarter : 1 / 4 ≤ ‖y‖ ^ 2 := by nlinarith
  rw [hscale, inv_mul_eq_div, div_le_iff₀ (by positivity), add_mul]
  have : 0 ≤ (η * Δ / 100) * (‖y‖ ^ 2 - 1 / 4) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

end GaussianFilter
