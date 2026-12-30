/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.Stationary
public import QICLean.Spectral.Gap.SpinWave.ModeResidual
public import QICLean.Analysis.Real.CycleHartley
import QICLean.Spectral.Gap.PositiveSquareGap
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith

/-!
# Spectral filling at the critical local gap

If all windows have gaps at least the spin-wave threshold g minus η and
the global positive gap is at most η, each spin-wave energy lies within
6400 √(η/g) of the spectrum. Every point of [0,2] then lies within π/N
plus this error of a finite-volume eigenvalue, uniformly in window size.

There is no translation invariance hypothesis. The result concerns energies
and does not assign a momentum to an eigenvector of the Hamiltonian.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open Real LinearMap Finset

namespace ProjectionGeometry.SpinWave

universe u

variable {N k : ℕ} [NeZero N] {E : Type u} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {h : ZMod N → E →ₗ[ℂ] E}
  {δ ε ρ μ ν η : ℝ}

/-- The real Hartley modes have the spin-wave dispersion. -/
theorem CycleMode.hartley (j : ZMod N) : CycleMode (ZMod.hartley j) (ZMod.cycleEnergy j) :=
  ⟨by rw [ZMod.hartley_norm_sq]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N),
    ZMod.hartley_equation j⟩

/-- The cosine dispersion on the cycle comes within π/N of every energy in [0,2]. -/
theorem exists_cycle_energy_near (N : ℕ) [NeZero N] (hν : ν ∈ Set.Icc (0 : ℝ) 2) :
    ∃ j : ℤ, |1 - cos (2 * π * j / N) - ν| ≤ π / N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let θ := arccos (1 - ν)
  let r := θ * N / (2 * π)
  have ht : cos θ = 1 - ν := cos_arccos (by linarith [hν.2]) (by linarith [hν.1])
  refine ⟨round r, ?_⟩
  rw [show 1 - cos (2 * π * round r / N) - ν = cos θ - cos (2 * π * round r / N)
    by rw [ht]; ring]
  refine (abs_cos_sub_cos_le _ _).trans ?_
  rw [show θ - 2 * π * round r / N = (2 * π / N) * (r - round r) by
    unfold r
    field_simp, abs_mul, abs_of_pos (by positivity : 0 < 2 * π / N)]
  exact (mul_le_mul_of_nonneg_left (abs_sub_round _) (by positivity)).trans_eq (by ring)

/-- A stationary family of approximate spin waves on the sum over translates.
The formula in each component identifies the physical vectors before averaging. -/
theorem Chain.critical_mode (p : Chain h) (hk : 2 ≤ k) (hN : 2 * k ≤ N)
    (hsmall : 8 * η ≤ intervalGapThreshold k)
    (gap : ∀ s y, (intervalGapThreshold k - η) * (⟪cyclicWindowSum h k s y, y⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s y, cyclicWindowSum h k s y⟫_ℂ).re)
    (hμ : 0 < μ) (hlow : μ ≤ η)
    {u : E} (hu : (∑ i, h i) u = (μ : ℂ) • u) (h1 : (⟪(∑ i, h i) u, u⟫_ℂ).re = 1) :
    let ρ := 256 * √(η / intervalGapThreshold k)
    μ ≤ ρ ∧ μ ≤ ρ ^ 2 ∧
    ∃ g : ZMod N → PiLp 2 (fun _ : ZMod N ↦ E) →ₗ[ℂ] PiLp 2 (fun _ : ZMod N ↦ E), ∃ x F,
      Moments g x 1 μ F ∧ ApproximateMode g x ρ ∧
      (∀ i s, g i x s = h (s + i) u) ∧ (∀ y s, (∑ i, g i) y s = (∑ i, h i) (y s)) ∧
      ∀ z : ℂ, Module.End.HasEigenvalue (∑ i, g i) z → Module.End.HasEigenvalue (∑ i, h i) z := by
  have hη := hμ.trans_le hlow
  have hg := threshold_pos hk
  have hg' : intervalGapThreshold k ≤ 2 := by
    unfold intervalGapThreshold
    linarith [neg_one_le_cos (π / (k + 1 : ℝ))]
  let ε := 256 * √(η / intervalGapThreshold k)
  have herr : 65536 * η ≤ intervalGapThreshold k * ε ^ 2 := by
    unfold ε
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp; norm_num)
  have hsq : η ≤ ε ^ 2 := by
    linarith only [herr, hη, mul_le_mul_of_nonneg_right hg' (sq_nonneg ε)]
  have hε : η ≤ ε := by
    apply le_of_sq_le_sq _ (by unfold ε; positivity)
    nlinarith
  obtain ⟨g, x, F, hw, hs, hgap, hv, htot, hspec⟩ := p.stationary_realization gap hu h1
  have hm := hw.approximateMode hs hk hN hμ.le hlow (hη.le.trans hε) hsmall herr hgap
  exact ⟨hlow.trans hε, hlow.trans hsq,
    g, x, F, hw, hm, hv, htot, hspec⟩

/-- **Spectral inclusion of the entire discrete dispersion.** Every cycle frequency
has an energy within a constant times the square root of the relative gap deficit
of a true eigenvalue, independently of the window and ring lengths. -/
theorem Chain.cycle_spectrum (p : Chain h) (hk : 2 ≤ k) (hN : 2 * k ≤ N)
    (hsmall : 8 * η ≤ intervalGapThreshold k)
    (gap : ∀ s y, (intervalGapThreshold k - η) * (⟪cyclicWindowSum h k s y, y⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s y, cyclicWindowSum h k s y⟫_ℂ).re)
    (hμ : 0 < μ) (hlow : μ ≤ η) (hev : Module.End.HasEigenvalue (∑ i, h i) (μ : ℂ))
    (j : ℤ) :
    ∃ ξ : ℝ, Module.End.HasEigenvalue (∑ i, h i) (ξ : ℂ) ∧
      |ξ - (1 - cos (2 * π * j / N))| < 6400 * √(η / intervalGapThreshold k) := by
  obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
  have he := hv.apply_eq_smul
  let e := (⟪(∑ i, h i) v, v⟫_ℂ).re
  have he0 : 0 < e := re_inner_pos_of_apply_eq_smul hμ hv.2 he
  let a := (Real.sqrt e)⁻¹
  let u := (a : ℂ) • v
  have hu : (∑ i, h i) u = (μ : ℂ) • u := by
    unfold u
    rw [map_smul, he, smul_comm]
  have h1 : (⟪(∑ i, h i) u, u⟫_ℂ).re = 1 := by
    unfold u
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    change a * (a * e) = 1
    unfold a
    rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt he0.le, inv_mul_cancel₀ he0.ne']
  obtain ⟨hμρ, _, g, x, F, hw, hm, _, _, hspec⟩ :=
    p.critical_mode hk hN hsmall gap hμ hlow hu h1
  obtain ⟨ξ, hξ, hd⟩ := hw.mode_energy hm (by omega) (hμ.trans_le hμρ) hμ.le hμρ
    (CycleMode.hartley (j : ZMod N)) (ZMod.cycleEnergy_mem _).1 (ZMod.cycleEnergy_mem _).2
  rw [ZMod.cycleEnergy_intCast] at hd
  exact ⟨ξ, hspec _ hξ, hd.trans_eq (by ring)⟩

/-- **Quantitative filling of the spin-wave band.** In a ring of length N the
continuum dispersion costs only π/N in addition to the discrete-mode error. -/
theorem Chain.spectral_band (p : Chain h) (hk : 2 ≤ k) (hN : 2 * k ≤ N)
    (hsmall : 8 * η ≤ intervalGapThreshold k)
    (gap : ∀ s y, (intervalGapThreshold k - η) * (⟪cyclicWindowSum h k s y, y⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s y, cyclicWindowSum h k s y⟫_ℂ).re)
    (hv : ∃ v : E, (⟪(∑ i, h i) v, (∑ i, h i) v⟫_ℂ).re < η * (⟪(∑ i, h i) v, v⟫_ℂ).re) :
    ∀ ν ∈ Set.Icc (0 : ℝ) 2, ∃ ξ : ℝ, Module.End.HasEigenvalue (∑ i, h i) (ξ : ℂ) ∧
      |ξ - ν| < 6400 * √(η / intervalGapThreshold k) + π / N := by
  obtain ⟨v, hv⟩ := hv
  have hp := nonneg_iff_isPositive.mp (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ p.nonneg i)
  have hex : ∃ μ : ℝ, 0 < μ ∧ μ ≤ η ∧ Module.End.HasEigenvalue (∑ i, h i) (μ : ℂ) := by
    by_contra! hn
    apply hv.not_ge
    apply hp.quadraticForm_sq_ge_of_pos_eigenvectors
    intro μ hμ y hy he
    exact le_of_not_ge fun hle ↦ hn μ hμ hle
      (Module.End.hasEigenvalue_of_hasEigenvector (x := y)
        ⟨Module.End.mem_eigenspace_iff.mpr he, hy⟩)
  obtain ⟨μ, hμ, hlow, hev⟩ := hex
  intro ν hν
  obtain ⟨j, hj⟩ := exists_cycle_energy_near N hν
  obtain ⟨ξ, hξ, hd⟩ := p.cycle_spectrum hk hN hsmall gap hμ hlow hev j
  exact ⟨ξ, hξ, (abs_sub_le _ _ _).trans_lt (add_lt_add_of_lt_of_le hd hj)⟩

/-- **A universal spectral band at criticality.** The same relative tolerance
and minimum ring length work simultaneously for all window lengths and
all dimensions, including windows that grow with the ring. -/
theorem spectral_band_of_critical_windows (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℕ, ∀ {k N : ℕ} [NeZero N], 2 ≤ k → 2 * k ≤ N → M ≤ N →
      ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
        {h : ZMod N → V →ₗ[ℂ] V}, Chain h →
      (∀ s y, (1 - r) * intervalGapThreshold k * (⟪cyclicWindowSum h k s y, y⟫_ℂ).re ≤
        (⟪cyclicWindowSum h k s y, cyclicWindowSum h k s y⟫_ℂ).re) →
      (∃ v : V, (⟪(∑ i, h i) v, (∑ i, h i) v⟫_ℂ).re <
        r * intervalGapThreshold k * (⟪(∑ i, h i) v, v⟫_ℂ).re) →
      ∀ ν ∈ Set.Icc (0 : ℝ) 2, ∃ ξ : ℝ, Module.End.HasEigenvalue (∑ i, h i) (ξ : ℂ) ∧
        |ξ - ν| < δ := by
  let r := min (1 / 8 : ℝ) ((δ / 2 / 6400) ^ 2)
  have hr : 0 < r := by unfold r; positivity
  have hr' : 8 * r ≤ 1 := by linarith only [show r ≤ 1 / 8 from min_le_left _ _]
  have he : 6400 * √r ≤ δ / 2 := by
    rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 6400), Real.sqrt_le_iff]
    exact ⟨by positivity, min_le_right _ _⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * π / δ)
  refine ⟨r, hr, M, ?_⟩
  intro k N _ hk hkN hMN V _ _ _ h p gap hv ν hν
  have hg := threshold_pos hk
  have hsmall : 8 * (r * intervalGapThreshold k) ≤ intervalGapThreshold k := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hg.le hr'
  have hn : π / N ≤ δ / 2 := by
    have hn' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [div_le_iff₀ hn']
    linarith only [(div_lt_iff₀ hδ).mp (hM.trans_le (Nat.cast_le.mpr hMN))]
  obtain ⟨ξ, hξ, hd⟩ := p.spectral_band hk hkN hsmall (by
    rw [show intervalGapThreshold k - r * intervalGapThreshold k =
      (1 - r) * intervalGapThreshold k by ring]
    exact gap) hv ν hν
  rw [mul_div_cancel_right₀ _ hg.ne'] at hd
  exact ⟨ξ, hξ, by linarith⟩

end ProjectionGeometry.SpinWave
