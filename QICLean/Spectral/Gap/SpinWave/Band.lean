/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.CyclicCriterion
public import QICLean.Spectral.Gap.SpinWave.ModeResidual
public import QICLean.Analysis.Real.CycleLaplacianFourier
import QICLean.Spectral.Gap.PositiveSquareGap
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith

/-!
# Spectral filling at the critical local gap

Fix the window length. If all windows have gaps at least the spin-wave
threshold minus η and the global gap is at most η, each spin-wave energy
lies within a constant times √η of the spectrum. Every point of [0,2]
then lies within π/N plus this error of a finite-volume eigenvalue.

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

/-- Real parts of all cyclic characters are nonzero real modes. -/
theorem CycleMode.cosine (N : ℕ) [NeZero N] (j : ℤ) :
    CycleMode (fun i : ZMod N ↦ (ZMod.stdAddChar (i * (j : ZMod N))).re)
      (1 - cos (2 * π * j / N)) := by
  constructor
  · refine sum_pos' (fun i _ ↦ sq_nonneg _) ⟨0, mem_univ _, ?_⟩
    simp
  intro i
  have he : ZMod.stdAddChar ((i - 1) * (j : ZMod N)) + ZMod.stdAddChar ((i + 1) * (j : ZMod N)) =
      2 * (cos (2 * π * j / N) : ℂ) * ZMod.stdAddChar (i * (j : ZMod N)) := by
    rw [sub_mul, add_mul, one_mul, sub_eq_add_neg, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul, ← ZMod.stdAddChar_int_add_neg_div_two N j]
    ring
  have h := congrArg Complex.re he
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat] at h
  linarith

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

/-- Coefficient of the square root of the local and global energy tolerance. -/
def bandConstant (k : ℕ) : ℝ :=
  15 * (1 + 2 * (k : ℝ) ^ 2 * (k + 1)) * (√(6 * k * (k + 1 : ℝ) ^ 4) / threshold k)

theorem bandConstant_pos (hk : 2 ≤ k) : 0 < bandConstant k := by
  have hg := threshold_pos hk
  have hk' : 0 < k := by omega
  unfold bandConstant
  positivity

private theorem tolerance (hk : 2 ≤ k) (hη : 0 < η) (hsmall : 8 * η ≤ threshold k) :
    ∃ ε : ℝ, η ≤ ε ∧ 6 * k * (k + 1 : ℝ) ^ 4 * η ≤ threshold k ^ 2 * ε ^ 2 ∧
      15 * ((1 + 2 * (k : ℝ) ^ 2 * (k + 1)) * ε) = bandConstant k * √η := by
  have hg := threshold_pos hk
  have hg' : threshold k ≤ 2 := by
    unfold threshold
    linarith [neg_one_le_cos (π / (k + 1 : ℝ))]
  have hη' : η ≤ 1 / 4 := by linarith
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 ≤ 6 * k * (k + 1 : ℝ) ^ 4 := by
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  refine ⟨√(6 * k * (k + 1 : ℝ) ^ 4 * η) / threshold k, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hg, Real.le_sqrt (by positivity) (by positivity), mul_pow]
    have h2 : η ^ 2 * threshold k ^ 2 ≤ η ^ 2 * (2 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hg' 2) (sq_nonneg _)
    linarith only [h2, mul_le_mul_of_nonneg_right h1 hη.le,
      mul_le_mul_of_nonneg_right hη' hη.le]
  · rw [div_pow, Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)
  · rw [Real.sqrt_mul (by positivity), bandConstant]
    ring

/-- **Spectral inclusion of the entire discrete dispersion.** Every cycle frequency
has an energy within a constant times √η of a true eigenvalue of the Hamiltonian.
The bound is independent of the length of the ring. -/
theorem Chain.cycle_spectrum (p : Chain h) (hk : 2 ≤ k) (hN : 2 * k ≤ N)
    (hsmall : 8 * η ≤ threshold k)
    (gap : ∀ s y, (threshold k - η) * (⟪cyclicWindowSum h k s y, y⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s y, cyclicWindowSum h k s y⟫_ℂ).re)
    (hμ : 0 < μ) (hlow : μ ≤ η) (hev : Module.End.HasEigenvalue (∑ i, h i) (μ : ℂ))
    (j : ℤ) :
    ∃ ξ : ℝ, Module.End.HasEigenvalue (∑ i, h i) (ξ : ℂ) ∧
      |ξ - (1 - cos (2 * π * j / N))| < bandConstant k * √η := by
  obtain ⟨ε, hε, herr, he⟩ := tolerance hk (hμ.trans_le hlow) hsmall
  obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
  obtain ⟨g, x, F, hw, hg, hspec⟩ := p.stationary_realization gap hμ hv.2 hv.apply_eq_smul
  have hm := hw.approximateMode hk le_rfl hN hμ.le hlow hε hsmall herr le_rfl hg
  have hμρ : μ ≤ (1 + 2 * (k : ℝ) ^ 2 * (k + 1)) * ε := by
    have hn := hμ.trans_le (hlow.trans hε)
    exact (hlow.trans hε).trans (le_mul_of_one_le_left hn.le
      (le_add_of_nonneg_right (by positivity)))
  obtain ⟨ξ, hξ, hd⟩ := hw.mode_energy hm (by omega) (hμ.trans_le hμρ) hμ.le hμρ
    (CycleMode.cosine N j) (sub_nonneg.mpr (cos_le_one _))
    (by linarith [neg_one_le_cos (2 * π * j / N)])
  exact ⟨ξ, hspec _ hξ, hd.trans_eq he⟩

/-- **Quantitative filling of the spin-wave band.** In a ring of length N the
continuum dispersion costs only π/N in addition to the discrete-mode error. -/
theorem Chain.spectral_band (p : Chain h) (hk : 2 ≤ k) (hN : 2 * k ≤ N)
    (hsmall : 8 * η ≤ threshold k)
    (gap : ∀ s y, (threshold k - η) * (⟪cyclicWindowSum h k s y, y⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s y, cyclicWindowSum h k s y⟫_ℂ).re)
    (hv : ∃ v : E, (⟪(∑ i, h i) v, (∑ i, h i) v⟫_ℂ).re < η * (⟪(∑ i, h i) v, v⟫_ℂ).re) :
    ∀ ν ∈ Set.Icc (0 : ℝ) 2, ∃ ξ : ℝ, Module.End.HasEigenvalue (∑ i, h i) (ξ : ℂ) ∧
      |ξ - ν| < bandConstant k * √η + π / N := by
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

/-- **A universal spectral band at criticality.** Fix `k ≥ 2`. Given any tolerance
`δ > 0`, some `η > 0` and minimum length `M` work for all rings of all dimensions.
If the window gaps are at least `1 - cos (π/(k+1)) - η` while the global square
bound with constant `η` fails, every energy in `[0,2]` lies within `δ` of an
eigenvalue of the full Hamiltonian. -/
theorem spectral_band_of_critical_windows (hk : 2 ≤ k) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ, ∀ {N : ℕ} [NeZero N], M ≤ N →
      ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
        {h : ZMod N → V →ₗ[ℂ] V}, Chain h →
      (∀ s y, (threshold k - η) * (⟪cyclicWindowSum h k s y, y⟫_ℂ).re ≤
        (⟪cyclicWindowSum h k s y, cyclicWindowSum h k s y⟫_ℂ).re) →
      (∃ v : V, (⟪(∑ i, h i) v, (∑ i, h i) v⟫_ℂ).re < η * (⟪(∑ i, h i) v, v⟫_ℂ).re) →
      ∀ ν ∈ Set.Icc (0 : ℝ) 2, ∃ ξ : ℝ, Module.End.HasEigenvalue (∑ i, h i) (ξ : ℂ) ∧
        |ξ - ν| < δ := by
  have hc := bandConstant_pos hk
  have hg := threshold_pos hk
  let η := min (threshold k / 8) ((δ / 2 / bandConstant k) ^ 2)
  have hη : 0 < η := by unfold η; positivity
  have hsmall : 8 * η ≤ threshold k := by
    linarith only [show η ≤ threshold k / 8 from min_le_left _ _]
  have he : bandConstant k * √η ≤ δ / 2 := by
    rw [mul_comm, ← le_div_iff₀ hc, Real.sqrt_le_iff]
    exact ⟨by positivity, min_le_right _ _⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * π / δ)
  refine ⟨η, hη, max (2 * k) M, ?_⟩
  intro N _ hN V _ _ _ h p gap hv ν hν
  obtain ⟨hkN, hMN⟩ := max_le_iff.mp hN
  have hn : π / N ≤ δ / 2 := by
    have hn' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [div_le_iff₀ hn']
    linarith only [(div_lt_iff₀ hδ).mp (hM.trans_le (Nat.cast_le.mpr hMN))]
  obtain ⟨ξ, hξ, hd⟩ := p.spectral_band hk hkN hsmall gap hv ν hν
  exact ⟨ξ, hξ, by linarith⟩

end ProjectionGeometry.SpinWave
