/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Spectral.Gap.SpinWave.CyclicCriterion
public import QICLean.Spectral.Gap.SpinWave.Packet
import QICLean.Spectral.Eigenvalue.Residual
import QICLean.Spectral.Gap.PositiveSquareGap
import Mathlib.Tactic.Linarith

/-!
# Spectral filling at the critical local gap

Fix the window length. If all windows have gaps within `η` of the spin-wave
threshold from below, an eigenvalue in `(0,η]` forces the spectrum to meet
every `δ`-neighborhood in `[0,2]`, for sufficiently small `η` and long enough
rings. The bounds are simultaneous over all target energies and all chains.

There is no translation invariance hypothesis. The statement is about the
finite-volume spectra and does not assert a momentum decomposition.
-/

@[expose] public section

open scoped InnerProductSpace
open Real LinearMap

namespace ProjectionGeometry.SpinWave

universe u

variable {N k K L : ℕ} [NeZero N] {E : Type u} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {h : ZMod N → E →ₗ[ℂ] E}
  {δ ε ρ μ ν η : ℝ}

private theorem exists_phase (hν : 0 ≤ ν) (hν' : ν ≤ 2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ 1 - z.re = ν := by
  let θ := arccos (1 - ν)
  refine ⟨Complex.exp (θ * Complex.I), Complex.norm_exp_ofReal_mul_I θ, ?_⟩
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im]
  unfold θ
  rw [cos_arccos (by linarith) (by linarith)]
  ring

omit [FiniteDimensional ℂ E] in
private theorem packet_residual {H : E →ₗ[ℂ] E} {y : E}
    (hδ : 0 < δ) (hν : δ / 2 ≤ ν) (hν' : ν ≤ 2)
    (hL : (3 + 2 * (3 / δ)) * (3 / δ) < L * (δ / 8) ^ 2)
    (hr : ‖H y - (ν : ℂ) • y‖ ≤ 3) (he : L * (ν / 4) ^ 2 ≤ (⟪H y, y⟫_ℂ).re) :
    ‖H y - (ν : ℂ) • y‖ < δ * ‖y‖ := by
  by_contra! hn
  have hy : ‖y‖ ≤ 3 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hhy : ‖H y‖ ≤ 3 + 2 * (3 / δ) := by
    have h1 := norm_le_norm_add_norm_sub ((ν : ℂ) • y) (H y)
    rw [norm_sub_rev, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ ν)] at h1
    linarith only [h1, hr, mul_le_mul hν' hy (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
  have he' := he.trans ((re_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul hhy hy (norm_nonneg _) (by positivity)))
  exact hL.not_ge ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ δ / 8) (by linarith : δ / 8 ≤ ν / 4) 2)
    (Nat.cast_nonneg L)).trans he')

/-- **Quantitative spectral filling.** A low-lying eigenvector with the indicated
critical-window bounds gives a `δ`-net of `[0,2]` in the spectrum. The three
parameters `L`, `ρ` and `ε` can be chosen successively, independently of the
ring and its Hilbert space. -/
theorem Chain.spectral_band (p : Chain h) (hk : 2 ≤ k) (hδ : 0 < δ)
    (hL : (3 + 2 * (3 / δ)) * (3 / δ) < L * (δ / 8) ^ 2)
    (hρ : ρ ≤ 1 / 2) (hLρ : (L + 2 : ℝ) * ρ ≤ δ / 8)
    (hε : (1 + 2 * (k : ℝ) ^ 2 * (k + 1)) * ε ≤ ρ)
    (hη : η ≤ ε) (hηδ : η ≤ δ / 2) (hsmall : 8 * η ≤ threshold k)
    (herr : 6 * k * (k + 1 : ℝ) ^ 4 * η ≤ threshold k ^ 2 * ε ^ 2)
    (hN : 2 * max k (L + 3) ≤ N)
    (gap : ∀ s y, (threshold k - η) * (⟪cyclicWindowSum h k s y, y⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s y, cyclicWindowSum h k s y⟫_ℂ).re)
    (hμ : 0 < μ) (hlow : μ ≤ η) (hev : Module.End.HasEigenvalue (∑ i, h i) (μ : ℂ)) :
    ∀ ν ∈ Set.Icc (0 : ℝ) 2, ∃ ξ : ℝ, Module.End.HasEigenvalue (∑ i, h i) (ξ : ℂ) ∧
      |ξ - ν| < δ := by
  intro ν hν
  obtain ⟨hν0, hν2⟩ := Set.mem_Icc.mp hν
  rcases le_total ν (δ / 2) with hν | hν
  · exact ⟨μ, hev, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
  obtain ⟨g, x, F, hw, hg, hspec⟩ := p.stationary_realization gap hμ hv.2 hv.apply_eq_smul
  have hm := hw.approximateMode hk (le_max_left _ _) hN hμ.le hlow hη hsmall herr hε hg
  obtain ⟨z, hz, hdisp⟩ := exists_phase hν0 hν2
  obtain ⟨hr, he⟩ := hm.packet_bounds (le_max_right _ _) (by omega) hz hdisp hν0 hρ (by linarith)
  have hp := nonneg_iff_isPositive.mp (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hm.nonneg i)
  have hres := packet_residual hδ hν hν2 hL (hr.trans (by linarith)) he
  obtain ⟨ξ, hξ, hd⟩ := hp.isSymmetric.exists_eigenvalue_of_residual_lt hres
  exact ⟨ξ, hspec _ hξ, hd⟩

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
  obtain ⟨L, hL⟩ := exists_nat_gt ((3 + 2 * (3 / δ)) * (3 / δ) / (δ / 8) ^ 2)
  rw [div_lt_iff₀ (by positivity)] at hL
  let ρ := min (1 / 2) (δ / 8 / (L + 2 : ℝ))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hLρ : (L + 2 : ℝ) * ρ ≤ δ / 8 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  let ε := ρ / (1 + 2 * (k : ℝ) ^ 2 * (k + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have he : (1 + 2 * (k : ℝ) ^ 2 * (k + 1)) * ε ≤ ρ := by
    unfold ε
    exact (mul_div_cancel₀ _ (by positivity)).le
  let η := min (min ε (δ / 2)) (min (threshold k / 8)
    (threshold k ^ 2 * ε ^ 2 / (6 * k * (k + 1 : ℝ) ^ 4)))
  have hk0 : 0 < k := by omega
  have hg := threshold_pos hk
  have hη : 0 < η := by unfold η; positivity
  have h1 : η ≤ min ε (δ / 2) := min_le_left _ _
  have h2 : η ≤ min (threshold k / 8) (threshold k ^ 2 * ε ^ 2 / (6 * k * (k + 1 : ℝ) ^ 4)) :=
    min_le_right _ _
  obtain ⟨he', hd⟩ := le_min_iff.mp h1
  obtain ⟨hsmall, herr⟩ := le_min_iff.mp h2
  rw [le_div_iff₀ (by positivity), mul_comm] at herr
  refine ⟨η, hη, 2 * max k (L + 3), ?_⟩
  intro N _ hN V _ _ _ h p gap hv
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
  exact p.spectral_band hk hδ hL (min_le_left _ _) hLρ he he' hd (by linarith) herr hN gap hμ
    hlow hev

end ProjectionGeometry.SpinWave
