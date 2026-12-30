/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.Band
import QICLean.Analysis.Order.LowEnergyPerturbation
import QICLean.Algebra.Combinatorics.ZModCyclicSums
import Mathlib.Tactic.Linarith

/-!
# Bond spectral weights at the spin-wave threshold

For a positive-energy eigenstate normalized to have energy expectation
one, apply a real Fourier mode of the bonds, then measure the energy
in an arbitrary eigenbasis. Averaging intensities over choices of origin
makes the result independent of an origin or a translation symmetry.
The mass at each frequency is within O(η/g) of the spin-wave energy.
The second moment around that energy transfer is O(η/g) times the
spin-wave energy, uniformly in system size and window length.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open Real Finset ZMod ZModCyclicSums

namespace ProjectionGeometry.SpinWave

variable {N k : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*} [Fintype ι] {h : ZMod N → E →ₗ[ℂ] E} {μ η : ℝ}

/-- Parseval for real Hartley modes with vector coefficients. -/
theorem hartley_parseval (v : ZMod N → E) :
    ∑ j, ‖wave (hartley j) v‖ ^ 2 = (N : ℝ) * ∑ i, ‖v i‖ ^ 2 := by
  simp only [wave_norm_sq]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  simp only [← sum_mul, hartley_orthogonal, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]

/-- A real Fourier excitation with frequency j and choice of origin s. -/
def bondMode (h : ZMod N → E →ₗ[ℂ] E) (u : E) (j s : ZMod N) : E :=
  wave (hartley j) fun i ↦ h (s + i) u

/-- Spectral weight of all single bonds at a basis vector. -/
def bondWeight (h : ZMod N → E →ₗ[ℂ] E) (u : E) (b : OrthonormalBasis ι ℂ E) (α : ι) : ℝ :=
  ∑ i, ‖b.repr (h i u) α‖ ^ 2

/-- The spectral weight at a real Fourier mode, averaged over the origin. -/
def structureFactor (h : ZMod N → E →ₗ[ℂ] E) (u : E) (b : OrthonormalBasis ι ℂ E)
    (j : ZMod N) (α : ι) : ℝ :=
  (∑ s, ‖b.repr (bondMode h u j s) α‖ ^ 2) / N

theorem structureFactor_nonneg (h : ZMod N → E →ₗ[ℂ] E) (u : E)
    (b : OrthonormalBasis ι ℂ E) (j : ZMod N) (α : ι) :
    0 ≤ structureFactor h u b j α := by
  unfold structureFactor
  positivity

/-- The average over frequencies recovers the single-bond response exactly. -/
theorem sum_structureFactor (h : ZMod N → E →ₗ[ℂ] E) (u : E)
    (b : OrthonormalBasis ι ℂ E) (α : ι) :
    ∑ j, structureFactor h u b j α = (N : ℝ) * bondWeight h u b α := by
  have he (s : ZMod N) : ∑ j, ‖b.repr (bondMode h u j s) α‖ ^ 2 =
      (N : ℝ) * bondWeight h u b α := by
    have ha (j : ZMod N) : b.repr (bondMode h u j s) α =
        wave (hartley j) (fun i ↦ b.repr (h (s + i) u) α) := by
      simp only [bondMode, wave, map_sum, _root_.map_smul, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply]
    simp only [ha, hartley_parseval, bondWeight, add_comm s]
    rw [sum_comp_addRight (fun i ↦ ‖b.repr (h i u) α‖ ^ 2) s]
  unfold structureFactor
  rw [← sum_div, sum_comm]
  simp only [he, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne N)

private theorem sum_structureFactor_eq (u : E) (b : OrthonormalBasis ι ℂ E) (j : ZMod N) :
    ∑ α, structureFactor h u b j α = (∑ s, ‖bondMode h u j s‖ ^ 2) / N := by
  unfold structureFactor
  rw [← sum_div, sum_comm]
  simp only [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]

private theorem weighted_structureFactor_eq (u : E) (b : OrthonormalBasis ι ℂ E)
    (a : ι → ℝ) (he : ∀ α, (∑ i, h i) (b α) = (a α : ℂ) • b α) (t : ℝ) (j : ZMod N) :
    ∑ α, (a α - t) ^ 2 * structureFactor h u b j α =
      (∑ s, ‖(∑ i, h i) (bondMode h u j s) - (t : ℂ) • bondMode h u j s‖ ^ 2) / N := by
  simp only [structureFactor, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun s _ ↦ ?_
  erw [b.sub_smul_eq_repr_symm_of_eigen a he t, b.norm_sq_repr_symm]
  simp only [norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]

variable [FiniteDimensional ℂ E]

/-- **Quantitative structure factor.** The intensity and the second moment
of the energy transfer are controlled separately, for each frequency. -/
theorem Chain.structure_factor (p : Chain h) (hk : 2 ≤ k) (hN : 2 * k ≤ N)
    (hsmall : 8 * η ≤ intervalGapThreshold k)
    (gap : ∀ s y, (intervalGapThreshold k - η) * (⟪cyclicWindowSum h k s y, y⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s y, cyclicWindowSum h k s y⟫_ℂ).re)
    (hμ : 0 < μ) (hlow : μ ≤ η)
    {u : E} (hu : (∑ i, h i) u = (μ : ℂ) • u) (h1 : (⟪(∑ i, h i) u, u⟫_ℂ).re = 1)
    (b : OrthonormalBasis ι ℂ E) (a : ι → ℝ)
    (he : ∀ α, (∑ i, h i) (b α) = (a α : ℂ) • b α) (j : ZMod N) :
    let ρ := 256 * √(η / intervalGapThreshold k)
    let ν := cycleEnergy j
    |(∑ α, structureFactor h u b j α) - ν| ≤ 5 * ρ ^ 2 ∧
    ∑ α, (a α - (μ + ν)) ^ 2 * structureFactor h u b j α ≤ 520 * ρ ^ 2 * ν := by
  obtain ⟨_, hs, g, x, F, hw, hm, hv, htot, _⟩ := p.critical_mode hk hN hsmall gap hμ hlow hu h1
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let v := wave (hartley j) (fun i ↦ g i x)
  have ha (s : ZMod N) : v s = bondMode h u j s := by
    simp only [v, wave, bondMode, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, hv]
  have m := CycleMode.hartley j
  have hmass := hw.wave_mass hm.toDilute (by omega) hμ.le m (cycleEnergy_mem j)
  have hr := hm.wave_residual (by omega) hw.eigen m
  dsimp only at hr ⊢
  rw [hartley_norm_sq, PiLp.norm_sq_eq_of_L2] at hmass hr
  constructor
  · rw [sum_structureFactor_eq, div_sub' hn.ne', abs_div, abs_of_pos hn, div_le_iff₀ hn,
      mul_comm (N : ℝ) (cycleEnergy j)]
    simp only [← ha]
    exact hmass.trans (mul_le_mul_of_nonneg_right (by linarith only [hs]) hn.le)
  rw [weighted_structureFactor_eq _ b a he, div_le_iff₀ hn]
  simp only [PiLp.sub_apply, PiLp.smul_apply, htot] at hr
  simp only [← ha]
  exact hr

end ProjectionGeometry.SpinWave
