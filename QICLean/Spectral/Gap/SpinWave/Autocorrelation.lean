/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.Response
import QICLean.Analysis.FunctionalCalculus.SpectralPowers
import Mathlib.Tactic.Linarith

/-!
# The response to a single bond

For every positive-energy eigenvector of energy at most η, averaged over
all bonds, the distribution of energy transfers approaches the spin-wave
measure with weight ν per frequency. Its characteristic function is the
bond autocorrelation. The error bound is uniform in volume. The input
vector is normalized by its energy expectation.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open Real Finset ZMod

namespace ProjectionGeometry.SpinWave

variable {N k : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*} [Fintype ι] {h : ZMod N → E →ₗ[ℂ] E} {μ η ε B L : ℝ}

private theorem deviation_bound (hN : 2 ≤ N) (hε : 0 < ε)
    {w : ZMod N → ι → ℝ} {e : ι → ℝ} (hw : ∀ j α, 0 ≤ w j α)
    (htot : ∑ j, ∑ α, w j α ≤ N)
    (hdev : ∀ j, ∑ α, (e α - cycleEnergy j) ^ 2 * w j α ≤ 520 * ε ^ 2 * cycleEnergy j) :
    ∑ j, ∑ α, |e α - cycleEnergy j| * w j α ≤ 23 * ε * N := by
  have hs := sum_le_sum (s := univ) fun j _ ↦ hdev j
  rw [← mul_sum, sum_cycleEnergy hN] at hs
  have hb : 46 * ε * (∑ j, ∑ α, |e α - cycleEnergy j| * w j α) ≤
      (∑ j, ∑ α, (e α - cycleEnergy j) ^ 2 * w j α) + 529 * ε ^ 2 * ∑ j, ∑ α, w j α := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ ↦ sum_le_sum fun α _ ↦ ?_
    have hi := mul_nonneg (sq_nonneg (|e α - cycleEnergy j| - 23 * ε)) (hw j α)
    rw [sub_sq, sq_abs] at hi
    linarith only [hi]
  apply le_of_mul_le_mul_left _ (show 0 < 46 * ε by positivity)
  linarith only [hb, hs, mul_le_mul_of_nonneg_left htot (sq_nonneg ε),
    mul_nonneg (sq_nonneg ε) (Nat.cast_nonneg (α := ℝ) N)]

private theorem response_at_mode {w : ι → ℝ} {e : ι → ℝ} {ν : ℝ}
    (hw : ∀ α, 0 ≤ w α) (hmass : |(∑ α, w α) - ν| ≤ 5 * ε ^ 2)
    {f : ℝ → ℂ} (hB : ‖f ν‖ ≤ B) (hL : ∀ x y, ‖f x - f y‖ ≤ L * |x - y|) :
    ‖(∑ α, (w α : ℂ) * f (e α)) - (ν : ℂ) * f ν‖ ≤
      L * (∑ α, |e α - ν| * w α) + 5 * ε ^ 2 * B := by
  rw [show (∑ α, (w α : ℂ) * f (e α)) - (ν : ℂ) * f ν =
      (∑ α, (w α : ℂ) * (f (e α) - f ν)) + (((∑ α, w α) - ν : ℝ) : ℂ) * f ν by
    simp only [mul_sub, sum_sub_distrib, Complex.ofReal_sub, Complex.ofReal_sum,
      sub_mul, sum_mul]
    ring]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) ?_)
  · rw [mul_sum]
    refine sum_le_sum fun α _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw α), ← mul_assoc,
      mul_comm _ (w α)]
    exact mul_le_mul_of_nonneg_left (hL _ _) (hw α)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul hmass hB (norm_nonneg _) (by positivity)

variable [FiniteDimensional ℂ E]

theorem Chain.bondWeight_le (p : Chain h) {u : E}
    (h1 : (⟪(∑ i, h i) u, u⟫_ℂ).re = 1) (b : OrthonormalBasis ι ℂ E) :
    ∑ α, bondWeight h u b α ≤ 1 := by
  unfold bondWeight
  rw [sum_comm, ← h1, LinearMap.sum_apply, sum_inner, Complex.re_sum]
  simp only [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
  exact sum_le_sum fun i _ ↦
    LinearMap.norm_sq_apply_le_re_inner_of_le_one (p.nonneg i) (p.le_one i) u

/-- **Universal spectral weight for a bond.** Each bounded Lipschitz probe
of the energy transfer has a spin-wave limit. Boundedness is only required
on the limiting band. The basis may be any eigenbasis of the Hamiltonian. -/
theorem Chain.bond_response (p : Chain h) (hk : 2 ≤ k) (hN : 2 * k ≤ N)
    (hsmall : 8 * η ≤ intervalGapThreshold k)
    (gap : ∀ s y, (intervalGapThreshold k - η) * (⟪cyclicWindowSum h k s y, y⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s y, cyclicWindowSum h k s y⟫_ℂ).re)
    (hμ : 0 < μ) (hlow : μ ≤ η)
    {u : E} (hu : (∑ i, h i) u = (μ : ℂ) • u) (h1 : (⟪(∑ i, h i) u, u⟫_ℂ).re = 1)
    (b : OrthonormalBasis ι ℂ E) (a : ι → ℝ)
    (he : ∀ α, (∑ i, h i) (b α) = (a α : ℂ) • b α)
    (f : ℝ → ℂ) (hB : ∀ x ∈ Set.Icc (0 : ℝ) 2, ‖f x‖ ≤ B)
    (hL0 : 0 ≤ L) (hL : ∀ x y, ‖f x - f y‖ ≤ L * |x - y|) :
    let ε := 256 * √(η / intervalGapThreshold k)
    ‖(∑ α, (bondWeight h u b α : ℂ) * f (a α - μ)) -
      (∑ j : ZMod N, (cycleEnergy j : ℂ) * f (cycleEnergy j)) / N‖ ≤
      23 * ε * L + 5 * ε ^ 2 * B := by
  let ε := 256 * √(η / intervalGapThreshold k)
  let w := structureFactor h u b
  let e := fun α ↦ a α - μ
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hε : 0 < ε := by
    have := hμ.trans_le hlow
    have := threshold_pos hk
    unfold ε
    positivity
  have hw := structureFactor_nonneg h u b
  have ht : ∑ j, ∑ α, w j α ≤ N := by
    rw [sum_comm]
    simp only [w, sum_structureFactor, ← mul_sum]
    exact mul_le_of_le_one_right hn.le (p.bondWeight_le h1 b)
  have hf := p.structure_factor hk hN hsmall gap hμ hlow hu h1 b a he
  have hd := deviation_bound (by omega : 2 ≤ N) hε (e := e) hw ht fun j ↦ by
    simpa only [e, sub_sub] using (hf j).2
  have hr (j : ZMod N) := response_at_mode (e := e) (hw j) (hf j).1
    (hB _ (cycleEnergy_mem j)) hL
  let S (j : ZMod N) := (∑ α, (w j α : ℂ) * f (e α)) - (cycleEnergy j : ℂ) * f (cycleEnergy j)
  have heq : (∑ α, (bondWeight h u b α : ℂ) * f (a α - μ)) -
      (∑ j : ZMod N, (cycleEnergy j : ℂ) * f (cycleEnergy j)) / N = (∑ j, S j) / N := by
    unfold S
    rw [sum_sub_distrib, sub_div, sum_comm]
    simp only [← sum_mul, ← Complex.ofReal_sum, w, sum_structureFactor, Complex.ofReal_mul,
      Complex.ofReal_natCast, mul_assoc, ← mul_sum, e]
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne N)]
  dsimp only
  rw [heq, norm_div, Complex.norm_natCast, div_le_iff₀ hn]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ ↦ hr j).trans ?_)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  unfold ε at hd
  linarith only [mul_le_mul_of_nonneg_left hd hL0]

/-- **Bond autocorrelation.** The Fourier transform of the transfer measure
follows the spin-wave prediction with an error linear in elapsed time. -/
theorem Chain.bond_autocorrelation (p : Chain h) (hk : 2 ≤ k) (hN : 2 * k ≤ N)
    (hsmall : 8 * η ≤ intervalGapThreshold k)
    (gap : ∀ s y, (intervalGapThreshold k - η) * (⟪cyclicWindowSum h k s y, y⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s y, cyclicWindowSum h k s y⟫_ℂ).re)
    (hμ : 0 < μ) (hlow : μ ≤ η)
    {u : E} (hu : (∑ i, h i) u = (μ : ℂ) • u) (h1 : (⟪(∑ i, h i) u, u⟫_ℂ).re = 1)
    (b : OrthonormalBasis ι ℂ E) (a : ι → ℝ)
    (he : ∀ α, (∑ i, h i) (b α) = (a α : ℂ) • b α) (t : ℝ) :
    let ε := 256 * √(η / intervalGapThreshold k)
    let phase := fun x : ℝ ↦ Complex.exp (Complex.I * ((t * x : ℝ) : ℂ))
    ‖(∑ α, (bondWeight h u b α : ℂ) * phase (a α - μ)) -
      (∑ j : ZMod N, (cycleEnergy j : ℂ) * phase (cycleEnergy j)) / N‖ ≤
      23 * ε * |t| + 5 * ε ^ 2 := by
  let phase := fun x : ℝ ↦ Complex.exp (Complex.I * ((t * x : ℝ) : ℂ))
  have hB (x : ℝ) (_ : x ∈ Set.Icc (0 : ℝ) 2) : ‖phase x‖ ≤ 1 := by
    rw [show phase x = Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) by
      unfold phase; rw [mul_comm], Complex.norm_exp_ofReal_mul_I]
  have hL (x y : ℝ) : ‖phase x - phase y‖ ≤ |t| * |x - y| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_abs, sq_abs]
    exact ConditionalMovement.SpectralPhase.phase_difference_sq_le t x y
  simpa only [phase, mul_one] using
    p.bond_response hk hN hsmall gap hμ hlow hu h1 b a he phase hB (abs_nonneg t) hL

end ProjectionGeometry.SpinWave
