/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.AlternatingCycle
public import QICLean.Analysis.Real.CycleLaplacianFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A spectral hole at the middle of the band

If the masses alternate by `a`, the sum of projections has no spectrum in
`(1-a, 1+a)`. Anticommuting the shifted Hamiltonian with the sign of the
two sublattices gives a scalar. Meanwhile the ordinary Fourier mode, pulled
back by the diagonal rescaling, tests arbitrarily small positive gaps.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open Real LinearMap Finset
open ProjectionGeometry.SpinWave.MagneticCycle (Space)

namespace ProjectionGeometry.SpinWave.AlternatingCycle

variable {N k : ℕ} [NeZero N] {a ξ δ : ℝ}

private theorem flip_norm (x : Space N) : ‖diagonal parity x‖ = ‖x‖ := by
  have h : diagonal parity (diagonal parity x) = x := by
    ext i
    rw [diagonal_apply, diagonal_apply, ← mul_assoc, ← sq, ← Complex.ofReal_pow, parity_sq,
      Complex.ofReal_one, one_mul]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), diagonal_symmetric, h, inner_self_eq_norm_sq]

private theorem flip_laplacian (hN : Even N) (x : Space N) :
    (∑ i, MagneticCycle.bond 1 i) (diagonal parity x) +
      diagonal parity ((∑ i, MagneticCycle.bond 1 i) x) = (2 : ℂ) • diagonal parity x := by
  have hn : 2 ≤ N := by have := even_iff_two_dvd.mp hN; have := NeZero.ne N; omega
  ext i
  have hprev : parity (i - 1) = -parity i := by
    have hp := parity_next hN (i - 1)
    rw [sub_add_cancel] at hp
    rw [hp, neg_neg]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagonal_apply,
    MagneticCycle.sum_bond_apply hn (norm_one : ‖(1 : ℂ)‖ = 1), map_one, one_mul, hprev,
    parity_next hN, Complex.ofReal_neg]
  ring

/-- The anticommutator of `H - 1` and the sign of the sublattices equals `2a I`. -/
theorem anticommutator (hN : Even N) (ha : 0 ≤ a) (ha' : a < 1) (x : Space N) :
    let H := ∑ i, bond a i
    H (diagonal parity x) + diagonal parity (H x) =
      (2 : ℂ) • (diagonal parity x + (a : ℂ) • x) := by
  have hc (y : Space N) : diagonal parity (scale a y) = scale a (diagonal parity y) := by
    ext i
    simp only [scale, diagonal_apply]
    ring
  dsimp only
  rw [sum_eq hN ha ha']
  simp only [mul_apply_eq_comp]
  rw [hc, ← hc x, ← map_add, flip_laplacian hN, map_smul, ← hc]
  congr 1
  ext i
  rw [diagonal_apply, scale_sq ha ha', PiLp.add_apply, diagonal_apply, PiLp.smul_apply,
    smul_eq_mul]
  push_cast
  have hp : (parity i : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, parity_sq, Complex.ofReal_one]
  linear_combination (a : ℂ) * x i * hp

/-- Every eigenvalue stays at distance at least `a` from the middle of the band. -/
theorem spectral_hole (hN : Even N) (ha : 0 ≤ a) (ha' : a < 1)
    (hξ : Module.End.HasEigenvalue (∑ i : ZMod N, bond a i) (ξ : ℂ)) :
    a ≤ |ξ - 1| := by
  obtain ⟨x, hx⟩ := hξ.exists_hasEigenvector
  have hs := (nonneg_iff_isPositive.mp (sum_nonneg (s := univ)
    (fun (i : ZMod N) _ ↦ (chain a).nonneg i))).isSymmetric
  have he := congrArg (fun y ↦ (⟪y, x⟫_ℂ).re) (anticommutator hN ha ha' x)
  rw [inner_add_left, hs, hx.apply_eq_smul, map_smul, inner_smul_right, inner_smul_left,
    inner_smul_left, inner_add_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
    map_ofNat, Complex.add_re, Complex.re_ofReal_mul, two_mul, Complex.add_re,
    Complex.add_re, Complex.re_ofReal_mul] at he
  have hnorm : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hnorm] at he
  have he' : a * ‖x‖ ^ 2 = (ξ - 1) * (⟪diagonal parity x, x⟫_ℂ).re := by
    linarith only [he]
  have hb := (Complex.abs_re_le_norm ⟪diagonal parity x, x⟫_ℂ).trans
    (norm_inner_le_norm _ _)
  rw [flip_norm, ← sq] at hb
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hx.2) 2)
  rw [he']
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _))

omit [NeZero N] in
private theorem preimage_scale (ha : 0 ≤ a) (ha' : a < 1) (y : Space N) :
    ∃ x, scale a x = y := by
  refine ⟨WithLp.toLp 2 (fun i ↦ y i / ((√(1 + a * parity i) : ℝ) : ℂ)), ?_⟩
  ext i
  have hp := (weight_bounds ha ha' i).1
  have hz : ((√(1 + a * parity i) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  exact mul_div_cancel₀ _ hz

theorem common_ground (hN : Even N) (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ x : Space N, x ≠ 0 ∧ ∀ i : ZMod N, bond a i x = 0 := by
  let y : Space N := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  obtain ⟨x, hx⟩ := preimage_scale ha ha' y
  refine ⟨x, fun h ↦ ?_, fun i ↦ ?_⟩
  · rw [h, map_zero] at hx
    exact one_ne_zero (α := ℂ) (congrArg (fun v : Space N ↦ v 0) hx.symm)
  have hn : 2 ≤ N := by have := even_iff_two_dvd.mp hN; have := NeZero.ne N; omega
  rw [bond_eq hN ha ha', mul_apply_eq_comp, hx, mul_apply_eq_comp,
    MagneticCycle.bond_apply hn (norm_one : ‖(1 : ℂ)‖ = 1), MagneticCycle.edge_inner]
  simp [y]

private theorem scale_norm (ha : 0 ≤ a) (ha' : a < 1) (y : Space N) :
    ‖scale a y‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [scale, diagonal_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (weight_bounds ha ha' i).1.le]
  exact mul_le_mul_of_nonneg_right (weight_bounds ha ha' i).2 (sq_nonneg _)

/-- Pull back the first Fourier mode by the inverse diagonal rescaling. -/
theorem low_test (hN : Even N) (ha : 0 ≤ a) (ha' : a < 1)
    (hδ : 2 * ZMod.cycleFourierGap N < δ) :
    ∃ v : Space N, (⟪(∑ i, bond a i) v, (∑ i, bond a i) v⟫_ℂ).re <
      δ * (⟪(∑ i, bond a i) v, v⟫_ℂ).re := by
  have hn : 2 ≤ N := by have := even_iff_two_dvd.mp hN; have := NeZero.ne N; omega
  let y : Space N := WithLp.toLp 2 ZMod.stdAddChar
  let μ := ZMod.cycleFourierGap N
  have hy : y ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : Space N ↦ v 0) h
    simp [y] at h0
  have he : (∑ i, MagneticCycle.bond 1 i) y = (μ : ℂ) • y := by
    ext i
    rw [MagneticCycle.sum_bond_apply hn (norm_one : ‖(1 : ℂ)‖ = 1), map_one, one_mul,
      one_mul, add_comm (y (i - 1))]
    exact ZMod.cycleLaplacian_stdAddChar i
  obtain ⟨x, hx⟩ := preimage_scale ha ha' y
  have h1 : (∑ i, bond a i) x = scale a ((μ : ℂ) • y) := by
    rw [sum_eq hN ha ha', mul_apply_eq_comp, hx, mul_apply_eq_comp, he]
  have h2 : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h3 := scale_norm ha ha' ((μ : ℂ) • y)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h3
  refine ⟨x, ?_⟩
  rw [h1, ← RCLike.re_to_complex, inner_self_eq_norm_sq, scale_symmetric, hx, inner_smul_left,
    Complex.conj_ofReal, Complex.re_ofReal_mul, h2]
  have hp : 0 < μ := ZMod.cycleFourierGap_pos hn
  change 2 * μ < δ at hδ
  exact h3.trans_lt (by
    linarith only [mul_lt_mul_of_pos_right hδ (mul_pos hp (pow_pos (norm_pos_iff.mpr hy) 2))])

/-- **Sharp dependence on the relative local shortfall.** Fix any odd window
length and any relative shortfall `0 < r ≤ 1/8`. There are arbitrarily long
frustration-free rings of projections with an arbitrarily small global gap,
all window gaps at least `(1-r) g`, and a hole of radius `√(r/2)` around the
cycle energy one. The lower bound on length and the upper bound on the
global gap may be chosen independently of the relative shortfall. -/
theorem relative_obstruction (hk : 2 ≤ k) (ho : Odd k)
    {r : ℝ} (hr : 0 < r) (hr' : 8 * r ≤ 1) (hδ : 0 < δ) (M : ℕ) :
    let a := √(r / 2)
    ∃ N : ℕ, ∃ _ : NeZero N, M ≤ N ∧ 2 * k ≤ N ∧
      (∃ j : ℤ, 1 - cos (2 * π * j / N) = 1) ∧
      Chain (bond a : ZMod N → Space N →ₗ[ℂ] Space N) ∧
      (∃ x : Space N, x ≠ 0 ∧ ∀ i : ZMod N, bond a i x = 0) ∧
      (∀ s : ZMod N, ∀ x : Space N,
        (1 - r) * intervalGapThreshold k * (⟪cyclicWindowSum (bond a) k s x, x⟫_ℂ).re ≤
          (⟪cyclicWindowSum (bond a) k s x, cyclicWindowSum (bond a) k s x⟫_ℂ).re) ∧
      (∃ v : Space N, (⟪(∑ i, bond a i) v, (∑ i, bond a i) v⟫_ℂ).re <
        min δ (r * intervalGapThreshold k) * (⟪(∑ i, bond a i) v, v⟫_ℂ).re) ∧
      ∀ ξ : ℝ, Module.End.HasEigenvalue (∑ i : ZMod N, bond a i) (ξ : ℂ) →
        √(r / 2) ≤ |ξ - 1| := by
  intro a
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = r / 2 := Real.sq_sqrt (by positivity)
  have ha' : a < 1 := by nlinarith
  have hg := threshold_pos hk
  have hp : 0 < min δ (r * intervalGapThreshold k) / 2 := by positivity
  obtain ⟨N₀, h₀⟩ := Filter.eventually_atTop.mp
    (ZMod.tendsto_cycleFourierGap_zero.eventually (gt_mem_nhds hp))
  let m := M + k + N₀
  let N := 2 * (2 * m)
  have hn : 2 * k ≤ N := by unfold N m; omega
  have hN : Even N := even_two.mul_right _
  let : NeZero N := ⟨by omega⟩
  refine ⟨N, inferInstance, by unfold N m; omega, hn,
    MagneticCycle.center_frequency (by omega) rfl (even_two.mul_right m), chain a,
    common_ground hN ha ha', ?_, low_test hN ha ha' ?_, fun _ ↦ spectral_hole hN ha ha'⟩
  · have h := window_gap hk ho (by omega) hN ha ha'
    rwa [show 2 * a ^ 2 = r by linarith] at h
  linarith only [h₀ N (by unfold N m; omega)]

end ProjectionGeometry.SpinWave.AlternatingCycle
