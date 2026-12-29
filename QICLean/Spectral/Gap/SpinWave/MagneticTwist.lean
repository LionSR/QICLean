/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.MagneticCycle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination

/-!
# Spectral exclusion around the middle of the magnetic band

An eigenvector at energy one would have to change by a factor of −z²
every two sites. Going once around the ring bounds how close a true
eigenvalue can be to one. This tests the finite-size and square-root
terms of the spectral inclusion separately.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace ComplexConjugate
open Real LinearMap Finset

namespace ProjectionGeometry.SpinWave.MagneticCycle

variable {N : ℕ} [NeZero N] {z : ℂ}

variable {ξ θ : ℝ} {L : ℕ}

private theorem two_step (hN : 2 ≤ N) (hz : ‖z‖ = 1) {x : Space N}
    (he : (∑ i, bond z i) x = (ξ : ℂ) • x) (i : ZMod N) :
    x (i + 1 + 1) - (-z ^ 2) * x i = 2 * ((1 - ξ : ℝ) : ℂ) * z * x (i + 1) := by
  have hc : z * conj z = 1 := by rw [Complex.mul_conj', hz]; norm_num
  have h := congrArg (fun v : Space N ↦ v (i + 1)) he
  dsimp only at h
  rw [sum_bond_apply hN hz, add_sub_cancel_right, PiLp.smul_apply, smul_eq_mul] at h
  push_cast
  linear_combination -2 * z * h - x (i + 1 + 1) * hc

private theorem iterate_bound (hN : 2 ≤ N) (hz : ‖z‖ = 1) {x : Space N}
    (he : (∑ i, bond z i) x = (ξ : ℂ) • x) (i : ZMod N)
    (hi : ∀ j, ‖x j‖ ≤ ‖x i‖) (m : ℕ) :
    ‖x (i + ((2 * m : ℕ) : ZMod N)) - (-z ^ 2) ^ m * x i‖ ≤
      (2 * m : ℝ) * |ξ - 1| * ‖x i‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    let j := i + ((2 * m : ℕ) : ZMod N)
    have hs : i + ((2 * (m + 1) : ℕ) : ZMod N) = j + 1 + 1 := by
      unfold j
      rw [Nat.mul_succ, Nat.cast_add, Nat.cast_ofNat]
      ring
    rw [hs, pow_succ', mul_assoc]
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((-z ^ 2) * x j) _).trans ?_
    rw [two_step hN hz he, ← mul_sub, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_neg, norm_pow, hz, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm 1 ξ, mul_one, Complex.norm_ofNat, Nat.cast_succ]
    linarith only [ih, mul_le_mul_of_nonneg_left (hi (j + 1))
      (show 0 ≤ 2 * |ξ - 1| by positivity)]

/-- On a cycle of even length, the twist obstructs energies near one. -/
theorem twist_bound (hN : 2 ≤ N) (hL : 2 * L = N) (hz : ‖z‖ = 1)
    (he : Module.End.HasEigenvalue (∑ i : ZMod N, bond z i) (ξ : ℂ)) :
    ‖1 - (-z ^ 2) ^ L‖ ≤ N * |ξ - 1| := by
  obtain ⟨x, hx⟩ := he.exists_hasEigenvector
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j ↦ ‖x j‖) univ_nonempty
  have hp : 0 < ‖x i‖ := by
    by_contra! hn
    apply hx.2
    ext j
    exact norm_eq_zero.mp (le_antisymm ((hi j (mem_univ _)).trans hn) (norm_nonneg _))
  have h := iterate_bound hN hz hx.apply_eq_smul i (fun j ↦ hi j (mem_univ _)) L
  rw [hL, ZMod.natCast_self, add_zero,
    show x i - (-z ^ 2) ^ L * x i = (1 - (-z ^ 2) ^ L) * x i by ring, norm_mul,
    show (2 : ℝ) * L = N by exact_mod_cast hL] at h
  exact le_of_mul_le_mul_right h hp

/-- The twist creates an exclusion interval of radius at least 2θ/π. When half
the ring length is odd there is a second obstruction, independent of θ. -/
theorem dispersion_hole (hN : 2 ≤ N) (hL : 2 * L = N) (hθ : 0 ≤ θ) (hc : N * θ ≤ π / 2)
    (he : Module.End.HasEigenvalue
      (∑ i : ZMod N, bond (Complex.exp (θ * Complex.I)) i) (ξ : ℂ)) :
    2 / π * θ ≤ |ξ - 1| ∧ (Odd L → 1 ≤ N * |ξ - 1|) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h := twist_bound hN hL (Complex.norm_exp_ofReal_mul_I θ) he
  rw [neg_pow, ← pow_mul, hL, ← Complex.exp_natCast_mul, ← mul_assoc,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin] at h
  have heven : (-1 : ℂ) ^ L = 1 ∨ (-1 : ℂ) ^ L = -1 := by
    rcases Nat.even_or_odd L with hl | hl
    · exact .inl hl.neg_one_pow
    · exact .inr hl.neg_one_pow
  constructor
  · apply le_of_mul_le_mul_left _ hn
    rw [mul_left_comm]
    refine (Real.mul_le_sin (mul_nonneg hn.le hθ) hc).trans (le_trans ?_ h)
    rcases heven with e | e
    · rw [e, one_mul]
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one, mul_zero,
        add_zero, zero_add, zero_sub, abs_neg]
      exact le_abs_self _
    · rw [e, neg_one_mul, sub_neg_eq_add]
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      simp only [Complex.one_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one, mul_zero,
        add_zero, zero_add]
      exact le_abs_self _
  intro hl
  rw [hl.neg_one_pow, neg_one_mul, sub_neg_eq_add] at h
  refine le_trans ?_ ((Complex.abs_re_le_norm _).trans h)
  refine le_trans ?_ (le_abs_self _)
  have hp := Real.cos_nonneg_of_mem_Icc
    (show (N : ℝ) * θ ∈ Set.Icc (-(π / 2)) (π / 2) from ⟨by
      linarith only [Real.pi_pos, mul_nonneg hn.le hθ], hc⟩)
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  exact le_add_of_nonneg_right hp

private theorem small_mode (hθ : 0 < θ) (ht : θ ≤ π / 2) :
    0 < 1 - cos θ ∧ 2 * (1 - cos θ) ≤ θ ^ 2 := by
  constructor
  · exact sub_pos.mpr ((cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by linarith [Real.pi_pos]) hθ).trans_eq cos_zero)
  have h1 := Real.sin_sq_le_sq (x := θ / 2)
  have h2 := Real.cos_two_mul' (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h2
  linarith only [h1, h2, Real.sin_sq_add_cos_sq (θ / 2)]

omit [NeZero N] in
private theorem center_frequency (hN : 2 ≤ N) (hL : 2 * L = N) (hl : Even L) :
    ∃ j : ℤ, 1 - cos (2 * π * j / N) = 1 := by
  obtain ⟨j, hj⟩ := hl
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs : (4 : ℝ) * j = N := by exact_mod_cast (by omega : 4 * j = N)
  refine ⟨j, ?_⟩
  rw [Int.cast_natCast, show 2 * π * j / N = π / 2 by
    rw [div_eq_iff hn.ne']
    linear_combination π / 2 * hs, Real.cos_pi_div_two, sub_zero]

/-- **Sharpness of both scales in spectral filling.** Fix any even ring length.
For arbitrarily small positive η, all windows have gap at least the threshold and
the periodic sum has a positive eigenvalue η/2. Every eigenvalue stays at least
√η/2 away from one. For even L, one is exactly a cycle frequency. For odd L,
a hole of radius 1/N persists however small η is chosen. -/
theorem rate_obstruction {k : ℕ} (hk : 2 ≤ k) (hN : 2 * k ≤ N) (hL : 2 * L = N)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : ℂ, ∃ η : ℝ, ‖z‖ = 1 ∧ 0 < η ∧ η ≤ δ ∧ 8 * η ≤ threshold k ∧
      Chain (bond z : ZMod N → Space N →ₗ[ℂ] Space N) ∧
      (∀ s : ZMod N, ∀ v : Space N, threshold k * (⟪cyclicWindowSum (bond z) k s v, v⟫_ℂ).re ≤
        (⟪cyclicWindowSum (bond z) k s v, cyclicWindowSum (bond z) k s v⟫_ℂ).re) ∧
      Module.End.HasEigenvalue (∑ i : ZMod N, bond z i) ((η / 2 : ℝ) : ℂ) ∧
      (Even L → ∃ j : ℤ, 1 - cos (2 * π * j / N) = 1) ∧
      ∀ ξ : ℝ, Module.End.HasEigenvalue (∑ i : ZMod N, bond z i) (ξ : ℂ) →
        √η / 2 ≤ |ξ - 1| ∧ (Odd L → 1 ≤ N * |ξ - 1|) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hn0 : 0 < (N : ℝ) := by linarith
  have hg := threshold_pos hk
  let θ := min (π / 2 / N) (√(min δ (threshold k / 8)))
  have hθ : 0 < θ := by unfold θ; positivity
  have hh : N * θ ≤ π / 2 := by
    rw [mul_comm, ← le_div_iff₀ hn0]
    exact min_le_left _ _
  have ht : θ ≤ π / 2 := (le_mul_of_one_le_left hθ.le hn).trans hh
  obtain ⟨hp, he⟩ := small_mode hθ ht
  let z := Complex.exp (θ * Complex.I)
  let η := 2 * (1 - cos θ)
  have hae : η ≤ min δ (threshold k / 8) := by
    refine he.trans ?_
    have h := pow_le_pow_left₀ hθ.le (show θ ≤ √(min δ (threshold k / 8))
      from min_le_right _ _) 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hη : 0 < η := mul_pos zero_lt_two hp
  refine ⟨z, η, hz, hη, hae.trans (min_le_left _ _), ?_, chain hz,
    window_gap hk (by omega) hz, ?_, center_frequency (by omega) hL, ?_⟩
  · linarith only [hae.trans (min_le_right _ _)]
  · have hre : z.re = cos θ := by
      unfold z
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    have hr : η / 2 = 1 - z.re := by rw [hre]; unfold η; ring
    rw [hr]
    exact constant_mode (by omega) hz
  intro ξ hξ
  obtain ⟨hlo, hodd⟩ := dispersion_hole (by omega) hL hθ.le hh hξ
  refine ⟨le_trans ?_ hlo, hodd⟩
  have hs : √η ≤ θ := (Real.sqrt_le_iff.mpr ⟨hθ.le, he⟩)
  have hc : (1 : ℝ) / 2 ≤ 2 / π := (le_div_iff₀ Real.pi_pos).mpr (by
    linarith [Real.pi_lt_four])
  linarith only [hs, mul_le_mul_of_nonneg_right hc hθ.le]

end ProjectionGeometry.SpinWave.MagneticCycle
