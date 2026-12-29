/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.WeightedTrial
public import QICLean.Spectral.Gap.SpinWave.Boundary
import QICLean.Spectral.Gap.PositiveSquareGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A gap estimate from the first two moments on centered windows

Take a positive-energy eigenvector of the whole Hamiltonian. Suppose the mean
energy on a window is proportional to its length and the second moments satisfy
the bounds obtained by counting nonadjacent pairs in a chain. The first odd sine
mode then bounds the gap on the last window from above.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open Real LinearMap Finset

namespace ProjectionGeometry.SpinWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

namespace CenteredEstimate

variable {A : ℕ → E →ₗ[ℂ] E} {H : E →ₗ[ℂ] E} {l : ℕ} {x : E}
    {r : ℕ → ℝ} {e μ t : ℝ} (w : CenteredEstimate A H l x r e μ)

/-- Normalized excess of the `i`th pair of sites. -/
def surplus (A : ℕ → E →ₗ[ℂ] E) (x : E) (r : ℕ → ℝ) (e μ : ℝ) (i : ℕ) : ℝ :=
  excess (r i) e μ (‖excited (A i) x‖ ^ 2) (‖shell A x i‖ ^ 2)

include w

theorem surplus_le_of_square
    (hx : H x = (μ : ℂ) • x) (i : ℕ) (hi : i ≤ l) :
    e + (r i - 1) * μ * e - ‖A (i + 1) x‖ ^ 2 ≤ surplus A x r e μ i := by
  have hlo := w.shell_lower hi hx
  rw [w.mean i hi] at hlo
  exact excess_lower (w.length_ge i) hlo (by linarith)

private theorem new_bonds_lower {i : ℕ} (hi : i < l) (hx : H x = (μ : ℂ) • x) :
    (r i + 2) * e - μ * ‖excited (A (i + 1)) x‖ ^ 2 ≤
      (⟪(A (i + 2) - A (i + 1)) x, shell A x (i + 1)⟫_ℂ).re := by
  have hp := LinearMap.nonneg_iff_isPositive.mp (w.nonneg (by omega : i + 1 ≤ l + 1))
  have hl := w.shell_lower (Nat.succ_le_of_lt hi) hx
  rw [w.mean _ hi, w.step] at hl
  have hz : ⟪A (i + 1) x, shell A x (i + 1)⟫_ℂ = 0 := by
    rw [hp.isSymmetric, w.map_shell_eq_zero le_rfl hi, inner_zero_right]
  rw [LinearMap.sub_apply, inner_sub_left, hz, sub_zero]
  exact hl

private theorem boundary_le (he : 0 ≤ e) (hμ : 0 ≤ μ)
    (hx : H x = (μ : ℂ) • x) (i : ℕ) (hi : i < l) :
    -(⟪(A (i + 2) - A (i + 1)) (shell A x i), shell A x (i + 1)⟫_ℂ).re ≤
      conductance (r i) * e + conductance (r i) / 2 * penalty (r i) *
        (surplus A x r e μ i + surplus A x r e μ (i + 1)) -
        μ * edgeCorrection (r i) e (‖excited (A i) x‖ ^ 2) (‖excited (A (i + 1)) x‖ ^ 2)
          (‖shell A x i‖ ^ 2) := by
  obtain ⟨L, R, hL, hR, hl, hr, hc, hT, hF⟩ := w.boundary i hi
  have hs := w.surplus_le_of_square hx i hi.le
  have hs' := w.surplus_le_of_square hx (i + 1) hi
  have hY : (4 * r i - 2) * (⟪(L * R) x, x⟫_ℂ).re ≤
      surplus A x r e μ i + surplus A x r e μ (i + 1) := by
    rw [w.step] at hs'
    linarith
  have hu : (⟪(L + R) x, shell A x i⟫_ℂ).re ≤ μ * ‖excited (A (i + 1)) x‖ ^ 2 - r i * e := by
    have h1 := w.shell_lower hi.le hx
    rw [w.mean _ hi.le] at h1
    rw [← hT, LinearMap.sub_apply, inner_sub_left, Complex.sub_re, w.norm_shell hi.le]
    linarith [w.shell_upper hi hx]
  have hv := w.new_bonds_lower hi hx
  rw [hT] at hv
  have hmean : (⟪(L + R) x, x⟫_ℂ).re = 2 * e := by
    rw [← hT, LinearMap.sub_apply, inner_sub_left, Complex.sub_re,
      w.mean _ hi, w.mean _ hi.le, w.step]
    ring
  have ht : ‖(L + R) x‖ ^ 2 ≤ 2 * e + 2 * (⟪(L * R) x, x⟫_ℂ).re := by
    rw [LinearMap.add_apply, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex]
    rw [LinearMap.add_apply, inner_add_left, Complex.add_re] at hmean
    have h1 : (⟪L x, R x⟫_ℂ).re = (⟪(L * R) x, x⟫_ℂ).re := by
      rw [(nonneg_iff_isPositive.mp hL).isSymmetric]
      exact inner_re_symm (𝕜 := ℂ) _ _
    linarith [norm_sq_apply_le_re_inner_of_le_one hL hl x,
      norm_sq_apply_le_re_inner_of_le_one hR hr x]
  rw [hT]
  unfold surplus at hY ⊢
  rw [w.step] at hY ⊢
  exact boundary_cross (w.length_ge i) he hμ hL hR hl hr hc (w.norm_shell hi.le x)
    (w.shell_orthogonal (Nat.lt_succ_self i) (by omega) x) hu hv ht hY

private theorem weighted_surplus_eq (a : ℕ → ℝ) :
    ∑ i ∈ range (l + 1), a i ^ 2 * r i ^ 2 * (e + surplus A x r e μ i) =
      mass A x a l + μ * ∑ i ∈ range (l + 1),
        a i ^ 2 * r i ^ 2 * correction (r i) e (‖excited (A i) x‖ ^ 2) := by
  rw [mass, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hr := lt_of_lt_of_le zero_lt_one (w.length_ge i)
  unfold surplus excess
  field_simp
  ring

/-- **Stability of the trial vector.** For sufficiently low global energy, the
local excess above the spin-wave comparison controls all the squared errors in
approximating the projection increments by partial Hamiltonians. -/
theorem trial_remainder {γ : ℝ} (hl : 2 ≤ r l) (he : 0 < e) (hμ : 0 ≤ μ)
    (hx : H x = (μ : ℂ) • x) (ht : (r l + 1) * t = π / 2)
    (h1 : 4 * μ ≤ γ) (hsmall : (r l + 1) ^ 2 * μ ≤ 5 / 2)
    (hq : ∀ y ∈ (ker (A (l + 1)))ᗮ, γ * ‖y‖ ^ 2 ≤ (⟪A (l + 1) y, y⟫_ℂ).re) :
    let U := mass A x (fun i ↦ weight t (r i)) l
    0 < U ∧ 2 * sin t ^ 2 / (36 * (r l + 1) ^ 2) *
      (∑ i ∈ range (l + 1), r i ^ 2 * surplus A x r e μ i) ≤
      (2 * sin t ^ 2 + 2 * μ - γ) * U := by
  have hlast := w.last_shell_lower hl he hμ hx h1 hsmall hq
  let a (i : ℕ) := weight t (r i)
  let Y := surplus A x r e μ
  have ha (i : ℕ) (hi : i ≤ l) : 0 < a i :=
    weight_pos (lt_of_lt_of_le zero_lt_one (w.length_ge i)) (by linarith [w.length_mono hi]) ht
  have ha' (i : ℕ) (hi : i ≤ l) := (ha i hi).le
  have ham (i : ℕ) (hi : i < l) : a (i + 1) ≤ a i := by
    unfold a
    rw [w.step]
    apply weight_step_le (lt_of_lt_of_le zero_lt_one (w.length_ge i)) _ ht
    rw [← w.step]
    linarith [w.length_mono hi]
  have hm : 0 < mass A x a l := by
    have hD : 0 < ‖shell A x l‖ ^ 2 := by
      have h1 : 0 < r l * (r l - 1) * e :=
        mul_pos (mul_pos (by linarith) (by linarith)) he
      linarith only [h1, hlast]
    exact lt_of_lt_of_le (mul_pos (pow_pos (ha l le_rfl) _) hD)
      (single_le_sum (f := fun i ↦ a i ^ 2 * ‖shell A x i‖ ^ 2)
        (fun _ _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_self l)))
  have hY (i : ℕ) (hi : i ≤ l) : 0 ≤ Y i :=
    (sub_nonneg.mpr (w.second i hi)).trans (w.surplus_le_of_square hx i hi)
  have ht' := w.trial_bound hx hq a ha' ham _ (w.boundary_le he.le hμ hx)
  rw [w.mean l le_rfl, mul_sub] at ht'
  have hz := weighted_energy_le r Y e l w.first w.step hl ht hY
  rw [w.weighted_surplus_eq] at hz
  have hc := weighted_correction_le r (fun i ↦ ‖excited (A i) x‖ ^ 2)
    (fun i ↦ ‖shell A x i‖ ^ 2) e l w.first w.step w.length_ge w.length_mono ht he.le
    (fun _ ↦ sq_nonneg _) (by simp [w.excited_zero]) (fun _ hi ↦ w.norm_shell hi x) hlast
  have hcorr := mul_le_mul_of_nonneg_left hc hμ
  rw [mul_add, mul_sum (range l)] at hcorr
  simp only [mul_left_comm μ] at hcorr
  simp only [mul_sub, sum_sub_distrib] at ht'
  refine ⟨hm, ?_⟩
  unfold a mass Y at *
  linarith only [ht', hz, hcorr]

/-- **The centered-window estimate.** A positive-energy eigenvector with energy
`μ` and positive bond energy `e` bounds the local gap by the first spin-wave
energy plus `2 μ`. The same moments give the two affine comparisons. -/
theorem gap_le {γ : ℝ} (hl : 2 ≤ r l) (he : 0 < e) (hμ : 0 ≤ μ)
    (hx : H x = (μ : ℂ) • x)
    (gap : ∀ y, γ * (⟪A (l + 1) y, y⟫_ℂ).re ≤ (⟪A (l + 1) y, A (l + 1) y⟫_ℂ).re) :
    γ ≤ 1 - cos (π / (r l + 1)) + 2 * μ ∧
    5 * (r l + 1) * (r l + 2) * γ ≤ 30 + 6 * (r l - 1) * (r l + 3) * μ ∧
    r l * γ ≤ 1 + (r l - 1) * μ := by
  have hp := nonneg_iff_isPositive.mp (w.nonneg le_rfl)
  have hq (y : E) (hy : y ∈ (ker (A (l + 1)))ᗮ) :
      γ * ‖y‖ ^ 2 ≤ (⟪A (l + 1) y, y⟫_ℂ).re := by
    rw [hp.isSymmetric]
    exact hp.forall_hasEigenvalue_iff_re_inner.mp
      (hp.forall_hasEigenvalue_of_quadraticForm_sq_ge gap) y hy
  have hkn := w.knabe he (gap x)
  have hgm := w.gosset_mozgunov hl he hμ hx hkn hq
  refine ⟨?_, hgm, hkn⟩
  let t := π / (2 * (r l + 1))
  have hn : 0 < r l + 1 := by linarith
  have ht : (r l + 1) * t = π / 2 := by unfold t; field_simp
  rw [threshold_eq ht]
  rcases le_total γ (2 * sin t ^ 2 + 2 * μ) with h | h
  · exact h
  obtain ⟨h1, hsmall⟩ := small_energy hl hμ ht hgm h
  obtain ⟨hm, hb⟩ := w.trial_remainder hl he hμ hx ht h1 hsmall hq
  have hY : 0 ≤ ∑ i ∈ range (l + 1), r i ^ 2 * surplus A x r e μ i := by
    refine sum_nonneg fun i hi ↦ ?_
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mul_nonneg (sq_nonneg _) ((sub_nonneg.mpr (w.second i hi')).trans
      (w.surplus_le_of_square hx i hi'))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (le_trans (by positivity) hb) hm)

end CenteredEstimate
end ProjectionGeometry.SpinWave
