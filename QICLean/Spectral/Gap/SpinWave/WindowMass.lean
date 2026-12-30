/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.NestedWindows
public import QICLean.Analysis.Real.SpinWaveWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Mass on the outermost pair of bonds

A local gap on a window bounds the projected mass. Comparing the final
orthogonal increment with the window Hamiltonian then bounds its norm
from below on a low-energy eigenvector.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open Real LinearMap

namespace ProjectionGeometry.SpinWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
theorem square_le (z u : E) (a : ℝ) :
    2 * a * (⟪z, u⟫_ℂ).re ≤ ‖u‖ ^ 2 + a ^ 2 * ‖z‖ ^ 2 := by
  have h := sq_nonneg ‖(a : ℂ) • z - u‖
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
    Complex.re_ofReal_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith

/-- At each step, two commuting positive contractions `L` and `R` are added.
The last inequality records the coefficient of this particular pair in the
two window squares. -/
structure CenteredEstimate (A : ℕ → E →ₗ[ℂ] E) (H : E →ₗ[ℂ] E) (l : ℕ)
    (x : E) (r : ℕ → ℝ) (e μ : ℝ) : Prop extends NestedWindows A H l where
  first : r 0 = 1 ∨ r 0 = 2
  step : ∀ i, r (i + 1) = r i + 2
  mean : ∀ i ≤ l, (⟪A (i + 1) x, x⟫_ℂ).re = r i * e
  second : ∀ i ≤ l, ‖A (i + 1) x‖ ^ 2 ≤ e + (r i - 1) * μ * e
  boundary : ∀ i < l, ∃ L R : E →ₗ[ℂ] E,
    0 ≤ L ∧ 0 ≤ R ∧ L ≤ 1 ∧ R ≤ 1 ∧ Commute L R ∧ A (i + 2) - A (i + 1) = L + R ∧
    ‖A (i + 1) x‖ ^ 2 + ‖A (i + 2) x‖ ^ 2 + (4 * r i - 2) * (⟪(L * R) x, x⟫_ℂ).re ≤
      2 * e + 2 * r i * μ * e

namespace CenteredEstimate

variable {A : ℕ → E →ₗ[ℂ] E} {H : E →ₗ[ℂ] E} {l : ℕ} {x : E}
    {r : ℕ → ℝ} {e μ : ℝ} (w : CenteredEstimate A H l x r e μ)

include w

omit [FiniteDimensional ℂ E] in
theorem length_ge (i : ℕ) : 1 ≤ r i := by
  induction i with
  | zero => rcases w.first with h | h <;> linarith
  | succ i ih => rw [w.step]; linarith

omit [FiniteDimensional ℂ E] in
theorem length_mono : Monotone r := monotone_nat_of_le_succ fun i ↦ by
  rw [w.step]; linarith

theorem projected_mean {i : ℕ} (hi : i ≤ l) :
    (⟪A (i + 1) (excited (A (i + 1)) x), excited (A (i + 1)) x⟫_ℂ).re = r i * e := by
  have hs := (nonneg_iff_isPositive.mp (w.nonneg (Nat.succ_le_succ hi))).isSymmetric
  rw [excited_mul, hs x (excited _ x), excited_mul, ← hs, w.mean i hi]

theorem terminal_le {γ : ℝ}
    (gap : ∀ y ∈ (ker (A (l + 1)))ᗮ, γ * ‖y‖ ^ 2 ≤ (⟪A (l + 1) y, y⟫_ℂ).re) :
    γ * ‖excited (A (l + 1)) x‖ ^ 2 ≤ r l * e :=
  (gap _ (excited_mem (w.nonneg le_rfl) le_rfl x)).trans_eq (w.projected_mean le_rfl)

/-- The final difference of projections has enough mass to control the boundary error. -/
theorem last_shell_lower {γ : ℝ} (hl : 2 ≤ r l) (he : 0 < e) (hμ : 0 ≤ μ)
    (hx : H x = (μ : ℂ) • x) (h1 : 4 * μ ≤ γ) (hsmall : (r l + 1) ^ 2 * μ ≤ 5 / 2)
    (gap : ∀ y ∈ (ker (A (l + 1)))ᗮ, γ * ‖y‖ ^ 2 ≤ (⟪A (l + 1) y, y⟫_ℂ).re) :
    r l * (r l - 1) * e ≤ 2 * ‖shell A x l‖ ^ 2 := by
  have h2 : (r l - 1) * (1 + (r l - 1) * μ) ≤ 9 * r l / 8 := by
    have hk0 : 0 < r l := by linarith
    apply le_of_mul_le_mul_left _ (show 0 < (r l + 1) ^ 2 by positivity)
    have h4 := mul_le_mul_of_nonneg_left hsmall (sq_nonneg (r l - 1))
    linarith only [h4, mul_nonneg hk0.le (sq_nonneg (r l - 5)), hl]
  have hprev : 4 * μ * ‖excited (A l) x‖ ^ 2 ≤ r l * e := by
    apply le_trans _ (w.terminal_le gap)
    rw [w.norm_shell le_rfl x]
    exact mul_le_mul h1 (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _) (by linarith)
  have hlow := w.shell_lower le_rfl hx
  rw [w.mean l le_rfl] at hlow
  have hm : 0 ≤ r l - 1 := by linarith
  have h3 := mul_le_mul_of_nonneg_left (w.second l le_rfl) (sq_nonneg (r l - 1))
  have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hm he.le)
  have h5 := mul_le_mul_of_nonneg_left hlow hm
  have h6 := mul_le_mul_of_nonneg_left hprev hm
  linarith only [h3, h4, h5, h6, square_le (A (l + 1) x) (shell A x l) (2 / 3 * (r l - 1))]

end CenteredEstimate
end ProjectionGeometry.SpinWave
