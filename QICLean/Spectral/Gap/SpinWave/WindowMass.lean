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
# A recurrence for the mass detected by a window

For each nested window with Hamiltonian `A` and support projection `P`,
compare `P x - t A x` with its component on the preceding window. Optimizing
this comparison is unnecessary. A rational choice of `t` recovers the
Gosset–Mozgunov constants even for nonuniform positive contractions.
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
    {r : ℕ → ℝ} {e μ t : ℝ} (w : CenteredEstimate A H l x r e μ)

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

/-- Both coefficients are left unnormalized to avoid division. For `g > 0`
this compares the residual for step length `t / g` with its component on
the preceding window. -/
theorem mass_step (hx : H x = (μ : ℂ) • x) {i : ℕ} (hi : i ≤ l)
    {g : ℝ} (ht : 0 ≤ t) (hgt : t * μ ≤ g) :
    (g - t * μ) ^ 2 * ‖excited (A i) x‖ ^ 2 +
      (2 * g * t * r i - t ^ 2 * (1 + (r i - 1) * μ)) * e ≤
        g ^ 2 * ‖excited (A (i + 1)) x‖ ^ 2 := by
  let v := excited (A i) x
  let u := excited (A (i + 1)) x
  let z := A (i + 1) x
  let y := (g : ℂ) • u - (t : ℂ) • z
  have hm : (⟪u, z⟫_ℂ).re = r i * e := by
    have h := w.projected_mean hi
    rw [excited_mul] at h
    exact (inner_re_symm (𝕜 := ℂ) _ _).trans h
  have huv : (⟪u, v⟫_ℂ).re = ‖v‖ ^ 2 := by
    have h : ⟪u - v, v⟫_ℂ = 0 := inner_eq_zero_symm.mpr
      (w.shell_inner_eq_zero le_rfl (by omega : i < l + 1) x x)
    rw [inner_sub_left, sub_eq_zero] at h
    rw [h]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hlow : (g - t * μ) * ‖v‖ ^ 2 ≤ (⟪y, v⟫_ℂ).re := by
    have hp : (⟪z, v⟫_ℂ).re ≤ μ * ‖v‖ ^ 2 := w.previous_le hi hx
    rw [show y = (g : ℂ) • u - (t : ℂ) • z from rfl, inner_sub_left, Complex.sub_re,
      inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, huv]
    linarith only [mul_le_mul_of_nonneg_left hp ht]
  have hnorm : (g - t * μ) ^ 2 * ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have h := square_le v y (g - t * μ)
    rw [show (⟪v, y⟫_ℂ).re = (⟪y, v⟫_ℂ).re from inner_re_symm (𝕜 := ℂ) _ _] at h
    linarith only [h, mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hgt)]
  have hhigh : ‖z‖ ^ 2 ≤ e + (r i - 1) * μ * e := w.second i hi
  unfold y at hnorm
  simp only [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, inner_smul_left, inner_smul_right, Complex.conj_ofReal, RCLike.re_to_complex,
    Complex.re_ofReal_mul, hm] at hnorm
  change (g - t * μ) ^ 2 * ‖v‖ ^ 2 + _ ≤ g ^ 2 * ‖u‖ ^ 2
  linarith only [hnorm, mul_le_mul_of_nonneg_left hhigh (sq_nonneg t)]

private def factor (μ m : ℝ) := 5 + μ * (m - 1) * (m + 3)
private def remainder (e μ m B : ℝ) :=
  6 * factor μ m * B - 5 * m * (m + 1) * (m + 2) * e

private theorem mass_remainder (hμ : 0 ≤ μ) (hsmall : μ ≤ 5 / 7)
    (hx : H x = (μ : ℂ) • x) {i : ℕ} (hi : i ≤ l) :
    0 ≤ remainder e μ (r i) (‖excited (A (i + 1)) x‖ ^ 2) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hp : 0 ≤ remainder e μ (r i - 2) (‖excited (A i) x‖ ^ 2) := by
      cases i with
      | zero =>
        rcases w.first with h | h <;> norm_num [h, w.excited_zero, remainder]
      | succ j =>
        rw [w.step j, add_sub_cancel_right]
        exact ih j (by omega) (by omega)
    have hr := w.length_ge i
    have hr' : 0 < r i := by linarith
    have hf : 0 < factor μ (r i) := by
      unfold factor
      have : 0 ≤ r i - 1 := by linarith
      positivity
    have hg : 6 * r i * μ ≤ factor μ (r i) := by
      unfold factor
      linarith only [hsmall, mul_nonneg hμ (sq_nonneg (r i - 2))]
    have h := w.mass_step hx hi (g := factor μ (r i)) (t := 5 * r i) (by positivity)
      (by linarith [mul_nonneg hr'.le hμ])
    apply nonneg_of_mul_nonneg_right _ hf
    have h1 := mul_nonneg (sub_nonneg.mpr hg) hp
    have h2 : 0 ≤ 6 * (r i * μ) ^ 2 * ‖excited (A i) x‖ ^ 2 := by positivity
    unfold remainder at h1 ⊢
    unfold factor at h h1 ⊢
    linear_combination 6 * h + h1 + h2


theorem terminal_le {γ : ℝ}
    (gap : ∀ y ∈ (ker (A (l + 1)))ᗮ, γ * ‖y‖ ^ 2 ≤ (⟪A (l + 1) y, y⟫_ℂ).re) :
    γ * ‖excited (A (l + 1)) x‖ ^ 2 ≤ r l * e :=
  (gap _ (excited_mem (w.nonneg le_rfl) le_rfl x)).trans_eq (w.projected_mean le_rfl)

omit [FiniteDimensional ℂ E] in
theorem knabe {γ : ℝ} (he : 0 < e)
    (h : γ * (⟪A (l + 1) x, x⟫_ℂ).re ≤ (⟪A (l + 1) x, A (l + 1) x⟫_ℂ).re) :
    r l * γ ≤ 1 + (r l - 1) * μ := by
  rw [w.mean l le_rfl, show (⟪A (l + 1) x, A (l + 1) x⟫_ℂ).re = ‖A (l + 1) x‖ ^ 2 from
    inner_self_eq_norm_sq (𝕜 := ℂ) _] at h
  apply le_of_mul_le_mul_right _ he
  linarith only [h, w.second l le_rfl]

/-- The affine coefficient of Gosset–Mozgunov (arXiv:1512.00088, Theorem 3),
here from the recurrence for the mass, with no translation invariance. -/
theorem gosset_mozgunov {γ : ℝ} (hl : 2 ≤ r l) (he : 0 < e) (hμ : 0 ≤ μ)
    (hx : H x = (μ : ℂ) • x) (hkn : r l * γ ≤ 1 + (r l - 1) * μ)
    (gap : ∀ y ∈ (ker (A (l + 1)))ᗮ, γ * ‖y‖ ^ 2 ≤ (⟪A (l + 1) y, y⟫_ℂ).re) :
    5 * (r l + 1) * (r l + 2) * γ ≤ 30 + 6 * (r l - 1) * (r l + 3) * μ := by
  have hk : 0 < r l := by linarith
  have hk' : 0 ≤ r l - 1 := by linarith
  rcases le_total (5 / 7) μ with hlarge | hsmall
  · apply le_of_mul_le_mul_left _ hk
    have h0 : 0 ≤ (r l + 5) * μ - 5 := by nlinarith
    have h1 := mul_nonneg (mul_nonneg hk' (sub_nonneg.mpr hl)) h0
    linear_combination (5 * (r l + 1) * (r l + 2)) * hkn + h1
  rcases le_total 0 γ with hγ | hγ
  · apply le_of_mul_le_mul_right _ (mul_pos hk he)
    have h := mul_nonneg hγ (w.mass_remainder hμ hsmall hx le_rfl)
    have h' := mul_le_mul_of_nonneg_left (w.terminal_le gap) (show 0 ≤ 6 * factor μ (r l) by
      unfold factor
      positivity)
    unfold remainder factor at h
    unfold factor at h'
    linarith only [h, h']
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hγ).trans (by positivity)


omit w [FiniteDimensional ℂ E] in
theorem small_energy {k γ : ℝ} (hk : 2 ≤ k) (hμ : 0 ≤ μ) (ht : (k + 1) * t = π / 2)
    (hgm : 5 * (k + 1) * (k + 2) * γ ≤ 30 + 6 * (k - 1) * (k + 3) * μ)
    (hgap : 2 * sin t ^ 2 + 2 * μ ≤ γ) :
    4 * μ ≤ γ ∧ (k + 1) ^ 2 * μ ≤ 5 / 2 := by
  have hg : 0 ≤ γ := by linarith [sq_nonneg (sin t)]
  have h1 : 9 ≤ 4 * (k + 1) ^ 2 * sin t ^ 2 := by
    have h := sin_half_step_lower (by linarith : 3 ≤ k + 1) ht
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h 2]
  have hk0 : 0 < k := by linarith
  have h2 := mul_le_mul_of_nonneg_left hgap (sq_nonneg (k + 1))
  have h3 : (k + 1) ^ 2 * μ ≤ 15 / 8 := by
    linarith only [h1, h2, hgm, hμ, mul_nonneg (by linarith : 0 ≤ k + 1) hg]
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < (k + 1) ^ 2 by positivity)
    linarith only [h1, h2, h3]
  exact h3.trans (by norm_num)

/-- If the affine bound does not already suffice, the final difference
of projections has enough mass to control the terminal error. -/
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
