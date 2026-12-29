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

/-- Normalized excess of the `i`th pair of sites. -/
def surplus (A : ℕ → E →ₗ[ℂ] E) (x : E) (r : ℕ → ℝ) (e μ : ℝ) (i : ℕ) : ℝ :=
  excess (r i) e μ (‖excited (A (i + 1)) x‖ ^ 2) (‖shell A x i‖ ^ 2)

include w

omit [FiniteDimensional ℂ E] in
theorem length_eq (i : ℕ) : r i = r 0 + 2 * i := by
  induction i with
  | zero => simp
  | succ i ih => rw [w.step, ih]; push_cast; ring

omit [FiniteDimensional ℂ E] in
theorem length_ge (i : ℕ) : 1 ≤ r i := by
  rw [w.length_eq i]
  rcases w.first with h | h <;> linarith [Nat.cast_nonneg (α := ℝ) i]

omit [FiniteDimensional ℂ E] in
theorem length_mono : Monotone r := monotone_nat_of_le_succ fun i ↦ by
  rw [w.step]; linarith

omit [FiniteDimensional ℂ E] in
private theorem sum_length_le : 4 * ∑ i ∈ range (l + 1), r i ≤ (r l + 1) ^ 2 := by
  have h : ∑ i ∈ range (l + 1), r i = (l + 1 : ℝ) * (r 0 + l) := by
    rw [sum_congr rfl (fun i _ ↦ w.length_eq i), sum_add_distrib, sum_const, card_range,
      nsmul_eq_mul, ← mul_sum]
    have hsum := congrArg Nat.cast (α := ℕ) (β := ℝ) (sum_range_id_mul_two (l + 1))
    rw [Nat.add_sub_cancel] at hsum
    push_cast at hsum ⊢
    linarith
  rw [h, w.length_eq l]
  nlinarith [sq_nonneg (r 0 - 1)]

private theorem surplus_le_of_square (he : 0 ≤ e) (hμ : 0 ≤ μ) (hsmall : r l * μ ≤ 1)
    (hx : H x = (μ : ℂ) • x) (i : ℕ) (hi : i ≤ l) :
    e + (r i - 1) * μ * e - ‖A (i + 1) x‖ ^ 2 ≤ surplus A x r e μ i := by
  have hlo := w.shell_lower hi hx
  rw [w.mean i hi] at hlo
  exact excess_lower (w.length_ge i) hμ
    ((mul_le_mul_of_nonneg_right (w.length_mono hi) hμ).trans hsmall) he
    (sub_nonneg.mpr (w.second i hi)) (sq_nonneg _) (w.norm_shell hi x) hlo
    (by linarith)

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

private theorem boundary_le (he : 0 ≤ e) (hμ : 0 ≤ μ) (hsmall : r l * μ ≤ 1)
    (hx : H x = (μ : ℂ) • x) (i : ℕ) (hi : i < l) :
    -(⟪(A (i + 2) - A (i + 1)) (shell A x i), shell A x (i + 1)⟫_ℂ).re ≤
      conductance (r i) * e + conductance (r i) / 2 * penalty (r i) *
        (surplus A x r e μ i + surplus A x r e μ (i + 1)) := by
  obtain ⟨L, R, hL, hR, hl, hr, hc, hT, hF⟩ := w.boundary i hi
  have hs := w.surplus_le_of_square he hμ hsmall hx i hi.le
  have hs' := w.surplus_le_of_square he hμ hsmall hx (i + 1) hi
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
  exact boundary_cross (w.length_ge i) hμ (sq_nonneg _)
    (by rw [w.norm_shell (i := i + 1) hi]; exact le_add_of_nonneg_right (sq_nonneg _))
    hL hR hl hr hc (w.shell_orthogonal (Nat.lt_succ_self i) (by omega) x) hu hv ht hY

private theorem weighted_surplus_le (hμ : 0 ≤ μ) (a : ℕ → ℝ)
    (ha : ∀ i ≤ l, 0 ≤ a i) (ham : ∀ i < l, a (i + 1) ≤ a i) :
    ∑ i ∈ range (l + 1), a i ^ 2 * r i ^ 2 * (e + surplus A x r e μ i) ≤
      mass A x a l + (r l + 1) ^ 2 * (μ * mass A x a l) := by
  have hm : 0 ≤ mass A x a l := by rw [← w.norm_trial_sq]; positivity
  calc
    _ ≤ ∑ i ∈ range (l + 1),
        (a i ^ 2 * ‖shell A x i‖ ^ 2 + 4 * r i * (μ * mass A x a l)) := by
      refine sum_le_sum fun i hi ↦ ?_
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      have hr := lt_of_lt_of_le zero_lt_one (w.length_ge i)
      rw [show a i ^ 2 * r i ^ 2 * (e + surplus A x r e μ i) =
          a i ^ 2 * ‖shell A x i‖ ^ 2 + 4 * r i *
            (μ * (a i ^ 2 * ‖excited (A (i + 1)) x‖ ^ 2)) by
        unfold surplus excess
        field_simp
        ring]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (w.mass_lower hi' x a ha ham) hμ) (by positivity))
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right w.sum_length_le (by positivity))

private theorem gap_le_small {γ : ℝ} (hl : 2 ≤ r l) (he : 0 < e) (hμ : 0 ≤ μ)
    (hsmall : r l * μ ≤ 1) (hx : H x = (μ : ℂ) • x)
    (gap : ∀ y ∈ (ker (A (l + 1)))ᗮ, γ * ‖y‖ ^ 2 ≤ (⟪A (l + 1) y, y⟫_ℂ).re) :
    γ ≤ 1 - cos (π / (r l + 1)) + 6 * μ := by
  let t := π / (2 * (r l + 1))
  have hn : 0 < r l + 1 := by linarith
  have ht : (r l + 1) * t = π / 2 := by unfold t; field_simp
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
    have hv : excited (A (l + 1)) x ≠ 0 := by
      intro hz
      have h := w.mean l le_rfl
      rw [← excited_mul (A (l + 1)) x, hz, map_zero, inner_zero_left, Complex.zero_re] at h
      exact (mul_pos (by linarith : 0 < r l) he).ne h
    exact lt_of_lt_of_le (mul_pos (pow_pos (ha l le_rfl) _) (pow_pos (norm_pos_iff.mpr hv) _))
      (w.mass_lower le_rfl x a ha' ham)
  have hY (i : ℕ) (hi : i ≤ l) : 0 ≤ Y i :=
    (sub_nonneg.mpr (w.second i hi)).trans (w.surplus_le_of_square he.le hμ hsmall hx i hi)
  have h := w.trial_bound hx gap hμ a ha' ham _ (w.boundary_le he.le hμ hsmall hx)
  rw [w.mean l le_rfl, ← mul_assoc, mul_comm (a l ^ 2)] at h
  have h' := (h.trans (weighted_energy_le r Y e l w.first w.step hl ht hY)).trans
    (mul_le_mul_of_nonneg_left (w.weighted_surplus_le hμ a ha' ham) (by positivity))
  rw [threshold_eq ht]
  apply le_of_mul_le_mul_right _ hm
  linarith only [h', mul_le_mul_of_nonneg_right (threshold_bound hn ht) (mul_nonneg hμ hm.le)]

/-- **The centered-window estimate.** A positive-energy eigenvector with energy
`μ` and nonzero energy density `e` witnesses a local gap at most the spin-wave
energy of the last window plus `6 μ`. -/
theorem gap_le {γ : ℝ} (hl : 2 ≤ r l) (he : 0 < e) (hμ : 0 ≤ μ)
    (hx : H x = (μ : ℂ) • x)
    (gap : ∀ y, γ * (⟪A (l + 1) y, y⟫_ℂ).re ≤ (⟪A (l + 1) y, A (l + 1) y⟫_ℂ).re) :
    γ ≤ 1 - cos (π / (r l + 1)) + 6 * μ := by
  rcases le_total (r l * μ) 1 with hs | hs
  · have hp := nonneg_iff_isPositive.mp (w.nonneg le_rfl)
    apply w.gap_le_small hl he hμ hs hx
    intro y hy
    rw [hp.isSymmetric]
    exact hp.forall_hasEigenvalue_iff_re_inner.mp
      (hp.forall_hasEigenvalue_of_quadraticForm_sq_ge gap) y hy
  have h := gap x
  rw [w.mean l le_rfl, show (⟪A (l + 1) x, A (l + 1) x⟫_ℂ).re = ‖A (l + 1) x‖ ^ 2 from
    inner_self_eq_norm_sq (𝕜 := ℂ) _] at h
  have h2 : γ ≤ 2 * μ := by
    apply le_of_mul_le_mul_right _ (mul_pos (by linarith : 0 < r l) he)
    linarith [w.second l le_rfl, mul_le_mul_of_nonneg_right hs he.le, mul_nonneg hμ he.le]
  linarith [cos_le_one (π / (r l + 1))]

end CenteredEstimate
end ProjectionGeometry.SpinWave
