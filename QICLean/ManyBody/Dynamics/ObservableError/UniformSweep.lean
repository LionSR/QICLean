/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.ObservableError.Evolution
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity.Finset

/-!
# From a uniform propagation estimate to a sweep bound

Suppose that the local commutator budget grows by a factor at most `D`
throughout the time interval. Estimate the generator in the small-step
regime and both displacements in the large-step regime. Balancing the
two gives coefficients `2 (4 + D)` and `4 (1 + √(1 + 2 D))²` in the
first- and second-order bounds, linear in `D` at large volume.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody.LocalTerm

variable {V n : Type*} [DecidableEq V] [Fintype n] [DecidableEq n]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsLocalNet 𝓡]
  {l : List (LocalTerm 𝓡)} {v : ℕ} {b : ℝ}
  (hHerm : ∀ p ∈ l, p.op.IsHermitian) (hv : ∀ p ∈ l, p.support.card ≤ v)
  (hb : 0 ≤ b) (hl : ∀ S, cost l S ≤ b * S.card)
  {S : Finset V} {A : Matrix n n ℂ} (hA : A ∈ 𝓡 S)
  (δ : ℝ) (m : ℕ) {D : ℝ} (hD : 0 < D)
  (hg : ∀ r, |r| ≤ m * |δ| → ∀ M w, 0 ≤ w →
    CommBound 𝓡 M (fun Z ↦ w * Z.card) →
      ‖M * heisenbergEvolution (total l) r A - heisenbergEvolution (total l) r A * M‖ ≤
        2 * ‖A‖ * w * S.card * D)

include hHerm hb hl hA hD hg

/-- **Uniform propagation bound for a sweep of order `q`.** With
`x = 2 v b |δ|`, a scalar inequality is required only while `c x^q < 4`.
Outside this range the displacement estimate suffices. -/
theorem norm_pow_step_sub_le_of_growth (q : ℕ) {c κ : ℝ} (hc : 0 ≤ c)
    (hsmall : ∀ x : ℝ, 0 ≤ x → c * x ^ q < 4 → 2 * κ * D ≤ (q + 1 : ℝ) * c * (1 - x))
    (hgen : ∀ s w : ℝ, 0 ≤ w →
      κ * b * (2 * v * b * |s|) ^ q + 2 * v * b * |s| * w ≤ w →
        CommBound 𝓡 (generator l s - total l) (fun Z ↦ w * Z.card)) :
    ‖(unitaryStep l δ ^ m)ᴴ * A * unitaryStep l δ ^ m -
        heisenbergEvolution (total l) (m * δ) A‖ ≤
      c * ‖A‖ * S.card * b * (m * |δ|) * (2 * v * b * |δ|) ^ q := by
  by_cases hbig : 4 ≤ c * (2 * v * b * |δ|) ^ q
  · refine (norm_pow_step_sub_le_linear hHerm hl hA δ m).trans ?_
    have h := mul_le_mul_of_nonneg_right hbig
      (show 0 ≤ ‖A‖ * S.card * b * (m * |δ|) by positivity)
    linarith only [h]
  let B := (q + 1 : ℝ) * c / (2 * D)
  have hB : 0 ≤ B := by unfold B; positivity
  have hBD : 2 * B * D = (q + 1 : ℝ) * c := by unfold B; field_simp
  have hstep (s : ℝ) (hs : |s| ≤ |δ|) :
      CommBound 𝓡 (generator l s - total l)
        (fun Z ↦ (B * b * (2 * v * b * |s|) ^ q) * Z.card) := by
    have hx : c * (2 * v * b * |s|) ^ q < 4 :=
      lt_of_le_of_lt (by gcongr) (not_le.mp hbig)
    have hκ := hsmall _ (by positivity) hx
    rw [← hBD] at hκ
    have h : κ ≤ B * (1 - 2 * v * b * |s|) := by
      apply le_of_mul_le_mul_right _ hD
      linarith only [hκ]
    apply hgen s _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h
      (show 0 ≤ b * (2 * v * b * |s|) ^ q by positivity)]
  refine norm_pow_step_sub_le_of_defect hHerm A δ m q
    (fun k ↦ c * ‖A‖ * S.card * b * (k * |δ|) * (2 * v * b * |δ|) ^ q)
    (fun _ ↦ 2 * ‖A‖ * B * b * (2 * v * b) ^ q * S.card * D)
    (by simp) ?_ ?_
  · intro k hk s r hs hr
    have ht : |r| ≤ m * |δ| :=
      (le_add_of_nonneg_left (abs_nonneg s)).trans <|
        hr.le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (abs_nonneg _))
    refine (hg r ht _ _ (by positivity) (hstep s hs)).trans_eq ?_
    rw [mul_pow (2 * v * b)]
    ring
  · intro k _
    apply le_of_eq
    rw [div_eq_iff (by positivity : (q : ℝ) + 1 ≠ 0), pow_succ, mul_pow (2 * v * b)]
    push_cast
    linear_combination ‖A‖ * S.card * b * (2 * v * b) ^ q * |δ| ^ (q + 1) * hBD

include hv in
/-- First-order error for every step size. -/
theorem norm_pow_step_sub_le_growth :
    ‖(unitaryStep l δ ^ m)ᴴ * A * unitaryStep l δ ^ m -
        heisenbergEvolution (total l) (m * δ) A‖ ≤
      2 * (4 + D) * ‖A‖ * S.card * v * b ^ 2 * m * |δ| ^ 2 := by
  refine (norm_pow_step_sub_le_of_growth (v := v) hHerm hb hl hA δ m hD hg 1
    (c := 4 + D) (κ := 1) (by positivity) ?_ ?_).trans_eq ?_
  · intro x _ hx
    norm_num at hx ⊢
    linarith
  · intro s w hw hs
    apply commBound_generator hHerm hv hb hl s hw
    norm_num at hs
    linarith only [hs]
  · ring

include hv in
/-- Palindromic sweeps gain one power of the time step. Balancing
the two regimes gives a coefficient asymptotic to `8 D`. -/
theorem norm_pow_step_sub_le_symmetric_growth (hsymm : l.reverse = l) :
    ‖(unitaryStep l δ ^ m)ᴴ * A * unitaryStep l δ ^ m -
        heisenbergEvolution (total l) (m * δ) A‖ ≤
      4 * (1 + Real.sqrt (1 + 2 * D)) ^ 2 * ‖A‖ * S.card * (v : ℝ) ^ 2 *
        b ^ 3 * m * |δ| ^ 3 := by
  let a := 1 + Real.sqrt (1 + 2 * D)
  refine (norm_pow_step_sub_le_of_growth (v := v) hHerm hb hl hA δ m hD hg 2
    (c := a ^ 2) (κ := 3) (sq_nonneg _) ?_ ?_).trans_eq ?_
  · intro x _ hx
    have hax : a * x ≤ 2 := by nlinarith [sq_nonneg (a * x - 2)]
    have ha : a ^ 2 - 2 * a = 2 * D := by
      unfold a
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 + 2 * D by positivity)]
    push_cast
    linarith only [ha, mul_le_mul_of_nonneg_left hax (show 0 ≤ a by unfold a; positivity)]
  · intro s w hw hs
    apply commBound_generator_symmetric hHerm hv hb hl s hw hsymm
    linarith only [hs]
  · ring

end ManyBody.LocalTerm
