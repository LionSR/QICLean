/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.UniformChainMoment
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import QICLean.Analysis.Real.IsingInformation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite-chain lower bound on tilted amplitudes

The signed moment grows at its infinite-chain rate up to a factor
of two as long as the chain is sufficiently long. Consequently a
single site attains that exponent up to a logarithmic correction.
-/

@[expose] public section

open Real Finset

namespace SpinRotation

variable {n : ℕ}
local notation "Site" => Fin (n + 1)
local notation "Vec" => Fin (n + 1) → ℝ

variable {s t T : ℝ}

/-- Sufficient number of edges per unit time in the reflection argument. -/
noncomputable def horizon (s : ℝ) : ℝ := 4 + s + 2 * sinh (s + 1)

theorem horizon_mono : Monotone horizon := by
  intro s u h
  unfold horizon
  gcongr
  exact sinh_le_sinh.mpr (by linarith)

private theorem far_end_le (hs : 0 ≤ s) (hT : 1 ≤ T) (hn : horizon s * T ≤ n)
    (ht : 0 ≤ t) (ht' : t ≤ T) :
    |edgeAmplitude t (Fin.last n) * reflected s (n + 1)| ≤ 2 * exp (-(4 * T)) := by
  rw [abs_mul]
  refine (mul_le_mul (abs_edgeAmplitude_le (show 0 ≤ s + 1 by positivity) _ _)
    (abs_reflected_le hs _) (abs_nonneg _) (exp_pos _).le).trans ?_
  rw [mul_left_comm, ← exp_add, mul_le_mul_iff_right₀ zero_lt_two, exp_le_exp, Fin.val_last,
    abs_of_nonneg ht, Nat.cast_add, Nat.cast_one]
  unfold horizon at hn
  have h₁ := mul_le_mul_of_nonneg_left ht' (sinh_nonneg_iff.mpr (show 0 ≤ s + 1 by positivity))
  linarith [mul_le_mul_of_nonneg_left hT hs]

private theorem derivative (n : ℕ) (s t : ℝ) :
    HasDerivAt (fun u ↦ exp (-(2 * sinh s) * u) * reflectedMoment n s u)
      (-(exp (-(2 * sinh s) * t) * (edgeAmplitude t (Fin.last n) * reflected s (n + 1)))) t := by
  refine ((((hasDerivAt_id' t).const_mul (-(2 * sinh s))).exp).mul
    (hasDerivAt_reflectedMoment n s t)).congr_deriv ?_
  ring

/-- Uniform lower estimate with a single-site initial condition. -/
theorem reflectedMoment_lower (hs : 0 ≤ s) (hT : 1 ≤ T) (hn : horizon s * T ≤ n) :
    exp (2 * sinh s * T) / 2 ≤ reflectedMoment n s T := by
  let f (u : ℝ) := exp (-(2 * sinh s) * u) * reflectedMoment n s u
  have h : 0 ≤ f T - reflected s 0 + 2 * exp (-(4 * T)) * T := by
    refine nonneg_of_hasDerivAt_Icc (f := fun u ↦ f u - reflected s 0 + 2 * exp (-(4 * T)) * u)
      (by linarith) (by simp [f]) (fun y ↦ ((derivative n s y).sub_const _).add
        ((hasDerivAt_id' y).const_mul _)) ?_
    intro y hy hy'
    rw [mul_one, neg_add_eq_sub, sub_nonneg]
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hy))).trans
      (far_end_le hs hT hn hy hy')
  have h₁ : 2 * exp (-(4 * T)) * T ≤ 1 / 2 := by
    rw [exp_neg]
    field_simp
    linarith [add_one_le_exp (4 * T)]
  have h₂ : 1 / 2 ≤ f T := by linarith [one_le_reflected_zero s]
  rw [show f T = reflectedMoment n s T / exp (2 * sinh s * T) by
    unfold f
    rw [neg_mul, exp_neg, div_eq_inv_mul], le_div_iff₀ (exp_pos _)] at h₂
  linarith

/-- One coefficient recovers the tilted exponential growth up to the
number of sites and an absolute constant. -/
theorem exists_tilted_edgeAmplitude (hs : 0 ≤ s) (hT : 1 ≤ T) (hn : horizon s * T ≤ n) :
    ∃ j : Site, exp (2 * sinh s * T - s * j.val - log (4 * (n + 1 : ℝ))) ≤
      |edgeAmplitude T j| := by
  by_contra! h
  have hh : 0 < (n : ℝ) + 1 := by positivity
  have h₁ : reflectedMoment n s T < exp (2 * sinh s * T) / 2 := by
    calc
      _ < ∑ _ : Site, exp (2 * sinh s * T) / (2 * (n + 1 : ℝ)) := by
        refine sum_lt_sum_of_nonempty univ_nonempty fun j _ ↦ ?_
        refine (le_abs_self _).trans_lt ?_
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_left (abs_reflected_le hs _) (abs_nonneg _)).trans_lt ?_
        refine (mul_lt_mul_of_pos_right (h j) (by positivity : 0 < 2 * exp (s * j.val))).trans_eq ?_
        rw [exp_sub, exp_sub, exp_log (by positivity)]
        field_simp
        norm_num
      _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp
  exact (reflectedMoment_lower hs hT hn).not_gt h₁

end SpinRotation
