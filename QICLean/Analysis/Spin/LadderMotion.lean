/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.LadderBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential propagation in a weighted path metric

The point-to-set estimate costs only the source norm, regardless of
the number of target sites. The weight and the couplings can be
inhomogeneous. A constant potential recovers conservation of mass.
-/

@[expose] public section

open Real Finset

namespace SpinRotation

variable {n : ℕ}
local notation "Site" => Fin (n + 1)
local notation "Vec" => Fin (n + 1) → ℝ

variable {w : Fin n → ℝ} {q : Fin (n + 1) → ℝ} {K s : ℝ}

private theorem derivative_aux (w : Fin n → ℝ) (q x : Vec) (a t : ℝ) :
    HasDerivAt (fun u ↦ exp (a * u) * energy q (motion w x u))
      (exp (a * t) * (a * energy q (motion w x t) + flux w q (motion w x t))) t := by
  refine ((((hasDerivAt_id' t).const_mul a).exp).mul (hasDerivAt_energy w q x t)).congr_deriv ?_
  ring

/-- The same row bound controls positive and negative times. -/
theorem HasFluxBound.energy_le (h : HasFluxBound w q K) (x : Vec) (t : ℝ) :
    energy q (motion w x t) ≤ exp (2 * K * |t|) * energy q x := by
  rcases le_total 0 t with ht | ht
  · have hm : Antitone (fun u ↦ exp (-(2 * K) * u) * energy q (motion w x u)) := by
      refine antitone_of_deriv_nonpos (fun u ↦
        (derivative_aux _ _ _ _ u).differentiableAt) fun u ↦ ?_
      rw [(derivative_aux _ _ _ _ u).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      linarith only [(abs_le.mp (h.abs_flux_le (motion w x u))).2]
    have he := hm ht
    dsimp only at he
    rw [motion_zero, mul_zero, exp_zero, one_mul, neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
      at he
    rwa [abs_of_nonneg ht]
  have hm : Monotone (fun u ↦ exp (2 * K * u) * energy q (motion w x u)) := by
    refine monotone_of_deriv_nonneg (fun u ↦
      (derivative_aux _ _ _ _ u).differentiableAt) fun u ↦ ?_
    rw [(derivative_aux _ _ _ _ u).deriv]
    apply mul_nonneg (exp_pos _).le
    linarith only [(abs_le.mp (h.abs_flux_le (motion w x u))).1]
  have he := hm ht
  dsimp only at he
  rw [motion_zero, mul_zero, exp_zero, one_mul] at he
  rwa [abs_of_nonpos ht, mul_neg, exp_neg, le_inv_mul_iff₀ (exp_pos _)]

/-- Euclidean norm conservation for every real path generator. -/
theorem sum_sq_motion (w : Fin n → ℝ) (x : Vec) (t : ℝ) :
    ∑ j, motion w x t j ^ 2 = ∑ j, x j ^ 2 := by
  have h (u : ℝ) : HasDerivAt (fun v ↦ energy 0 (motion w x v)) 0 u := by
    refine (hasDerivAt_energy w 0 x u).congr_deriv ?_
    simp [flux_eq]
  have he := is_const_of_deriv_eq_zero (fun u ↦ (h u).differentiableAt)
    (fun u ↦ (h u).deriv) t 0
  simpa [energy] using he

/-- Unit vector at site `i`. -/
noncomputable def source (i : Site) (j : Site) : ℝ := if j = i then 1 else 0

@[simp] theorem energy_source (q : Vec) (i : Site) :
    energy q (source i) = exp (q i) ^ 2 := by simp [energy, source, ite_pow]

/-- Total squared amplitude in a target region, with distances measured
by the change in the potential from the starting point. -/
theorem HasFluxBound.sum_sq_le (h : HasFluxBound w q K) (i : Site) (S : Finset Site)
    {r : ℝ} (hr : ∀ j ∈ S, r ≤ q j - q i) (t : ℝ) :
    ∑ j ∈ S, motion w (source i) t j ^ 2 ≤ exp (K * |t| - r) ^ 2 := by
  let x := motion w (source i) t
  have h₁ := h.energy_le (source i) t
  rw [energy_source] at h₁
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < exp (r + q i) ^ 2)).mp
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ S, (exp (q j) * x j) ^ 2 := by
      refine sum_le_sum fun j hj ↦ ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le
        (exp_le_exp.mpr (by linarith [hr j hj])) _) (sq_nonneg _)
    _ ≤ energy q x := sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    _ ≤ _ := h₁.trans_eq (by
      rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, ← exp_add]
      push_cast
      congr 1
      ring)

/-- A uniform potential increment bound and incident angular-speed
budget suffice, including at the two boundary sites. -/
theorem hasFluxBound_of_row (hs : 0 ≤ s) (hq : ∀ i : Fin n, |q i.succ - q i.castSucc| ≤ s)
    (hw : ∀ j, row (fun i ↦ |w i|) j ≤ K) : HasFluxBound w q (K * sinh s) := by
  intro j
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw j) (sinh_nonneg_iff.mpr hs))
  rw [row, row, sum_mul]
  exact sum_le_sum fun i _ ↦ by
    rw [abs_mul, abs_sinh]
    exact mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr (hq i)) (abs_nonneg _)

end SpinRotation
