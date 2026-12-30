/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.Ladder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Weighted flux along a path

For a real potential `q`, conjugating the adjacent rotations by
`diag(exp q)` introduces a symmetric part with edge weights
`w sinh(Δq)`. The logarithmic norm is bounded by the maximum absolute
row sum. Only the real differential equation is needed in this step.
-/

@[expose] public section

open Real Finset

namespace SpinRotation

variable {n : ℕ}
local notation "Site" => Fin (n + 1)
local notation "Vec" => Fin (n + 1) → ℝ

/-- Sum of incident edge weights, with the endpoints counted once. -/
noncomputable def row (r : Fin n → ℝ) (j : Site) : ℝ :=
  ∑ i with j = i.castSucc ∨ j = i.succ, r i

theorem sum_row (r : Fin n → ℝ) (f : Vec) :
    ∑ j : Site, row r j * f j =
      ∑ i : Fin n, r i * (f i.castSucc + f i.succ) := by
  simp only [row, sum_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  have h (j : Site) : (if j = i.castSucc ∨ j = i.succ then r i else 0) * f j =
      (if j = i.castSucc then r i * f j else 0) + (if j = i.succ then r i * f j else 0) := by
    have hne : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
    split_ifs <;> grind
  simp [h, sum_add_distrib, mul_add]

/-- A bound on the two incident, tilted angular speeds at every vertex. -/
def HasFluxBound (w : Fin n → ℝ) (q : Vec) (K : ℝ) : Prop :=
  ∀ j : Site, row (fun i : Fin n ↦ |w i * sinh (q i.succ - q i.castSucc)|) j ≤ K

/-- Squared Euclidean norm in the tilted basis. -/
noncomputable def energy (q x : Vec) : ℝ :=
  ∑ j : Site, (exp (q j) * x j) ^ 2

theorem energy_nonneg (q x : Vec) : 0 ≤ energy q x := sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Weighted derivative in site coordinates. -/
noncomputable def flux (w : Fin n → ℝ) (q x : Vec) : ℝ :=
  ∑ j : Site, drift w x j * (2 * exp (q j) ^ 2 * x j)

/-- The edge representation of the weighted derivative. -/
theorem flux_eq (w : Fin n → ℝ) (q x : Vec) :
    flux w q x = ∑ i : Fin n, 4 * (w i * sinh (q i.succ - q i.castSucc)) *
      (exp (q i.castSucc) * x i.castSucc) * (exp (q i.succ) * x i.succ) := by
  have h := sum_drift w x fun j ↦ 2 * exp (q j) ^ 2 * x j
  simp only [smul_eq_mul] at h
  rw [flux, h]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sinh_eq, neg_sub, exp_sub, exp_sub]
  field_simp
  ring

/-- Absolute derivative estimate for both time directions. -/
theorem HasFluxBound.abs_flux_le {w : Fin n → ℝ} {q : Vec} {K : ℝ}
    (h : HasFluxBound w q K) (x : Vec) :
    |flux w q x| ≤ 2 * K * energy q x := by
  let f (j : Site) := exp (q j) * x j
  let r (i : Fin n) := |w i * sinh (q i.succ - q i.castSucc)|
  rw [flux_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin n, 2 * (r i * (f i.castSucc ^ 2 + f i.succ ^ 2)) := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have ht : 2 * |f i.castSucc| * |f i.succ| ≤ f i.castSucc ^ 2 + f i.succ ^ 2 := by
        nlinarith [sq_nonneg (|f i.castSucc| - |f i.succ|), sq_abs (f i.castSucc),
          sq_abs (f i.succ)]
      change 4 * r i * |f i.castSucc| * |f i.succ| ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ r i from abs_nonneg _)]
    _ = 2 * ∑ j, row r j * f j ^ 2 := by rw [sum_row r (fun j ↦ f j ^ 2), Finset.mul_sum]
    _ ≤ _ := by
      rw [energy, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      rw [Finset.mul_sum]
      exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h j) (sq_nonneg _)

theorem hasDerivAt_energy (w : Fin n → ℝ) (q x : Vec) (t : ℝ) :
    HasDerivAt (fun s ↦ energy q (motion w x s)) (flux w q (motion w x t)) t := by
  apply HasDerivAt.fun_sum
  intro j _
  refine (((hasDerivAt_pi.mp (hasDerivAt_motion w x t) j).const_mul
    (exp (q j))).pow 2).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

end SpinRotation
