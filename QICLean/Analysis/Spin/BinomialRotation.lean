/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.SpinMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Binomial rotation of a spin ladder

The spin weights transport the initial basis vector along the chain
with amplitudes `√(n.choose j) sin(t)^j cos(t)^(n-j)`. We differentiate
a linear combination in an arbitrary normed space. Its derivative has
one summand per edge, so there are no boundary conventions.
-/

@[expose] public section

open Finset Matrix Real

namespace SpinRotation

variable {n : ℕ}

/-- Real amplitude of level `j` after rotation through angle `2t`. -/
noncomputable def amplitude (n j : ℕ) (t : ℝ) : ℝ :=
  √(n.choose j : ℝ) * sin t ^ j * cos t ^ (n - j)

@[simp] theorem amplitude_zero (n j : ℕ) :
    amplitude n j 0 = if j = 0 then 1 else 0 := by
  by_cases h : j = 0
  · simp [amplitude, h]
  simp [amplitude, h, zero_pow h]

@[simp] theorem amplitude_pi_div_two (i : Fin (n + 1)) :
    amplitude n i (π / 2) = if i = Fin.last n then 1 else 0 := by
  by_cases h : i = Fin.last n
  · simp [amplitude, h]
  have hi : n - i.val ≠ 0 := by rw [Fin.ext_iff, Fin.val_last] at h; omega
  simp [amplitude, h, zero_pow hi]

theorem spinWeight_nonneg (n j : ℕ) : 0 ≤ spinWeight n j := sqrt_nonneg _

theorem spinWeight_le (i : Fin n) : spinWeight n i ≤ ((n : ℝ) + 1) / 2 := by
  rw [spinWeight, sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [sq_nonneg ((i.val : ℝ) + 1 - (n - i.val : ℝ))]⟩

private theorem balance (i : Fin n) :
    (n.choose (i.val + 1) : ℝ) * (i.val + 1 : ℝ) = n.choose i.val * ((n : ℝ) - i.val) := by
  have h := congrArg (fun k : ℕ ↦ (k : ℝ)) (Nat.choose_succ_right_eq n i.val)
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub i.isLt.le] using h

/-- The upward contribution to the derivative of the adjacent amplitude. -/
theorem spinWeight_mul_choose (i : Fin n) :
    spinWeight n i * √(n.choose i : ℝ) = √(n.choose (i.val + 1) : ℝ) * (i.val + 1 : ℝ) := by
  have h : 0 ≤ (n : ℝ) - i.val := sub_nonneg.mpr (by exact_mod_cast i.isLt.le)
  apply (sq_eq_sq₀ (mul_nonneg (spinWeight_nonneg _ _) (sqrt_nonneg _)) (by positivity)).mp
  rw [mul_pow, mul_pow, spinWeight, sq_sqrt (by positivity), sq_sqrt (by positivity),
    sq_sqrt (by positivity)]
  linear_combination -((i.val : ℝ) + 1) * balance i

/-- The downward contribution to the derivative. -/
theorem spinWeight_mul_choose_succ (i : Fin n) :
    spinWeight n i * √(n.choose (i.val + 1) : ℝ) = √(n.choose i : ℝ) * ((n : ℝ) - i.val) := by
  have h : 0 ≤ (n : ℝ) - i.val := sub_nonneg.mpr (by exact_mod_cast i.isLt.le)
  apply (sq_eq_sq₀ (mul_nonneg (spinWeight_nonneg _ _) (sqrt_nonneg _)) (by positivity)).mp
  rw [mul_pow, mul_pow, spinWeight, sq_sqrt (by positivity), sq_sqrt (by positivity),
    sq_sqrt (by positivity)]
  linear_combination ((n : ℝ) - i.val) * balance i

private noncomputable def up (n j : ℕ) (t : ℝ) : ℝ :=
  √(n.choose j : ℝ) * j * sin t ^ (j - 1) * cos t ^ (n - j) * cos t

private noncomputable def down (n j : ℕ) (t : ℝ) : ℝ :=
  √(n.choose j : ℝ) * (n - j : ℕ) * sin t ^ j * cos t ^ (n - j - 1) * sin t

private theorem hasDerivAt_amplitude (n j : ℕ) (t : ℝ) :
    HasDerivAt (amplitude n j) (up n j t - down n j t) t := by
  refine ((((hasDerivAt_sin t).pow j).const_mul √(n.choose j : ℝ)).mul
    ((hasDerivAt_cos t).pow (n - j))).congr_deriv ?_
  simp only [up, down, Pi.pow_apply]
  ring

private theorem up_succ (i : Fin n) (t : ℝ) :
    up n i.succ t = spinWeight n i * amplitude n i t := by
  simp only [up, Fin.val_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, amplitude,
    ← spinWeight_mul_choose i, ← mul_assoc]
  rw [show n - i.val = n - (i.val + 1) + 1 by omega, pow_succ]
  ring

private theorem down_castSucc (i : Fin n) (t : ℝ) :
    down n i.castSucc t = spinWeight n i * amplitude n i.succ t := by
  simp only [down, Fin.val_castSucc, Nat.cast_sub i.isLt.le, amplitude, Fin.val_succ,
    ← spinWeight_mul_choose_succ i, ← Nat.sub_sub, pow_succ (sin t)]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The trajectory through the initial level along a spin ladder. -/
noncomputable def packet (V : Fin (n + 1) → E) (t : ℝ) : E :=
  ∑ i : Fin (n + 1), amplitude n i t • V i

@[simp] theorem packet_zero (V : Fin (n + 1) → E) : packet V 0 = V 0 := by
  have h (i : Fin (n + 1)) : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Fin.ext h, by simp +contextual⟩
  simp [packet, h]

@[simp] theorem packet_pi_div_two (V : Fin (n + 1) → E) :
    packet V (π / 2) = V (Fin.last n) := by
  simp [packet]

/-- The generator of this rotation is a weighted sum of adjacent rotations. -/
theorem hasDerivAt_packet (V : Fin (n + 1) → E) (t : ℝ) :
    HasDerivAt (packet V)
      (∑ i : Fin n, spinWeight n i •
        (amplitude n i t • V i.succ - amplitude n i.succ t • V i.castSucc)) t := by
  refine (HasDerivAt.fun_sum (u := univ) (fun (i : Fin (n + 1)) _ ↦
    (hasDerivAt_amplitude n i t).smul_const (V i))).congr_deriv ?_
  simp only [sub_smul, smul_sub, sum_sub_distrib, smul_smul]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i : Fin (n + 1) ↦ down n i t • V i)]
  have h₀ : up n (0 : Fin (n + 1)) t = 0 := by simp [up]
  have h₁ : down n (Fin.last n) t = 0 := by simp [down]
  simp only [h₀, h₁, zero_smul, zero_add, add_zero, up_succ, down_castSucc]

end SpinRotation
