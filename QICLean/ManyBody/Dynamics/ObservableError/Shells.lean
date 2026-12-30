/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.ObservableError.CommutatorGrowth
import QICLean.Analysis.Real.FactorialCutoff
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Testing a local commutator bound against a quasi-local operator

Use a sequence of approximants on nested regions. When the commutator
budget grows polynomially in the shell index and the approximation error
decays exponentially, the resulting bound is independent of the number of
sites. No tensor-factor decomposition or conditional expectation is used.
-/

@[expose] public section

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ManyBody.CommBound

variable {V n : Type*} [Fintype n] [DecidableEq n]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsLocalNet 𝓡]
  {M U : Matrix n n ℂ} {W : Finset V → ℝ}

private theorem exp_two : 7 ≤ Real.exp 2 := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

private theorem shell_sum (d j : ℕ) :
    Real.exp (-((d : ℝ) + 2) * (j + 1 : ℝ)) +
      Real.exp (-((d : ℝ) + 2) * (j + 1 + 1 : ℝ)) ≤
        3 / 2 * Real.exp (-((d : ℝ) + 2) * (j + 1 : ℝ)) := by
  rw [mul_add _ ((j : ℝ) + 1) 1, mul_one, Real.exp_add]
  have h : Real.exp (-((d : ℝ) + 2)) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by
      linarith [exp_two, Real.exp_le_exp.mpr (show 2 ≤ (d : ℝ) + 2 by simp)])
  linarith only [mul_le_mul_of_nonneg_left h
    (Real.exp_pos (-((d : ℝ) + 2) * (j + 1 : ℝ))).le]

private theorem shell_step (d j : ℕ) :
    3 * Real.exp (-((d : ℝ) + 2) * (j + 1 : ℝ)) * (j + 1 + 1 : ℝ) ^ d ≤
      Real.exp (-2 * (j : ℝ)) / 2 - Real.exp (-2 * (j + 1 : ℝ)) / 2 := by
  have h : (j + 1 + 1 : ℝ) ^ d ≤ Real.exp (d * (j + 1 : ℝ)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [mul_assoc, ← Real.exp_add,
    show -((d : ℝ) + 2) * (j + 1 : ℝ) + d * (j + 1 : ℝ) = -2 * (j + 1 : ℝ) by ring,
    show Real.exp (-2 * (j : ℝ)) = Real.exp 2 * Real.exp (-2 * (j + 1 : ℝ)) by
      rw [← Real.exp_add]; congr 1; ring]
  linarith only [mul_le_mul_of_nonneg_right exp_two (Real.exp_pos (-2 * (j + 1 : ℝ))).le]

/-- **Shell summation.** Suppose `U` admits approximants on `L j` with
error `exp (-(d+2)(j+1))`. A commutator budget `C (j+1)^d` on these
regions suffices for an absolute bound `5 C / 2`. -/
theorem against_shells (hM : CommBound 𝓡 M W)
    {L : ℕ → Finset V} (hL : Monotone L) (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hW : ∀ j : ℕ, W (L j) ≤ C * (j + 1 : ℝ) ^ d)
    (P : ℕ → Matrix n n ℂ) (hP : ∀ j, P j ∈ 𝓡 (L j)) (hP0 : ‖P 0‖ ≤ 1)
    (he : ∀ j : ℕ, ‖U - P j‖ ≤ Real.exp (-((d : ℝ) + 2) * (j + 1 : ℝ))) :
    ‖M * U - U * M‖ ≤ 5 / 2 * C := by
  have hstep (j : ℕ) : ‖M * (P (j + 1) - P j) - (P (j + 1) - P j) * M‖ ≤
      C * (Real.exp (-2 * (j : ℝ)) / 2 - Real.exp (-2 * (j + 1 : ℝ)) / 2) := by
    have hdiff : ‖P (j + 1) - P j‖ ≤ 3 / 2 * Real.exp (-((d : ℝ) + 2) * (j + 1 : ℝ)) := by
      rw [norm_sub_rev]
      refine (norm_sub_le_norm_sub_add_norm_sub _ U _).trans ?_
      rw [norm_sub_rev (P j)]
      refine (add_le_add (he j) (he (j + 1))).trans ?_
      push_cast
      exact shell_sum d j
    have hm := hM (sub_mem (hP (j + 1)) (IsLocalNet.mono (hL j.le_succ) (hP j)))
    refine hm.trans ((mul_le_mul_of_nonneg_left (hW (j + 1)) (by positivity)).trans ?_)
    push_cast
    calc
      _ ≤ 2 * (3 / 2 * Real.exp (-((d : ℝ) + 2) * (j + 1 : ℝ))) *
            (C * (j + 1 + 1 : ℝ) ^ d) := by gcongr
      _ = C * (3 * Real.exp (-((d : ℝ) + 2) * (j + 1 : ℝ)) * (j + 1 + 1 : ℝ) ^ d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (shell_step d j) hC
  have hbound (j : ℕ) :
      ‖M * P j - P j * M‖ ≤ C * (5 / 2 - Real.exp (-2 * (j : ℝ)) / 2) := by
    induction j with
    | zero =>
      have h := (hM (hP 0)).trans (mul_le_mul_of_nonneg_left (hW 0) (by positivity))
      norm_num at h ⊢
      linarith only [h, mul_le_mul_of_nonneg_right hP0 hC]
    | succ j ih =>
      refine (norm_le_norm_sub_add _ (M * P j - P j * M)).trans ?_
      rw [sub_sub_sub_comm, ← mul_sub, ← sub_mul]
      push_cast
      exact (add_le_add (hstep j) ih).trans_eq (by ring)
  have ht : Tendsto P atTop (𝓝 U) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine squeeze_zero (fun j ↦ norm_nonneg _) (fun j ↦ ?_) hz
    rw [norm_sub_rev]
    refine (he j).trans (Real.exp_le_exp.mpr ?_)
    have hj : 0 ≤ (j : ℝ) := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  refine le_of_tendsto (((ht.const_mul M).sub (ht.mul_const M)).norm)
    (Eventually.of_forall fun j ↦ (hbound j).trans ?_)
  rw [mul_comm (5 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hC

end ManyBody.CommBound
