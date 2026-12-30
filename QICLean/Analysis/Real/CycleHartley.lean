/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Analysis.Real.CycleLaplacianFourier
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real Fourier modes of a cycle

The Hartley functions cos + sin give a real orthogonal basis without
separate cases for zero and the possible frequency of order two.
Their squared norm is the number of sites.
-/

@[expose] public section

noncomputable section

open Finset AddChar

namespace ZMod

variable {N : ℕ} [NeZero N]

/-- A Hartley coefficient, symmetric in the frequency and the site. -/
def hartley (j i : ZMod N) : ℝ := (stdAddChar (j * i)).re + (stdAddChar (j * i)).im

/-- Eigenvalue of half the combinatorial cycle Laplacian at frequency `j`. -/
def cycleEnergy (j : ZMod N) : ℝ := 1 - (stdAddChar j).re

theorem cycleEnergy_intCast (N : ℕ) [NeZero N] (j : ℤ) :
    cycleEnergy (j : ZMod N) = 1 - Real.cos (2 * Real.pi * j / N) := by
  rw [cycleEnergy, stdAddChar_coe, ← Complex.exp_ofReal_mul_I_re]
  push_cast
  congr 3
  ring

theorem cycleEnergy_mem (j : ZMod N) : cycleEnergy j ∈ Set.Icc (0 : ℝ) 2 := by
  have h : cycleEnergy j = 1 - Real.cos (2 * Real.pi * j.val / N) := by
    simpa using cycleEnergy_intCast N (j.val : ℤ)
  rw [h]
  exact ⟨sub_nonneg.mpr (Real.cos_le_one _),
    by linarith [Real.neg_one_le_cos (2 * Real.pi * j.val / N)]⟩

theorem sum_cycleEnergy (hN : 2 ≤ N) : ∑ j : ZMod N, cycleEnergy j = N := by
  have : Fact (1 < N) := ⟨hN⟩
  have h := AddChar.sum_mulShift (1 : ZMod N) (isPrimitive_stdAddChar N)
  simp only [mul_one, one_ne_zero, ite_false, Nat.cast_zero] at h
  simp [cycleEnergy, sum_sub_distrib, ← Complex.re_sum, h, ZMod.card]

theorem hartley_equation (j i : ZMod N) :
    hartley j (i - 1) + hartley j (i + 1) = 2 * (1 - cycleEnergy j) * hartley j i := by
  simp only [hartley, cycleEnergy, mul_add, mul_neg, mul_one, sub_eq_add_neg,
    map_add_eq_mul, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj,
    Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem hartley_orthogonal (i l : ZMod N) :
    ∑ j, hartley j i * hartley j l = if i = l then (N : ℝ) else 0 := by
  have he (j : ZMod N) : hartley j i * hartley j l =
      (stdAddChar (j * (i - l))).re + (stdAddChar (j * (i + l))).im := by
    simp only [hartley, mul_add, mul_neg, sub_eq_add_neg, map_add_eq_mul,
      AddChar.map_neg_eq_inv,
      AddChar.inv_apply_eq_conj, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  simp only [he, sum_add_distrib, ← Complex.re_sum, ← Complex.im_sum,
    sum_mulShift _ (isPrimitive_stdAddChar N), sub_eq_zero, ZMod.card, Complex.natCast_im,
    Complex.natCast_re, add_zero]
  split <;> simp

theorem hartley_norm_sq (j : ZMod N) : ∑ i, hartley j i ^ 2 = N := by
  have he (i : ZMod N) : hartley j i = hartley i j := by simp [hartley, mul_comm j]
  simp only [he, sq, hartley_orthogonal, ite_true]

end ZMod
