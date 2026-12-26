/-
Copyright (c) 2026 Sirui Lu and QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import QICLean.Spectral.Jordan.BlockPower
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Positivity

/-!
# Polynomial scaling of one Jordan block

This file derives the source-shaped polynomial-exponential scaling of a
single Jordan block from Wolf's Equation (8.104).  For a block of dimension
`D`, eigenvalue `a` with `0 < ‖a‖ ≤ 1`, and `D - 1 ≤ n`, the norm of its
`n`-th power is bounded above and below by explicit positive constants times

`‖a‖ ^ n * n ^ (D - 1)`.

In the application to Wolf's Theorem "Asymptotic convergence I", `‖a‖` is
the largest subperipheral modulus `μ` and `D` is the largest corresponding
Jordan-block dimension `d_μ`.  Selecting that block from a Jordan normal form,
proving eventual dominance in the block direct sum, and passing from a chosen
similarity factor to Wolf's infimum `κ_T` are deliberately outside this file.
The assumption `0 < ‖a‖` also records the source boundary at `μ = 0`, where a
nontrivial nilpotent block has nonzero small positive powers but the displayed
scaling factor vanishes.

Source: Wolf (2012), Chapter 8, Equations (8.104), (8.106), and (8.107), local
source `Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 1197--1214
and 1225--1266.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

private theorem div_pow_le_choose_cast (n k : ℕ) (hk : k ≤ n) :
    ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hkm : k ≤ m := by omega
      by_cases hk0 : k = 0
      · subst k
        simp
      · have hkpos : 0 < (k : ℝ) := by positivity
        have hksuccpos : 0 < (k + 1 : ℝ) := by positivity
        have hratio : ((m + 1 : ℕ) : ℝ) / (k + 1 : ℕ) ≤ (m : ℝ) / k := by
          norm_num only [Nat.cast_add, Nat.cast_one]
          rw [div_le_div_iff₀ hksuccpos hkpos]
          have hkmR : (k : ℝ) ≤ m := by exact_mod_cast hkm
          linarith
        have hpowratio :
            (((m + 1 : ℕ) : ℝ) / (k + 1 : ℕ)) ^ k ≤ ((m : ℝ) / k) ^ k := by
          gcongr
        have hih := ih m hkm
        calc
          (((m + 1 : ℕ) : ℝ) / (k + 1 : ℕ)) ^ (k + 1) =
              (((m + 1 : ℕ) : ℝ) / (k + 1 : ℕ)) ^ k *
                (((m + 1 : ℕ) : ℝ) / (k + 1 : ℕ)) := by rw [pow_succ]
          _ ≤ ((m : ℝ) / k) ^ k * (((m + 1 : ℕ) : ℝ) / (k + 1 : ℕ)) := by
            gcongr
          _ ≤ (m.choose k : ℝ) * (((m + 1 : ℕ) : ℝ) / (k + 1 : ℕ)) := by
            gcongr
          _ = ((m + 1).choose (k + 1) : ℝ) := by
            field_simp
            exact_mod_cast (by
              simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq m k))

/-- The lower polynomial-exponential estimate for one Jordan block, obtained
from the lower half of Wolf's Equation (8.104) with `k₀ = D - 1` and
`(n / k₀) ^ k₀ ≤ n.choose k₀`.

The hypotheses `0 < ‖a‖` and `D - 1 ≤ n` make explicit the positive-modulus
and sufficiently-large-positive-power range used by the source argument. -/
theorem le_l2_opNorm_jordanBlock_pow_polynomial (D : ℕ) [NeZero D]
    (a : ℂ) (n : ℕ) (ha : 0 < ‖a‖) (hn : D - 1 ≤ n) :
    ((‖a‖ * (D - 1 : ℕ))⁻¹) ^ (D - 1) * ‖a‖ ^ n *
        (n : ℝ) ^ (D - 1) ≤ ‖jordanBlock D a ^ n‖ := by
  let k := D - 1
  have hk : k ≤ min n (D - 1) := le_min hn le_rfl
  have hbase := le_l2_opNorm_jordanBlock_pow D a n k hk
  by_cases hk0 : k = 0
  · simpa [k, hk0] using hbase
  · have hkpos : 0 < (k : ℝ) := by positivity
    have hchoose : ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ) :=
      div_pow_le_choose_cast n k hn
    have hpow : ‖a‖ ^ n = ‖a‖ ^ (n - k) * ‖a‖ ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    have halg : ((‖a‖ * (k : ℝ))⁻¹) ^ k * ‖a‖ ^ n * (n : ℝ) ^ k =
        ‖a‖ ^ (n - k) * ((n : ℝ) / (k : ℝ)) ^ k := by
      rw [hpow]
      field_simp [mul_pow]
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp [ha.ne', hkpos.ne']
    change ((‖a‖ * (k : ℝ))⁻¹) ^ k * ‖a‖ ^ n * (n : ℝ) ^ k ≤ _
    calc
      ((‖a‖ * (k : ℝ))⁻¹) ^ k * ‖a‖ ^ n * (n : ℝ) ^ k =
          ‖a‖ ^ (n - k) * ((n : ℝ) / (k : ℝ)) ^ k := halg
      _ ≤ ‖a‖ ^ (n - k) * (n.choose k : ℝ) := by gcongr
      _ ≤ ‖jordanBlock D a ^ n‖ := hbase

/-- An explicit upper polynomial-exponential estimate for one Jordan block,
derived from the upper half of Wolf's Equation (8.104).  The constant
`D * ‖a‖⁻¹ ^ (D - 1)` is deliberately block-local; Wolf only asserts the
existence of a global `C₂` after the eventual largest-block argument. -/
theorem l2_opNorm_jordanBlock_pow_le_polynomial (D : ℕ) [NeZero D]
    (a : ℂ) (n : ℕ) (ha : 0 < ‖a‖) (ha1 : ‖a‖ ≤ 1)
    (hn : D - 1 ≤ n) :
    ‖jordanBlock D a ^ n‖ ≤
      (D : ℝ) * (‖a‖⁻¹) ^ (D - 1) * ‖a‖ ^ n *
        (n : ℝ) ^ (D - 1) := by
  have hsum := l2_opNorm_jordanBlock_pow_le D a n
  rw [min_eq_right hn, Nat.sub_add_cancel NeZero.one_le] at hsum
  have hterm (k : ℕ) (hk : k ∈ Finset.range D) :
      ‖a‖ ^ (n - k) * (n.choose k : ℝ) ≤ ‖a‖ ^ (n - (D - 1)) * (n : ℝ) ^ (D - 1) := by
    rw [Finset.mem_range] at hk
    gcongr ?_ * ?_
    · exact pow_le_pow_of_le_one ha.le ha1 (by omega)
    · refine (by exact_mod_cast Nat.choose_le_pow n k : (n.choose k : ℝ) ≤ (n : ℝ) ^ k).trans ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · rw [show k = D - 1 by omega]
      · exact pow_le_pow_right₀ (by exact_mod_cast hn0) (by omega)
  refine (hsum.trans (Finset.sum_le_card_nsmul _ _ _ hterm)).trans_eq ?_
  rw [Finset.card_range, nsmul_eq_mul, pow_sub₀ _ ha.ne' hn, inv_pow]
  ring

/-- Two-sided polynomial-exponential scaling for one positive-modulus Jordan
block.  This is the single-block prerequisite used in Wolf's proof of
Equations (8.106)--(8.107), not the full channel theorem. -/
theorem l2_opNorm_jordanBlock_pow_polynomial_bounds (D : ℕ) [NeZero D]
    (a : ℂ) (n : ℕ) (ha : 0 < ‖a‖) (ha1 : ‖a‖ ≤ 1)
    (hn : D - 1 ≤ n) :
    ((‖a‖ * (D - 1 : ℕ))⁻¹) ^ (D - 1) * ‖a‖ ^ n *
          (n : ℝ) ^ (D - 1) ≤ ‖jordanBlock D a ^ n‖ ∧
      ‖jordanBlock D a ^ n‖ ≤
        (D : ℝ) * (‖a‖⁻¹) ^ (D - 1) * ‖a‖ ^ n *
          (n : ℝ) ^ (D - 1) :=
  ⟨le_l2_opNorm_jordanBlock_pow_polynomial D a n ha hn,
    l2_opNorm_jordanBlock_pow_le_polynomial D a n ha ha1 hn⟩

end Matrix
