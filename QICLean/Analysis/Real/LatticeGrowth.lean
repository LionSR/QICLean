/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.IntegerLattice
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Leading coefficients of lattice balls and spheres

The top term of the binomial expansion of a Delannoy number controls the
volume. The sphere recurrence gives its own leading term without needing
to differentiate an asymptotic equivalent.
-/

@[expose] public section

open Finset Filter Topology Asymptotics

namespace IntegerLattice

private theorem tendsto_choose_div (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.choose k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 (1 / k.factorial : ℝ)) := by
  have h := (isEquivalent_choose k).div
    (IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ) ^ k))
  apply h.tendsto_nhds_iff.mpr
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  have : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp

private theorem tendsto_small_choose {k d : ℕ} (hkd : k < d) :
    Tendsto (fun n : ℕ ↦ (n.choose k : ℝ) / (n : ℝ) ^ d) atTop (𝓝 0) := by
  have h := (tendsto_choose_div k).mul
    ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow (d - k))
  rw [zero_pow (by omega : d - k ≠ 0), mul_zero] at h
  apply h.congr
  intro n
  simp only [Function.comp_apply, inv_pow, div_eq_mul_inv]
  rw [mul_assoc, ← mul_inv, ← pow_add, Nat.add_sub_of_le hkd.le]

/-- Asymptotic volume of the integer ℓ¹ ball, allowing any fixed radial offset. -/
theorem tendsto_delannoy_div (d : ℕ) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (Nat.delannoy d n : ℝ) / ((n : ℝ) + c) ^ d) atTop
      (𝓝 ((2 : ℝ) ^ d / d.factorial)) := by
  let f := fun i n : ℕ ↦ (d.choose i : ℝ) * (n.choose i / (n : ℝ) ^ d) * 2 ^ i
  have h₀ : Tendsto (fun n ↦ ∑ i ∈ range d, f i n) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using
      (tendsto_finsetSum (f := f) (a := fun _ ↦ (0 : ℝ)) (range d) fun i hi ↦ by
        simpa only [f, mul_zero, zero_mul] using
          ((tendsto_small_choose (mem_range.mp hi)).const_mul (d.choose i : ℝ)).mul_const
            ((2 : ℝ) ^ i))
  have hd : Tendsto (f d) atTop (𝓝 ((2 : ℝ) ^ d / d.factorial)) := by
    simpa only [f, Nat.choose_self, Nat.cast_one, one_mul, mul_one, one_div, div_eq_mul_inv,
      mul_comm] using (tendsto_choose_div d).mul_const ((2 : ℝ) ^ d)
  have hs := (h₀.add hd).mul ((tendsto_natCast_div_add_atTop c).pow d)
  rw [zero_add, one_pow, mul_one] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by positivity)
  simp only [← sum_range_succ, Nat.delannoy_eq_sum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Finset.sum_div, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [div_pow]
  unfold f
  rw [show ∀ a b e : ℝ, a * (b / (n : ℝ) ^ d) * e = a * b * e / (n : ℝ) ^ d by
    intros; ring, div_mul_div_cancel₀ hn']

/-- Surface coefficient `2^(d+1)/d!`, including the two endpoints in dimension one. -/
theorem tendsto_card_sphere_div (d : ℕ) :
    Tendsto (fun n : ℕ ↦ ((sphere (d + 1) n).card : ℝ) / ((n : ℝ) + 1) ^ d)
      atTop (𝓝 ((2 : ℝ) ^ (d + 1) / d.factorial)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := (tendsto_delannoy_div d 2).add
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_delannoy_div d 1))
  rw [pow_succ, mul_two, add_div]
  refine h.congr fun n ↦ ?_
  simp only [card_sphere_succ, Nat.cast_add, Nat.cast_one, add_assoc,
    one_add_one_eq_two, add_div]

end IntegerLattice
