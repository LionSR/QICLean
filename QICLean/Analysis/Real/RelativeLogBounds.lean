/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.LogRatioBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Relative precision of both rational log approximations

The part of the Kaluza mass not yet used is bounded above by
the finite polynomial. This converts the sharp absolute error
into a geometric relative estimate at every order.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Real

variable {p : ℝ}

/-- The right endpoint bound can be expressed as a fraction of
the approximation itself. The fraction depends only on the log coordinate. -/
theorem reciprocalLogApprox_relative (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (1 - logCoordinate p ^ (2 * (n + 1))) * reciprocalLogApprox n p < (-log p)⁻¹ := by
  have hz := logCoordinate_mem_Ioo hp
  have hz₀ := hz.1
  have ht : 1 - ∑ i ∈ range n, kaluzaCoeff oddMoment i ≤
      kaluzaPolynomial oddMoment n (logCoordinate p ^ 2) := by
    unfold kaluzaPolynomial
    apply sub_le_sub_left
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm, ← pow_succ']
    exact mul_le_of_le_one_right (oddMoment_kaluza_pos _).le
      (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hz₀.le hz.2.le))
  have h := (reciprocalLogApprox_bounds hp n).2.trans_le
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht (two_pos.le))
      (pow_nonneg hz₀.le _))
  have he : logCoordinate p ^ (2 * n + 1) *
      (kaluzaPolynomial oddMoment n (logCoordinate p ^ 2) / 2) =
        logCoordinate p ^ (2 * (n + 1)) * reciprocalLogApprox n p := by
    rw [reciprocalLogApprox, show 2 * (n + 1) = 2 * n + 1 + 1 by omega, pow_succ _ (2 * n + 1)]
    field_simp
  rw [he] at h
  linarith

/-- Rational approximation from below to `-log p`. It is defined and exact at one. -/
noncomputable def negLogApprox (n : ℕ) (p : ℝ) : ℝ := (reciprocalLogApprox n p)⁻¹

/-- A relative enclosure of the logarithm, including zero log at `p = 1`. -/
theorem negLogApprox_bounds (hp : p ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    negLogApprox n p ∈ Set.Icc ((1 - logCoordinate p ^ (2 * (n + 1))) * (-log p)) (-log p) := by
  rcases hp.2.eq_or_lt with he | hl
  · simp [he, negLogApprox, reciprocalLogApprox, logCoordinate]
  have hm := neg_pos.mpr (log_neg hp.1 hl)
  have ht := sub_pos.mp (reciprocalLogApprox_geometric ⟨hp.1, hl⟩ n).1
  have hs := lt_trans (inv_pos.mpr hm) ht
  refine ⟨?_, (inv_lt_of_inv_lt₀ hm ht).le⟩
  rw [negLogApprox, ← one_div, le_div_iff₀ hs, mul_right_comm, ← le_div_iff₀ hm, one_div]
  exact (reciprocalLogApprox_relative ⟨hp.1, hl⟩ n).le

/-- With the argument reduced to the top half of the interval, each
additional correction divides the worst relative error by nine. -/
theorem negLogApprox_half_bounds (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    negLogApprox n p ∈ Set.Icc ((1 - (1 / 9 : ℝ) ^ (n + 1)) * (-log p)) (-log p) := by
  have hp₀ : 0 < p := by linarith [hp.1]
  have h := negLogApprox_bounds ⟨hp₀, hp.2⟩ n
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _)
    (neg_nonneg.mpr (log_nonpos hp₀.le hp.2))) h.1, h.2⟩
  rw [pow_mul]
  refine pow_le_pow_left₀ (sq_nonneg _) ?_ _
  have hu : logCoordinate p ≤ 1 / 3 := (div_le_iff₀ (add_pos one_pos hp₀)).mpr (by linarith [hp.1])
  have hl := (logCoordinate_mem_Icc ⟨hp₀.le, hp.2⟩).1
  nlinarith

end Real
