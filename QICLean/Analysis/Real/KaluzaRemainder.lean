/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.KaluzaTail
import Mathlib.Tactic.Ring

/-!
# Finite reciprocal polynomials with exact remainders

Each truncation is an upper bound for the reciprocal. The normalized
gap is itself a nonnegative power series continuous up to one.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Real

/-- The constant-one truncation with `n` corrections. -/
noncomputable def kaluzaPolynomial (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  1 - x * ∑ i ∈ range n, kaluzaCoeff a i * x ^ i

namespace IsDecreasingLogConvex

variable {a : ℕ → ℝ} (ha : IsDecreasingLogConvex a) {x : ℝ}
include ha

/-- Exact normalized error of any finite reciprocal expansion. -/
theorem kaluzaPolynomial_sub_inv (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    kaluzaPolynomial a n x - (momentSeries a x)⁻¹ = x ^ (n + 1) * kaluzaTail a n x := by
  rw [ha.inv_momentSeries hx, kaluzaPolynomial, momentSeries,
    ← (ha.summable_kaluza_moment ⟨hx.1, hx.2.le⟩).sum_add_tsum_nat_add n]
  have ht : ∑' i : ℕ, kaluzaCoeff a (i + n) * x ^ (i + n) = kaluzaTail a n x * x ^ n := by
    rw [kaluzaTail, momentSeries, ← tsum_mul_right]
    exact tsum_congr fun i => by rw [pow_add, mul_assoc]
  rw [ht, pow_succ]
  ring

/-- The first omitted coefficient and remaining mass bound the
error on the full half-open interval. -/
theorem kaluzaPolynomial_bounds (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    kaluzaPolynomial a n x - (momentSeries a x)⁻¹ ∈
      Set.Icc (x ^ (n + 1) * kaluzaCoeff a n)
        (x ^ (n + 1) * (1 - ∑ i ∈ range n, kaluzaCoeff a i)) := by
  rw [ha.kaluzaPolynomial_sub_inv hx]
  have ht : kaluzaTail a n x ∈ kaluzaTail a n '' Set.Icc (0 : ℝ) 1 :=
    ⟨x, ⟨hx.1, hx.2.le⟩, rfl⟩
  rw [ha.image_kaluzaTail] at ht
  exact ⟨mul_le_mul_of_nonneg_left ht.1 (pow_nonneg hx.1 _),
    mul_le_mul_of_nonneg_left (ht.2.trans (sub_le_sub ha.kaluza_tsum_le_one le_rfl))
      (pow_nonneg hx.1 _)⟩

end IsDecreasingLogConvex

end Real
