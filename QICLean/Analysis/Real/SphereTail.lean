/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.LatticeGrowth
public import QICLean.Analysis.Real.PowerAsymptotics
import Mathlib.Tactic.Ring

/-!
# Radial tails of inverse powers in the integer lattice

The sharp exponent is the excess over the lattice dimension. The exact
sphere count also fixes the leading constant in the tail.
-/

@[expose] public section

open Filter Topology

namespace IntegerLattice

/-- Total weight of one shell for a radial function. -/
noncomputable def shellWeight (d : ℕ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  (sphere d r).card * f r

/-- Weight strictly outside the ball of radius `l`. Use with a summable shell weight. -/
noncomputable def exteriorMass (d : ℕ) (f : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑' n : ℕ, shellWeight d f (n + (l + 1))

/-- Inverse-power kernel, normalized to one at the origin. -/
noncomputable def inversePower (p : ℝ) (r : ℕ) : ℝ := 1 / ((r : ℝ) + 1) ^ p

theorem shellWeight_nonneg {f : ℕ → ℝ} (hf : ∀ r, 0 ≤ f r) (d r : ℕ) :
    0 ≤ shellWeight d f r := mul_nonneg (Nat.cast_nonneg _) (hf _)

theorem exteriorMass_nonneg {f : ℕ → ℝ} (hf : ∀ r, 0 ≤ f r) (d l : ℕ) :
    0 ≤ exteriorMass d f l := tsum_nonneg fun _ ↦ shellWeight_nonneg hf _ _

private theorem shellWeight_eq (d : ℕ) (q : ℝ) :
    shellWeight (d + 1) (inversePower (d + 1 + q)) =
      fun n ↦ ((sphere (d + 1) n).card : ℝ) / ((n : ℝ) + 1) ^ d *
        (1 / ((n : ℝ) + 1) ^ (q + 1)) := by
  funext n
  rw [shellWeight, inversePower, show (d : ℝ) + 1 + q = d + (q + 1) by ring,
    Real.rpow_add (by positivity), Real.rpow_natCast]
  ring

/-- Exact summability threshold in every positive lattice dimension. -/
theorem summable_shellWeight_inversePower_iff (d : ℕ) (p : ℝ) :
    Summable (shellWeight (d + 1) (inversePower p)) ↔ (d : ℝ) + 1 < p := by
  have h := Real.summable_mul_inv_power_iff (tendsto_card_sphere_div d)
    (by positivity) (p - (d + 1 : ℝ))
  rw [← shellWeight_eq, add_sub_cancel, sub_pos] at h
  exact h

/-- Exact tail constant `2^(d+1)/(d! q)` at any real excess exponent `q > 0`. -/
theorem tendsto_exteriorMass_inversePower (d : ℕ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun l : ℕ ↦ ((l : ℝ) + 1) ^ q *
      exteriorMass (d + 1) (inversePower (d + 1 + q)) l)
      atTop (𝓝 ((2 : ℝ) ^ (d + 1) / (d.factorial * q))) := by
  simp_rw [exteriorMass, shellWeight_eq]
  rw [show (2 : ℝ) ^ (d + 1) / (d.factorial * q) = 2 ^ (d + 1) / d.factorial / q by ring]
  exact Real.tendsto_mul_inv_power_tail (tendsto_card_sphere_div d) hq

end IntegerLattice
