/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.Evolution
public import QICLean.Analysis.Spin.BinomialTails
import Mathlib.Tactic.Linarith

/-!
# The moving front at finite length

Away from the front `n sin² t` by `r` sites the squared optimal error
differs from its limiting value by at most `exp(-2r²/n)`. This gives a
window of order `√n` at any fixed accuracy.
-/

@[expose] public section

open Matrix Finset SpinRotation
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody.SpinTransfer

variable {n : ℕ}
local notation "Site" => Fin (n + 1)
local notation "Spins" => (fun _ : Site ↦ Bool)
local notation "Ω" => Config Spins
local notation "Op" => Matrix Ω Ω ℂ

open Real

theorem tailMass_add (k : Site) (t : ℝ) :
    tailMass k t + ∑ j ∈ Iio k, amplitude n j t ^ 2 = 1 := by
  have h₁ : Iio k = univ.filter (fun j ↦ j < k) := by ext; simp
  have h₂ : Ici k = univ.filter (fun j ↦ ¬j < k) := by ext; simp
  rw [tailMass, h₁, h₂, add_comm, sum_filter_add_sum_filter_not, SpinRotation.sum_sq]

variable {k : Fin (n + 1)} {t r : ℝ}

/-- Outside the front. -/
theorem tailMass_le (hn : 0 < n) (hr : 0 ≤ r) (h : n * sin t ^ 2 + r ≤ k.val) :
    tailMass k t ≤ exp (-(2 * r ^ 2 / n)) :=
  mass_upper hn hr _ fun _ hj ↦ h.trans (Nat.cast_le.mpr
    (Fin.le_def.mp (mem_Ici.mp hj)))

/-- Inside the front, including the one-site correction from the first
excluded integer. -/
theorem one_sub_tailMass_le (hn : 0 < n) (hr : 0 ≤ r) (h : (k.val : ℝ) ≤ n * sin t ^ 2 - r + 1) :
    1 - tailMass k t ≤ exp (-(2 * r ^ 2 / n)) := by
  have he : 1 - tailMass k t = ∑ j ∈ Iio k, amplitude n j t ^ 2 := by
    linarith only [tailMass_add k t]
  rw [he]
  refine mass_lower (t := t) hn hr _ fun j hj ↦ ?_
  have hi : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast
    show j.val + 1 ≤ k.val from mem_Iio.mp hj
  linarith

end ManyBody.SpinTransfer
