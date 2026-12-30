/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.SphereTail
public import QICLean.Analysis.Real.StretchedPowerTail

/-!
# Stretched-exponential tail on the lattice

At unit stretch exponent the geometric factor remains visible. For
every smaller exponent the radial width grows as a power `1 - α`.
-/

@[expose] public section

open Filter Topology Real

namespace IntegerLattice

/-- Exact coefficient for arbitrary powers multiplying the exponential. -/
theorem summable_and_tendsto_stretched_exteriorMass (d : ℕ) {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hα' : α ≤ 1) (p : ℝ) {f : ℕ → ℝ}
    (hf : ∀ n : ℕ, f n = exp (-(c * (n : ℝ) ^ α)) / ((n : ℝ) + 1) ^ p) :
    Summable (shellWeight (d + 1) f) ∧
    Tendsto (fun l : ℕ ↦ exteriorMass (d + 1) f l /
      stretchedPower c α ((d : ℝ) - p + (1 - α)) (l + 1))
      atTop (𝓝 (2 ^ (d + 1) / d.factorial / stretchStep c α)) := by
  have ht : Tendsto (fun n : ℕ ↦ ((sphere (d + 1) n).card : ℝ) /
      ((n : ℝ) + 1) ^ (d : ℝ)) atTop (𝓝 (2 ^ (d + 1) / d.factorial)) := by
    simpa only [rpow_natCast] using tendsto_card_sphere_div d
  rw [funext hf]
  exact summable_and_tendsto_stretched_tail (fun _ ↦ Nat.cast_nonneg _) ht hc hα hα' p

end IntegerLattice
