/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.StabilizerGraph.RenyiFourWitness

/-!
# The independent four-party term in five-party genuine multi-entropy

For the four graph states in `RenyiFourWitness`, the five-party entropies cancel. The pair
mergers leave a net rank of `-6` and hence an entropy difference of `-log 2 / 8`.
-/

@[expose] public section

open MultiEntropy

namespace StabilizerGraph.RenyiFour

variable (F G : ((Fin 6 → ZMod 2) → ℂ) → ℝ)

theorem contrast_add : contrast (fun ψ ↦ F ψ + G ψ) = contrast F + contrast G := by
  unfold contrast; ring

set_option maxRecDepth 100000 in
private theorem full_rank : signedRank (m := 4) id = 0 := by decide +kernel

/-- The unmerged five-party multi-entropy cancels in the contrast. -/
theorem contrast_five : contrast (fun ψ ↦ multiEntropy 4 ψ parties) = 0 := by
  simpa only [id, full_rank, Int.cast_zero, zero_mul] using contrast_rank (m := 4) id

set_option maxRecDepth 100000 in
/-- The sum over all ten pair mergers has a nonzero contrast. -/
theorem contrast_mergers :
    contrast (fun ψ ↦ S2111 4 ψ parties) = -(Real.log 2 / 8) := by
  simp only [S2111, contrast_add, contrast_rank, ← add_mul, ← Int.cast_add]
  suffices ∀ z : ℤ, z = -6 →
      (z : ℝ) * (Real.log 2 / (3 * (4 : ℝ) ^ (((3 : ℕ) : ℤ) - 1))) = -(Real.log 2 / 8) by
    apply this
    decide +kernel
  rintro _ rfl
  norm_num
  ring

end StabilizerGraph.RenyiFour
