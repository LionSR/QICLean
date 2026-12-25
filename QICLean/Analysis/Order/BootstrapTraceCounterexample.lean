/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-trace positivity in the SU(3) one-matrix bootstrap

Kazakov and Zheng (arXiv:2404.16925, line 581) remark that in the SU(N) one-matrix model
`Z = ∫ dU exp((N/λ)(tr U + tr U†))` imposing `N`-trace positivity adds nothing to `(N-1)`-trace
positivity. This file checks the arithmetic of a counterexample for `N = 3` at the truncation
`Λ = 1` and coupling `λ = 1`, which is the truncation of their example `eq: toypossu3`.

At this level the loop equations and the SU(3) trace identities leave two free parameters. The
point with `⟨Tr U⟩ = 3/4` gives the 2-trace Gram matrix `twoTraceGram` on the operators
`U^a ⊗ U^b`, `|a| + |b| ≤ 1`, and the 3-trace Gram matrix `threeTraceGram` on
`U^a ⊗ U^b ⊗ U^c`, `|a| + |b| + |c| ≤ 1`. Their entries are the values of the functional on
products of normalized traces. The first is positive semidefinite (`twoTraceGram_posSemidef`);
the second is not (`not_threeTraceGram_posSemidef`).

The entries come from the loop equations of the source, computed by the script
`docs/conjectures/lattice_bootstrap_traces.py`, see `docs/conjectures/lattice_bootstrap.md`.
Only the arithmetic is checked here; that derivation is not formalized.
-/

@[expose] public section

namespace BootstrapTrace

open Matrix

/-- The 2-trace Gram matrix at the counterexample point, on the operators `U^a ⊗ U^b` with
`(a, b) = (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)` in this order. -/
noncomputable def twoTraceGram : Matrix (Fin 5) (Fin 5) ℝ :=
  !![(1 : ℝ), (13/30 : ℝ), (3/4 : ℝ), (7/10 : ℝ), (3/5 : ℝ);
    (13/30 : ℝ), (1 : ℝ), (3/4 : ℝ), (3/5 : ℝ), (7/10 : ℝ);
    (3/4 : ℝ), (3/4 : ℝ), (1 : ℝ), (3/4 : ℝ), (3/4 : ℝ);
    (7/10 : ℝ), (3/5 : ℝ), (3/4 : ℝ), (1 : ℝ), (13/30 : ℝ);
    (3/5 : ℝ), (7/10 : ℝ), (3/4 : ℝ), (13/30 : ℝ), (1 : ℝ)]

/-- The 3-trace Gram matrix at the counterexample point, on the operators `U^a ⊗ U^b ⊗ U^c`
with one exponent `-1`, all exponents `0`, or one exponent `1`. -/
noncomputable def threeTraceGram : Matrix (Fin 7) (Fin 7) ℝ :=
  !![(1 : ℝ), (13/30 : ℝ), (13/30 : ℝ), (3/4 : ℝ), (7/10 : ℝ), (7/10 : ℝ), (3/5 : ℝ);
    (13/30 : ℝ), (1 : ℝ), (13/30 : ℝ), (3/4 : ℝ), (7/10 : ℝ), (3/5 : ℝ), (7/10 : ℝ);
    (13/30 : ℝ), (13/30 : ℝ), (1 : ℝ), (3/4 : ℝ), (3/5 : ℝ), (7/10 : ℝ), (7/10 : ℝ);
    (3/4 : ℝ), (3/4 : ℝ), (3/4 : ℝ), (1 : ℝ), (3/4 : ℝ), (3/4 : ℝ), (3/4 : ℝ);
    (7/10 : ℝ), (7/10 : ℝ), (3/5 : ℝ), (3/4 : ℝ), (1 : ℝ), (13/30 : ℝ), (13/30 : ℝ);
    (7/10 : ℝ), (3/5 : ℝ), (7/10 : ℝ), (3/4 : ℝ), (13/30 : ℝ), (1 : ℝ), (13/30 : ℝ);
    (3/5 : ℝ), (7/10 : ℝ), (7/10 : ℝ), (3/4 : ℝ), (13/30 : ℝ), (13/30 : ℝ), (1 : ℝ)]

theorem twoTraceGram_posSemidef : twoTraceGram.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [twoTraceGram]
  · have h : star x ⬝ᵥ (twoTraceGram *ᵥ x) =
        (1 : ℝ) * ((1 : ℝ) * x 0 + (13/30 : ℝ) * x 1 + (3/4 : ℝ) * x 2 + (7/10 : ℝ) * x 3 + (3/5
          : ℝ) * x 4) ^ 2 + (731/900 : ℝ) * ((1 : ℝ) * x 1 + (45/86 : ℝ) * x 2 + (267/731 : ℝ) * x
          3 + (396/731 : ℝ) * x 4) ^ 2 + (37/172 : ℝ) * ((1 : ℝ) * x 2 + (12/37 : ℝ) * x 3 +
          (12/37 : ℝ) * x 4) ^ 2 + (1192/3145 : ℝ) * ((1 : ℝ) * x 3 + (-401/894 : ℝ) * x 4) ^ 2 +
          (406/1341 : ℝ) * ((1 : ℝ) * x 4) ^ 2 := by
      simp [twoTraceGram, dotProduct, mulVec, Fin.sum_univ_five]
      ring
    rw [h]; positivity

/-- The direction `(-1, -1, -1, 0, 1, 1, 1)`. -/
noncomputable def direction : Fin 7 → ℝ := ![-1, -1, -1, 0, 1, 1, 1]

theorem direction_threeTraceGram : direction ⬝ᵥ (threeTraceGram *ᵥ direction) = -4 / 5 := by
  simp [direction, threeTraceGram, dotProduct, mulVec, Fin.sum_univ_seven]
  norm_num

theorem not_threeTraceGram_posSemidef : ¬ threeTraceGram.PosSemidef := by
  intro h
  have := h.dotProduct_mulVec_nonneg direction
  rw [star_trivial, direction_threeTraceGram] at this
  norm_num at this

end BootstrapTrace
