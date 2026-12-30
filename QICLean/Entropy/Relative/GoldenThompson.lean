/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.LiebTraceExponential
public import QICLean.Analysis.Exponential.TraceProductPowers
import QICLean.Entropy.Relative.KleinInequality

/-!
# Relative entropy and the Golden–Thompson gap

Combine the dyadic trace estimate with the variational inequality
for relative entropy. In particular two relative entropies to
unnormalized weights control their Hilbert–Schmidt overlap.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open NormedSpace

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {H K X Y ρ : Matrix n n ℂ}

/-- **Golden–Thompson in logarithmic variables.** The positive weight
`X` need not be normalized. -/
theorem IsHermitian.goldenThompson_log (hH : H.IsHermitian) (hX : X.PosDef) :
    (exp (H + CFC.log X)).trace.re ≤ (exp H * X).trace.re := by
  simpa only [CFC.exp_log _ hX.isStrictlyPositive] using
    hH.goldenThompson (IsSelfAdjoint.log (a := X)).isHermitian

/-- A normalized variational inequality in which the reference matrix
`X` can be an unnormalized weight. -/
theorem re_trace_mul_sub_quantumRelativeEntropy_le_log_trace (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hH : H.IsHermitian) (hX : X.PosDef) :
    (ρ * H).trace.re - quantumRelativeEntropy ρ X ≤ Real.log (exp H * X).trace.re := by
  have : Nonempty n := by
    by_contra! hn
    simp at hρ1
  let Y := exp (H + CFC.log X)
  have hy : Y.PosDef := (hH.add (IsSelfAdjoint.log (a := X)).isHermitian).posDef_exp
  have hp : 0 < Y.trace.re := (Complex.pos_iff.mp hy.trace_pos).1
  refine le_trans ?_ (Real.log_le_log hp (hH.goldenThompson_log hX))
  have ht := hy.smul (inv_pos.mpr hp)
  have hb := re_trace_sub_re_trace_le_quantumRelativeEntropy hρ ht.posSemidef
    fun v hv ↦ by rw [eq_zero_of_mulVec_eq_zero ht.det_pos.ne' hv, mulVec_zero]
  rw [quantumRelativeEntropy_smul_right ρ hy (inv_pos.mpr hp), trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul, inv_mul_cancel₀ hp.ne', hρ1, Complex.one_re, Real.log_inv] at hb
  have he : quantumRelativeEntropy ρ Y = quantumRelativeEntropy ρ X - (ρ * H).trace.re :=
    quantumRelativeEntropy_exp_add_log _ _ hH
  linarith

/-- **Overlap bound for two arbitrary positive definite weights.** -/
theorem neg_log_trace_mul_le_relativeEntropies (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hX : X.PosDef) (hY : Y.PosDef) :
    -Real.log (X * Y).trace.re ≤
      quantumRelativeEntropy ρ X + quantumRelativeEntropy ρ Y +
        vonNeumannEntropy ρ hρ.isHermitian := by
  have h := re_trace_mul_sub_quantumRelativeEntropy_le_log_trace hρ hρ1
    (IsSelfAdjoint.log (a := X)).isHermitian hY
  rw [CFC.exp_log _ hX.isStrictlyPositive] at h
  rw [quantumRelativeEntropy_eq_neg_entropy_sub_trace_mul_log (σ := X) hρ.isHermitian]
  linarith

/-- Logarithmic Golden–Thompson gap. This is invariant under scalar
shifts of the two Hamiltonians. -/
noncomputable def goldenThompsonGap (H K : Matrix n n ℂ) : ℝ :=
  Real.log (exp H * exp K).trace.re - Real.log (exp (H + K)).trace.re

/-- The logarithmic Golden–Thompson gap is nonnegative. -/
theorem goldenThompsonGap_nonneg [Nonempty n] (hH : H.IsHermitian) (hK : K.IsHermitian) :
    0 ≤ goldenThompsonGap H K :=
  sub_nonneg.mpr (Real.log_le_log (Complex.pos_iff.mp (hH.add hK).posDef_exp.trace_pos).1
    (hH.goldenThompson hK))

/-- Commuting exponents have zero gap. -/
theorem goldenThompsonGap_eq_zero (hc : Commute H K) : goldenThompsonGap H K = 0 := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [goldenThompsonGap, exp_add_of_commute hc, sub_self]

/-- Vanishing of the logarithmic gap characterizes commutation. -/
theorem goldenThompsonGap_eq_zero_iff [Nonempty n] (hH : H.IsHermitian) (hK : K.IsHermitian) :
    goldenThompsonGap H K = 0 ↔ Commute H K := by
  have hp := (Complex.pos_iff.mp (hH.add hK).posDef_exp.trace_pos).1
  have hq := hp.trans_le (hH.goldenThompson hK)
  rw [goldenThompsonGap, sub_eq_zero, eq_comm, Real.log_injOn_pos.eq_iff hp hq,
    re_trace_exp_add_eq_iff_commute hH hK]

end Matrix
