/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.Defs
public import QICLean.Entropy.Relative.EntropyResponse

/-!
# Uniform Gibbs stability in trace norm and relative entropy

Both the Hamiltonian and inverse temperature may change. The effective
perturbation is `γ K - β H` modulo scalar addition. No truncation or
smallness hypothesis enters the estimates.
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.GlobalMarkov

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ H K : Matrix n n ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian) (β γ : ℝ)
local notation "Mat" => Matrix n n ℂ

include hH hK

/-- Three-point free-energy identity for two thermal references, valid
for every initial state including those of deficient rank. -/
theorem quantumRelativeEntropy_gibbsState_change
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    quantumRelativeEntropy ρ (gibbsState γ K) =
      quantumRelativeEntropy ρ (gibbsState β H) +
      quantumRelativeEntropy (gibbsState β H) (gibbsState γ K) +
      ((γ • K - β • H) * (ρ - gibbsState β H)).trace.re := by
  have hs := gibbsState_posSemidef β hH
  have ht := gibbsState_trace β hH
  have h := quantumRelativeEntropy_gibbsState_eq_freeEnergy_add_log β hH hs ht
  rw [quantumRelativeEntropy_self, freeEnergy] at h
  rw [quantumRelativeEntropy_gibbsState_eq_freeEnergy_add_log γ hK hρ htr,
    quantumRelativeEntropy_gibbsState_eq_freeEnergy_add_log β hH hρ htr,
    quantumRelativeEntropy_gibbsState_eq_freeEnergy_add_log γ hK hs ht,
    trace_mul_comm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [freeEnergy, Matrix.mul_smul, trace_sub, trace_smul, Complex.sub_re,
    Complex.smul_re, smul_eq_mul]
  linarith only [h]

/-- Symmetric relative entropy is the response in the direction of the
change of dimensionless Hamiltonian. -/
theorem quantumRelativeEntropy_gibbsState_sum :
    quantumRelativeEntropy (gibbsState β H) (gibbsState γ K) +
      quantumRelativeEntropy (gibbsState γ K) (gibbsState β H) =
        ((γ • K - β • H) * (gibbsState β H - gibbsState γ K)).trace.re := by
  have h := quantumRelativeEntropy_gibbsState_change hH hK β γ
    (gibbsState_posSemidef γ hK) (gibbsState_trace γ hK)
  rw [quantumRelativeEntropy_self, ← neg_sub (gibbsState β H) (gibbsState γ K),
    Matrix.mul_neg, trace_neg, Complex.neg_re] at h
  linarith only [h]

/-- **Trace-norm stability.** The nonlinear modulus has slope one at zero
and saturates at the diameter two. The center `c` is arbitrary. -/
theorem traceNorm_gibbsState_sub_le_tanh (c : ℝ) :
    traceNorm (gibbsState β H - gibbsState γ K) ≤
      2 * Real.tanh (‖γ • K - β • H - c • (1 : Mat)‖ / 2) :=
  traceNorm_sub_le_tanh_of_balance (gibbsState_posDef β hH) (gibbsState_trace β hH)
    (gibbsState_posDef γ hK) (gibbsState_trace γ hK)
    (quantumRelativeEntropy_gibbsState_sum hH hK β γ).le c

/-- **Relative entropy stability** for arbitrary pairs of Gibbs states. -/
theorem quantumRelativeEntropy_gibbsState_le_logSpecht (c : ℝ) :
    quantumRelativeEntropy (gibbsState β H) (gibbsState γ K) ≤
      Real.logSpecht (2 * ‖γ • K - β • H - c • (1 : Mat)‖) :=
  quantumRelativeEntropy_le_logSpecht_of_balance
    (gibbsState_posDef β hH) (gibbsState_trace β hH)
    (gibbsState_posDef γ hK) (gibbsState_trace γ hK)
    (quantumRelativeEntropy_gibbsState_sum hH hK β γ).le
    ((hK.smul (IsSelfAdjoint.all γ)).sub (hH.smul (IsSelfAdjoint.all β))) c

/-- Stability with respect to an additive perturbation, modulo a shift of energy. -/
theorem traceNorm_gibbsState_sub_le_tanh_of_norm (c : ℝ) :
    traceNorm (gibbsState β H - gibbsState β K) ≤
      2 * Real.tanh (|β| * ‖K - H - c • (1 : Mat)‖ / 2) := by
  have h := traceNorm_gibbsState_sub_le_tanh hH hK β β (β * c)
  rw [mul_smul, ← smul_sub, ← smul_sub, norm_smul, Real.norm_eq_abs] at h
  exact h

/-- Relative entropy under the same perturbation. -/
theorem quantumRelativeEntropy_gibbsState_le_logSpecht_of_norm (c : ℝ) :
    quantumRelativeEntropy (gibbsState β H) (gibbsState β K) ≤
      Real.logSpecht (2 * (|β| * ‖K - H - c • (1 : Mat)‖)) := by
  have h := quantumRelativeEntropy_gibbsState_le_logSpecht hH hK β β (β * c)
  rw [mul_smul, ← smul_sub, ← smul_sub, norm_smul, Real.norm_eq_abs] at h
  exact h

end ManyBody.GlobalMarkov
