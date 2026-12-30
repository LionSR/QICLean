/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.BinaryPinsker
public import QICLean.Analysis.Norm.SchattenNorm
import QICLean.Analysis.TraceNorm.TraceDistance
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.TraceNorm.JordanSupport

/-!
# Pinsker's inequality

For density matrices with `ker σ ⊆ ker ρ`, `D(ρ‖σ) ≥ ½ ‖ρ - σ‖₁²`. The support projection `P` of
`(ρ - σ)⁺` satisfies `tr ρP - tr σP = ½ ‖ρ - σ‖₁`, so the bound by one effect operator reduces it
to the inequality `2 (a - b)² ≤ a ln (a/b) + (1 - a) ln ((1 - a)/(1 - b))` for two outcomes.

## Main results

* `Matrix.exists_binary_relativeEntropy`: a single test preserving trace distance.
* `Matrix.traceNorm_sub_mul_sub_logSpecht_le`: optimal affine bounds.
* `Matrix.half_mul_traceNorm_sub_sq_le_quantumRelativeEntropy`: Pinsker's inequality.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Real

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}

/-- An effect achieving the trace distance. -/
theorem exists_traceNorm_effect (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    ∃ P : Matrix n n ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      (ρ * P).trace.re - (σ * P).trace.re = traceNorm (ρ - σ) / 2 := by
  have hX := hρ.isHermitian.sub hσ.isHermitian
  set P := hX.posPartSupportProj
  have hP : P.PosSemidef := hX.posPartSupportProj_posSemidef
  have hP1 : (1 - P).PosSemidef := Matrix.le_iff.mp hX.posPartSupportProj_le_one
  have hdiff : (ρ * P).trace.re - (σ * P).trace.re = traceNorm (ρ - σ) / 2 := by
    rw [← traceDistance_eq_traceNorm, ← (re_trace_posPart_eq_traceDistance hρ.isHermitian
      hσ.isHermitian (hρ1.trans hσ1.symm)).1, ← hX.posPartSupportProj_mul_self,
      Matrix.mul_sub, trace_sub, Complex.sub_re, Matrix.trace_mul_comm ρ,
      Matrix.trace_mul_comm σ]
  exact ⟨P, hP, hP1, hdiff⟩

/-- The probability of the first outcome of a binary test. -/
theorem effect_probability_mem {P : Matrix n n ℂ} (hP : P.PosSemidef)
    (hP1 : (1 - P).PosSemidef) (hτ : ρ.PosSemidef) (hτ1 : ρ.trace = 1) :
    (ρ * P).trace.re ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hτ.re_trace_mul_nonneg hP, ?_⟩
  have h := hτ.re_trace_mul_nonneg hP1
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, hτ1, Complex.one_re] at h
  linarith

/-- Binary compression retains both absolute continuity and the
relative entropy lower bound for a prescribed effect. -/
theorem effect_relativeEntropy {P X Y : Matrix n n ℂ}
    (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    (hx : X.PosSemidef) (hxt : X.trace = 1)
    (hy : Y.PosSemidef) (hyt : Y.trace = 1)
    (hk : ∀ v : n → ℂ, Y *ᵥ v = 0 → X *ᵥ v = 0) :
    ((Y * P).trace.re = 0 → (X * P).trace.re = 0) ∧
    ((Y * P).trace.re = 1 → (X * P).trace.re = 1) ∧
    binaryRelativeEntropy (X * P).trace.re (Y * P).trace.re ≤ quantumRelativeEntropy X Y := by
  have hzero {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) (h : (Y * Q).trace.re = 0) :
      (X * Q).trace.re = 0 := by
    have hYQ : Y * Q = 0 := hy.mul_eq_zero_of_trace_mul_eq_zero hQ
      (Complex.ext h (by simpa using (Complex.nonneg_iff.mp (hy.trace_mul_nonneg hQ)).2.symm))
    have hXQ : X * Q = 0 := by
      ext i j
      exact congrFun (hk (fun k ↦ Q k j) (funext fun k ↦ congrFun (congrFun hYQ k) j)) i
    simp [hXQ]
  refine ⟨hzero hP, ?_,
    binaryRelativeEntropy_le_quantumRelativeEntropy hP hP1 hx hxt hy hyt hk⟩
  intro h
  have hh := hzero hP1 (by rw [Matrix.mul_sub, Matrix.mul_one, trace_sub,
    Complex.sub_re, hyt, Complex.one_re, h, sub_self])
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, hxt, Complex.one_re] at hh
  exact (sub_eq_zero.mp hh).symm

/-- A single binary experiment realizes the trace distance while decreasing
both finite relative entropies. The support assertions account for the
convention `log 0 = 0`. -/
theorem exists_binary_relativeEntropy
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (hsupp : ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) :
    ∃ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1 ∧
      a - b = traceNorm (ρ - σ) / 2 ∧ (b = 0 → a = 0) ∧ (b = 1 → a = 1) ∧
      binaryRelativeEntropy a b ≤ quantumRelativeEntropy ρ σ ∧
      ((∀ v : n → ℂ, ρ *ᵥ v = 0 → σ *ᵥ v = 0) →
        (a = 0 → b = 0) ∧ (a = 1 → b = 1) ∧
          binaryRelativeEntropy b a ≤ quantumRelativeEntropy σ ρ) := by
  obtain ⟨P, hP, hP1, hdiff⟩ := exists_traceNorm_effect hρ hρ1 hσ hσ1
  obtain ⟨h0, h1, hle⟩ := effect_relativeEntropy hP hP1 hρ hρ1 hσ hσ1 hsupp
  exact ⟨_, _, effect_probability_mem hP hP1 hρ hρ1, effect_probability_mem hP hP1 hσ hσ1,
    hdiff, h0, h1, hle, effect_relativeEntropy hP hP1 hσ hσ1 hρ hρ1⟩

/-- The sharp affine lower bound of each nonnegative slope. Taking
`t = traceNorm (ρ - σ)` gives a fourth-order improvement to Pinsker. -/
theorem traceNorm_sub_mul_sub_logSpecht_le
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (hsupp : ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) {t : ℝ} (ht : 0 ≤ t) :
    traceNorm (ρ - σ) * t - logSpecht (2 * t) ≤ quantumRelativeEntropy ρ σ := by
  obtain ⟨a, b, ha, hb, hd, h0, h1, h, _⟩ := exists_binary_relativeEntropy hρ hρ1 hσ hσ1 hsupp
  have k := mul_sub_sub_logSpecht_le_binaryRelativeEntropy ha hb h0 h1
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht)
  rw [hd] at k
  linarith only [k, h]

/-- **Pinsker's inequality.** For density matrices `ρ, σ` with `ker σ ⊆ ker ρ`, the domain on
which the relative entropy is finite, `½ ‖ρ - σ‖₁² ≤ D(ρ‖σ)`. -/
theorem half_mul_traceNorm_sub_sq_le_quantumRelativeEntropy
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (hsupp : ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) :
    1 / 2 * traceNorm (ρ - σ) ^ 2 ≤ quantumRelativeEntropy ρ σ := by
  obtain ⟨a, b, ha, hb, hd, h0, h1, h, _⟩ := exists_binary_relativeEntropy hρ hρ1 hσ hσ1 hsupp
  have k := two_mul_sub_sq_le_binaryRelativeEntropy ha hb h0 h1
  rw [hd] at k
  linarith only [k, h]

end Matrix
