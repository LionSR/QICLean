/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.Defs
public import QICLean.Analysis.Real.IsingInformation
import QICLean.Analysis.Exponential.Involution

/-!
# Thermodynamics of a traceless involution

Every traceless Hermitian involution has the same two equally populated
energy levels. Its entropy deficit depends only on the coupling.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.GlobalMarkov

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {H : Matrix n n ℂ}

omit [Nonempty n] in
/-- The polarization of a spin with spectrum `{−1, 1}` is `−tanh β`. -/
theorem gibbsState_involution (hH : H.IsHermitian) (hs : H ^ 2 = 1) (ht : H.trace = 0) (β : ℝ) :
    gibbsState β H = (Fintype.card n : ℝ)⁻¹ • (1 - Real.tanh β • H) := by
  have hc := (Real.cosh_pos β).ne'
  unfold gibbsState
  dsimp only
  rw [hH.trace_exp_smul_of_sq_eq_one hs ht, hH.exp_smul_of_sq_eq_one hs,
    Real.cosh_neg, Real.sinh_neg, mul_inv, ← smul_smul, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ hc, one_smul, mul_neg, neg_smul, ← sub_eq_add_neg, Real.tanh_eq_sinh_div_cosh,
    div_eq_inv_mul]

/-- The entropy deficit relative to the maximally mixed state is independent of
the degeneracy of each level. -/
theorem vonNeumannEntropy_gibbsState_involution (hH : H.IsHermitian) (hs : H ^ 2 = 1)
    (ht : H.trace = 0) (β : ℝ) :
    vonNeumannEntropy (gibbsState β H) (gibbsState_isHermitian β hH) =
      Real.log (Fintype.card n) - Real.isingInformation β := by
  have hd : (Fintype.card n : ℝ) ≠ 0 := by positivity
  have he : (gibbsState β H * H).trace.re = -Real.tanh β := by
    rw [gibbsState_involution hH hs ht, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul, ← sq, hs, trace_smul, trace_sub, ht, trace_smul, trace_one]
    simp only [Complex.smul_re, Complex.sub_re, Complex.zero_re, Complex.natCast_re,
      smul_eq_mul]
    field_simp
    ring
  have h := freeEnergy_gibbsState_eq_neg_log β hH
  rw [freeEnergy, he, hH.trace_exp_smul_of_sq_eq_one hs ht, Real.cosh_neg, Real.log_mul hd
    (Real.cosh_pos _).ne'] at h
  unfold Real.isingInformation
  linarith

end ManyBody.GlobalMarkov
