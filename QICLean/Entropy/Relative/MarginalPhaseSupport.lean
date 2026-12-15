/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Algebra.PartialTrace
import QICLean.Analysis.FunctionalCalculus.CfcComplex
import QICLean.Analysis.Projection.PosSemidefSupport
import QICLean.Channel.PartialTrace.MarginalPhaseSetup

/-!
# Kernel-completed phases and support inclusions

For a Hermitian matrix `M` with eigenbasis `U` and eigenvalues `λ`, the kernel-completed
phase is `M̂^{iu} = ∑_{λ>0} λ^{iu} Π_λ + Π_{ker M}`, expressed through the complex functional
calculus as `cfcC M (hatFun u)`; the support and kernel projections are `hM.supportProj` and
`1 - hM.supportProj`, and the square root is `cfc Real.sqrt M`.

For a positive semidefinite `ρ` on `x (U F)` this file proves the support inclusions
used in the singular case of the marginal-phase comparison:
`(I_x ⊗ Π_{ker ρ_{UF}}) √ρ = 0`, `(Π_{ker ρ_{xU}} ⊗ I_F) √ρ = 0`, and
`((I_x ⊗ Π_{ker ρ_U}) ρ̂_{xU}^{iu} ⊗ I_F) √ρ = 0`.

## Main definitions

* `Matrix.hatFun` — the kernel-completed imaginary power function `t ↦ if t = 0 then 1 else t^{iu}`.

## References

* Two-dimensional area-law manuscript (September 24, 2026), proof of Lemma 5.2,
  `04-conditional.tex`, lines 456–478; the notation `ρ̂`, lines 14–25.
-/

open scoped Matrix Kronecker ComplexOrder MatrixOrder

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}

/-- The kernel-completed phase function `t ↦ t^{iu}` for `t ≠ 0` and `1` at `0`.
Area-law manuscript, `04-conditional.tex`, lines 14–25. -/
def hatFun (u : ℝ) (t : ℝ) : ℂ :=
  if t = 0 then 1 else ((t : ℝ) : ℂ) ^ ((u : ℂ) * Complex.I)

theorem supportProj_eq_spectralFun (hM : M.IsHermitian) :
    hM.supportProj =
      spectralFun hM.eigenvectorUnitary (fun k => if hM.eigenvalues k = 0 then 0 else 1) := by
  unfold Matrix.IsHermitian.supportProj spectralFun
  congr 2; funext k; by_cases h : hM.eigenvalues k = 0 <;> simp

theorem one_sub_supportProj_eq_spectralFun (hM : M.IsHermitian) :
    1 - hM.supportProj =
      spectralFun hM.eigenvectorUnitary (fun k => if hM.eigenvalues k = 0 then 1 else 0) := by
  refine sub_eq_iff_eq_add.2 ?_
  rw [supportProj_eq_spectralFun hM, ← spectralFun_add, ← spectralFun_one hM.eigenvectorUnitary]
  congr 1; funext k; by_cases h : hM.eigenvalues k = 0 <;> simp [h]

theorem one_sub_supportProj_conjTranspose (hM : M.IsHermitian) :
    (1 - hM.supportProj)ᴴ = 1 - hM.supportProj := by
  rw [conjTranspose_sub, conjTranspose_one, hM.supportProj_isHermitian.eq]

theorem one_sub_supportProj_mul_self (hM : M.IsHermitian) :
    (1 - hM.supportProj) * (1 - hM.supportProj) = 1 - hM.supportProj := by
  simp [Matrix.sub_mul, Matrix.mul_sub, hM.supportProj_idem]

theorem one_sub_supportProj_mul_eq_zero (hM : M.IsHermitian) :
    (1 - hM.supportProj) * M = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, hM.supportProj_mul_self, sub_self]

theorem cfc_sqrt_conjTranspose (hM : M.IsHermitian) :
    (cfc Real.sqrt M)ᴴ = cfc Real.sqrt M := by
  rw [hM.cfc_eq_spectralFun, conjTranspose_spectralFun]
  congr 1; funext k; simp

theorem cfc_sqrt_mul_self (hM : M.PosSemidef) :
    cfc Real.sqrt M * cfc Real.sqrt M = M := by
  conv_rhs => rw [← hM.1.spectralFun_eigenvectorUnitary]
  rw [hM.1.cfc_eq_spectralFun, spectralFun_mul]
  congr 1; funext k
  simp only [Pi.mul_apply, ← Complex.ofReal_mul]
  rw [Real.mul_self_sqrt (hM.eigenvalues_nonneg k)]

/-- A Hermitian projection with `tr (ρ K) = 0` annihilates `√ρ`. -/
theorem mul_cfc_sqrt_eq_zero_of_trace (hM : M.PosSemidef) {K : Matrix n n ℂ}
    (hK : Kᴴ = K) (hKK : K * K = K) (htr : (M * K).trace = 0) :
    K * cfc Real.sqrt M = 0 := by
  rw [← trace_mul_conjTranspose_self_eq_zero_iff, conjTranspose_mul, cfc_sqrt_conjTranspose hM.1,
    hK, Matrix.mul_assoc, ← Matrix.mul_assoc (cfc Real.sqrt M), cfc_sqrt_mul_self hM,
    trace_mul_comm, Matrix.mul_assoc, hKK, htr]

theorem cfcC_hatFun_eq (hM : M.IsHermitian) (u : ℝ) :
    cfcC M (hatFun u) = hM.supportProj * cfcC M (hatFun u) + (1 - hM.supportProj) := by
  rw [cfcC_eq_spectralFun hM, one_sub_supportProj_eq_spectralFun hM,
    supportProj_eq_spectralFun hM, spectralFun_mul, ← spectralFun_add]
  congr 1; funext k; unfold hatFun; by_cases h : hM.eigenvalues k = 0 <;> simp [h]

theorem supportProj_eq_cfc_sqrt_mul (hM : M.PosSemidef) :
    hM.1.supportProj = cfc Real.sqrt M *
      spectralFun hM.1.eigenvectorUnitary (fun k => if hM.1.eigenvalues k = 0 then 0 else
        (((Real.sqrt (hM.1.eigenvalues k))⁻¹ : ℝ) : ℂ)) := by
  rw [supportProj_eq_spectralFun hM.1, hM.1.cfc_eq_spectralFun, spectralFun_mul]
  congr 1; funext k
  by_cases h : hM.1.eigenvalues k = 0
  · simp [h]
  · simp only [Pi.mul_apply, h, ite_false, ← Complex.ofReal_mul]
    rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (hM.eigenvalues_nonneg k)
      (Ne.symm h))), Complex.ofReal_one]

end Matrix

namespace Entropy.MarginalPhase

open Matrix

variable {X U F : Type*} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
  [Fintype F] [DecidableEq F]

theorem one_kronecker_one_sub_supportProj_mul_cfc_sqrt {T : Type*} [Fintype T] [DecidableEq T]
    {ρ : Matrix (X × T) (X × T) ℂ} (hρ : ρ.PosSemidef) (hT : (partialTraceLeft ρ).IsHermitian) :
    ((1 : Matrix X X ℂ) ⊗ₖ (1 - hT.supportProj)) * cfc Real.sqrt ρ = 0 := by
  refine mul_cfc_sqrt_eq_zero_of_trace hρ ?_ ?_ ?_
  · rw [conjTranspose_kronecker, conjTranspose_one, one_sub_supportProj_conjTranspose]
  · rw [← mul_kronecker_mul, Matrix.one_mul, one_sub_supportProj_mul_self]
  · rw [← trace_partialTraceLeft_mul, trace_mul_comm, one_sub_supportProj_mul_eq_zero, trace_zero]

omit [DecidableEq X] [DecidableEq U] [DecidableEq F] [Fintype X] [Fintype U] in
variable [Finite X] [Finite U] in
theorem posSemidef_marginalXU {ρ : Matrix (X × (U × F)) (X × (U × F)) ℂ} (hρ : ρ.PosSemidef) :
    (marginalXU ρ).PosSemidef :=
  (hρ.submatrix assocE).partialTraceRight

omit [DecidableEq X] [DecidableEq U] [DecidableEq F] [Fintype U] in
variable [Finite U] in
theorem posSemidef_marginalU {ρ : Matrix (X × (U × F)) (X × (U × F)) ℂ} (hρ : ρ.PosSemidef) :
    (marginalU ρ).PosSemidef :=
  (posSemidef_marginalXU hρ).partialTraceLeft

/-- `(Π_{ker ρ_{xU}} ⊗ I_F) √ρ = 0`.  Area-law manuscript, `04-conditional.tex`,
lines 463–464. -/
theorem embedF_one_sub_supportProj_mul_cfc_sqrt {ρ : Matrix (X × (U × F)) (X × (U × F)) ℂ}
    (hρ : ρ.PosSemidef) :
    embedF (1 - (posSemidef_marginalXU hρ).1.supportProj) * cfc Real.sqrt ρ = 0 := by
  refine mul_cfc_sqrt_eq_zero_of_trace hρ ?_ ?_ ?_
  · rw [conjTranspose_embedF, one_sub_supportProj_conjTranspose]
  · rw [embedF_mul, one_sub_supportProj_mul_self]
  · rw [trace_mul_embedF, trace_mul_comm]
    change ((1 - (posSemidef_marginalXU hρ).1.supportProj) * marginalXU ρ).trace = 0
    rw [one_sub_supportProj_mul_eq_zero, trace_zero]

/-- `((I_x ⊗ Π_{ker ρ_U}) ρ̂_{xU}^{iu} ⊗ I_F) √ρ = 0`.  Area-law manuscript,
`04-conditional.tex`, lines 466–469. -/
theorem embedF_one_sub_supportProj_hatFun_mul_cfc_sqrt {ρ : Matrix (X × (U × F)) (X × (U × F)) ℂ}
    (hρ : ρ.PosSemidef) (u : ℝ) :
    embedF (((1 : Matrix X X ℂ) ⊗ₖ (1 - (posSemidef_marginalU hρ).1.supportProj)) *
      cfcC (marginalXU ρ) (hatFun u)) * cfc Real.sqrt ρ = 0 := by
  set hs := posSemidef_marginalXU hρ
  have h1 : ((1 : Matrix X X ℂ) ⊗ₖ (1 - (posSemidef_marginalU hρ).1.supportProj)) *
      hs.1.supportProj = 0 := by
    have h0 : ((1 : Matrix X X ℂ) ⊗ₖ (1 - (posSemidef_marginalU hρ).1.supportProj)) *
        cfc Real.sqrt (marginalXU ρ) = 0 :=
      one_kronecker_one_sub_supportProj_mul_cfc_sqrt (X := X) (T := U) (ρ := marginalXU ρ)
        hs (posSemidef_marginalU hρ).1
    rw [supportProj_eq_cfc_sqrt_mul hs, ← Matrix.mul_assoc, h0, Matrix.zero_mul]
  rw [cfcC_hatFun_eq hs.1 u, Matrix.mul_add, ← Matrix.mul_assoc, h1, Matrix.zero_mul, zero_add,
    ← embedF_mul, Matrix.mul_assoc, embedF_one_sub_supportProj_mul_cfc_sqrt hρ, Matrix.mul_zero]

end Entropy.MarginalPhase

end
