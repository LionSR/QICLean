/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import QICLean.Init.EmptyIndex
import QICLean.Algebra.MatrixAlgebra.MatrixUnitConjugator
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Entrywise derivatives of complex matrix families

A family `P : ℝ → Matrix m n ℂ` of finite matrices is differentiated
entry by entry, without fixing a matrix norm. This file records the
product rule, the trace, differentiability of the determinant and of the
inverse at a nonsingular point (Cramer's rule), and the first-order
quotient rule: if `R = L P` near `t` with `P t = 1`, then `L` is
differentiable at `t` with derivative `R' - L t P'`.

Moved from TNLean, `TNLean/Algebra/MatrixEntrywiseDeriv.lean` at commit `49b78ed821`
(Apache-2.0).

## Main results

* `Matrix.differentiableAt_det_of_entries`,
  `Matrix.differentiableAt_inv_of_entries`: the determinant, and every entry
  of the inverse at a nonsingular point, of an entrywise differentiable
  family are differentiable.
* `Matrix.hasDerivAt_mul_entries`: the entrywise product rule.
* `Matrix.hasDerivAt_entries_of_eventually_eq_mul`: the first-order quotient
  rule.
-/

@[expose] public section

open Filter Topology
open scoped Matrix BigOperators

namespace Matrix

variable {l m n : Type*} [Fintype m] [Fintype n] {t : ℝ}

omit [Fintype n] in
/-- The entrywise product rule for matrix families. -/
theorem hasDerivAt_mul_entries {F : ℝ → Matrix l m ℂ} {G : ℝ → Matrix m n ℂ}
    {F' : Matrix l m ℂ} {G' : Matrix m n ℂ}
    (hF : ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' i j) t)
    (hG : ∀ i j, HasDerivAt (fun s ↦ G s i j) (G' i j) t) (i : l) (j : n) :
    HasDerivAt (fun s ↦ (F s * G s) i j) ((F' * G t + F t * G') i j) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ (hF i k).mul (hG k j)

/-- The trace of an entrywise differentiable family of square matrices. -/
theorem hasDerivAt_trace_of_entries {F : ℝ → Matrix n n ℂ} {F' : Matrix n n ℂ}
    (hF : ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' i j) t) :
    HasDerivAt (fun s ↦ (F s).trace) F'.trace t := by
  simp only [Matrix.trace, Matrix.diag]
  exact HasDerivAt.fun_sum fun k _ ↦ hF k k

variable [DecidableEq n]

/-- The determinant of an entrywise differentiable family is differentiable. -/
theorem differentiableAt_det_of_entries {P : ℝ → Matrix n n ℂ}
    (h : ∀ i j, DifferentiableAt ℝ (fun s ↦ P s i j) t) :
    DifferentiableAt ℝ (fun s ↦ (P s).det) t := by
  simp only [Matrix.det_apply, Units.smul_def]
  refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
  have : DifferentiableAt ℝ (fun s ↦ ∏ i, P s (σ i) i) t :=
    DifferentiableAt.fun_finsetProd fun i _ ↦ h _ _
  simpa only [zsmul_eq_mul] using this.const_mul ((σ.sign : ℤ) : ℂ)

/-- Cramer's rule: at a nonsingular point, every entry of the inverse of an
entrywise differentiable family is differentiable. -/
theorem differentiableAt_inv_of_entries {P : ℝ → Matrix n n ℂ}
    (h : ∀ i j, DifferentiableAt ℝ (fun s ↦ P s i j) t) (hP : (P t).det ≠ 0) (i j : n) :
    DifferentiableAt ℝ (fun s ↦ (P s)⁻¹ i j) t := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((differentiableAt_det_of_entries h).inv hP).mul
    (differentiableAt_det_of_entries fun k l ↦ ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact h k l

/-- **First-order quotient rule.** If `R = L P` near `t`, with `P t = 1`, and
`R` and `P` are entrywise differentiable at `t`, then `L` is entrywise
differentiable at `t` with derivative `R' - L t P'`. -/
theorem hasDerivAt_entries_of_eventually_eq_mul {κ : Type*}
    {L R : ℝ → Matrix κ n ℂ} {P : ℝ → Matrix n n ℂ} {R' : Matrix κ n ℂ} {P' : Matrix n n ℂ}
    (hRP : ∀ᶠ s in 𝓝 t, R s = L s * P s) (hP₁ : P t = 1)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t)
    (hP : ∀ i j, HasDerivAt (fun s ↦ P s i j) (P' i j) t) (i : κ) (j : n) :
    HasDerivAt (fun s ↦ L s i j) ((R' - L t * P') i j) t := by
  have hdet : ∀ᶠ s in 𝓝 t, (P s).det ≠ 0 := by
    have hc := (differentiableAt_det_of_entries fun i j ↦ (hP i j).differentiableAt).continuousAt
    refine hc.eventually_ne ?_
    simp [hP₁]
  have hLeq : ∀ᶠ s in 𝓝 t, L s = R s * (P s)⁻¹ := by
    filter_upwards [hRP, hdet] with s hs hd
    rw [hs, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 hd)]
  have hdiff : ∀ i j, DifferentiableAt ℝ (fun s ↦ L s i j) t := by
    intro i j
    refine DifferentiableAt.congr_of_eventuallyEq ?_
      (hLeq.mono fun s hs ↦ congrFun (congrFun hs i) j)
    simp only [Matrix.mul_apply]
    refine DifferentiableAt.fun_sum fun k _ ↦ (hR i k).differentiableAt.mul ?_
    exact differentiableAt_inv_of_entries (fun k l ↦ (hP k l).differentiableAt)
      (by simp [hP₁]) k j
  have hprod : HasDerivAt (fun s ↦ R s i j)
      (∑ k, (deriv (fun s ↦ L s i k) t * P t k j + L t i k * P' k j)) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_
      (hRP.mono fun s hs ↦ congrFun (congrFun hs i) j)
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ ↦ (hdiff i k).hasDerivAt.mul (hP k j)
  have huniq := (hR i j).unique hprod
  simp only [hP₁, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at huniq
  have : (R' - L t * P') i j = deriv (fun s ↦ L s i j) t := by
    rw [Matrix.sub_apply, Matrix.mul_apply, huniq]; ring
  rw [this]
  exact (hdiff i j).hasDerivAt

open scoped Matrix.Norms.L2Operator in
/-- The derivative at the identity of a differentiable family of unitarily inner
matrix actions is the commutator with a Hermitian generator, multiplied by `i`.
No regularity of the unitary witnesses is assumed. -/
theorem exists_hermitian_generator_of_differentiable_innerAction
    {D : ℕ} [NeZero D]
    (α : ℝ → Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ)
    (hα : ∀ M, DifferentiableAt ℝ (fun t => α t M) 0)
    (hzero : ∀ M, α 0 M = M)
    (hinner : ∀ t, ∃ V : Matrix (Fin D) (Fin D) ℂ,
      V * Vᴴ = 1 ∧ ∀ M, α t M = V * M * Vᴴ) :
    ∃ H : Matrix (Fin D) (Fin D) ℂ, H.IsHermitian ∧
      ∀ M, HasDerivAt (fun t => α t M) (Complex.I • (H * M - M * H)) 0 := by
  let a : Fin D := 0
  let δ (M : Matrix (Fin D) (Fin D) ℂ) := deriv (fun t => α t M) 0
  let X (t : ℝ) := matrixUnitConjugator (α t) 1 a
  let Z : Matrix (Fin D) (Fin D) ℂ := fun i j => δ (single j a 1) i a
  have hX : HasDerivAt X Z 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simpa [X, matrixUnitConjugator, Z, δ] using
      hasDerivAt_pi.mp (hasDerivAt_pi.mp (hα (single j a 1)).hasDerivAt i) a
  have hXzero : X 0 = 1 := by
    ext i j
    simp [X, matrixUnitConjugator, hzero, Matrix.single, Matrix.one_apply, eq_comm]
  have hinter (t : ℝ) (M : Matrix (Fin D) (Fin D) ℂ) : α t M * X t = X t * M := by
    obtain ⟨V, hV, hconj⟩ := hinner t
    let Y : GL (Fin D) ℂ := ⟨V, Vᴴ, hV, mul_eq_one_comm.mp hV⟩
    exact matrixUnitConjugator_intertwines (α t) 1 a Y hconj M
  have hδ (M : Matrix (Fin D) (Fin D) ℂ) : δ M = Z * M - M * Z := by
    have heq := (((hα M).hasDerivAt.mul hX).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (hinter t M).symm)).unique (hX.mul_const M)
    simp only [hXzero, hzero, mul_one] at heq
    exact eq_sub_iff_add_eq.mpr heq
  have hstar (t : ℝ) (M : Matrix (Fin D) (Fin D) ℂ) : α t Mᴴ = (α t M)ᴴ := by
    obtain ⟨V, _, hconj⟩ := hinner t
    simp [hconj, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hδstar (M : Matrix (Fin D) (Fin D) ℂ) : δ Mᴴ = (δ M)ᴴ := by
    exact (hα Mᴴ).hasDerivAt.unique
      (((hα M).hasDerivAt.star).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => hstar t M))
  have hcenter (M : Matrix (Fin D) (Fin D) ℂ) :
      (Z + Zᴴ) * M = M * (Z + Zᴴ) := by
    have h := hδstar Mᴴ
    simp only [Matrix.conjTranspose_conjTranspose, hδ, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul] at h
    linear_combination (norm := noncomm_ring) h
  let H : Matrix (Fin D) (Fin D) ℂ := (-Complex.I / 2) • (Z - Zᴴ)
  have hH : H.IsHermitian := by
    change Hᴴ = H
    simp only [H, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    rw [show Zᴴ - Z = -(Z - Zᴴ) from (neg_sub _ _).symm, smul_neg]
    simp [neg_div]
  refine ⟨H, hH, fun M => (hα M).hasDerivAt.congr_deriv ?_⟩
  change δ M = _
  rw [hδ]
  have h := hcenter M
  dsimp [H]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_smul]
  have hscalar : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
    norm_num [div_eq_mul_inv, ← mul_assoc]
  rw [hscalar]
  apply (smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0)).eq_iff.mp
  simp only [smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul,
    Matrix.sub_mul, Matrix.mul_sub]
  change (2 : ℂ) • (Z * M - M * Z) = _
  simp only [smul_sub, two_smul]
  linear_combination (norm := noncomm_ring) h

end Matrix
