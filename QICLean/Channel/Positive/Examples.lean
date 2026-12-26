/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Matrix.MatrixTracePairing
public import QICLean.Channel.Basic
public import QICLean.Channel.Choi.Rectangular
import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues

/-!
# Examples of positive maps

This file records elementary positive maps from Wolf Chapter 3.

## Main declarations

* `Matrix.reductionMap`: the reduction map
  \(X \mapsto \operatorname{tr}(X) I - \eta^{-1}X\) with a real parameter \(\eta\).
* `Matrix.reductionMap_one_isPositiveMap`: the case \(\eta=1\) is positive.
* `Matrix.reductionMap_one_isCompletelyCopositiveMap`: the case \(\eta=1\) is completely
  copositive, hence decomposable.
* `Matrix.traceAdjointMap_reductionMap`: the reduction map is self-dual for
  the trace pairing.
* `ChoiJamiolkowski.choiMatrix_reductionMap`: Choi matrix of the reduction map.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 3,
  equation (3.11) and Example 3.1][Wolf2012QChannels]
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

namespace Matrix

/-- **Wolf Chapter 3, equation (3.11) and Example 3.1.** The reduction map
\(T_\eta(X)=\operatorname{tr}(X)I-\eta^{-1}X\) on \(M_D(\mathbb C)\), with a real
parameter \(\eta\); at \(\eta=0\) it reads \(X\mapsto\operatorname{tr}(X)I\). -/
noncomputable def reductionMap (D : ℕ) (η : ℝ) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ where
  toFun X := Matrix.trace X • (1 : Matrix (Fin D) (Fin D) ℂ) - ((η : ℂ)⁻¹) • X
  map_add' := by
    intro X Y
    ext i j
    simp [Matrix.trace_add, add_smul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  map_smul' := by
    intro c X
    ext i j
    simp [Matrix.trace_smul, smul_smul, mul_comm, mul_left_comm, mul_assoc]
    ring

@[simp]
theorem reductionMap_apply (D : ℕ) (η : ℝ) (X : Matrix (Fin D) (Fin D) ℂ) :
    reductionMap D η X =
      Matrix.trace X • (1 : Matrix (Fin D) (Fin D) ℂ) - ((η : ℂ)⁻¹) • X :=
  rfl

/-- The reduction map \(T_1(X)=\operatorname{tr}(X)I-X\) is positive. -/
theorem reductionMap_one_isPositiveMap {D : ℕ} :
    IsPositiveMap (reductionMap D 1) := by
  intro X hX
  rcases isEmpty_or_nonempty (Fin D) with _ | _
  · rw [Subsingleton.elim (reductionMap D 1 X) 0]
    exact Matrix.PosSemidef.zero
  simpa [reductionMap] using
    (Matrix.PosSemidef.trace_smul_one_sub_self_posSemidef hX)

/-- Composing the reduction map \(T_1\) with transposition gives
\(X \mapsto \operatorname{tr}(X)I-X^{\mathsf T}\). -/
@[simp]
theorem reductionMap_one_comp_transpose_apply (D : ℕ) (X : Matrix (Fin D) (Fin D) ℂ) :
    ((reductionMap D 1).comp (transposeLinearMapComplex (Fin D))) X =
      Matrix.trace X • (1 : Matrix (Fin D) (Fin D) ℂ) - Xᵀ := by
  simp [reductionMap_apply, transposeLinearMapComplex, LinearMap.comp_apply]

/-- **Wolf Chapter 3, Example 3.1, equation (3.18).** The reduction map is
self-dual for the bilinear trace pairing:
\[
  \operatorname{tr}(T_\eta(\rho)X)=\operatorname{tr}(\rho T_\eta(X)).
\]
-/
theorem traceAdjointMap_reductionMap (D : ℕ) (η : ℝ) :
    Matrix.traceAdjointMap (reductionMap D η) = reductionMap D η := by
  classical
  apply LinearMap.ext
  intro ρ
  refine sub_eq_zero.mp ((Matrix.trace_mul_right_eq_zero_iff
    (M := Matrix.traceAdjointMap (reductionMap D η) ρ - reductionMap D η ρ)).1 ?_)
  intro X
  rw [Matrix.sub_mul, Matrix.trace_sub]
  have hleft :
      Matrix.trace (Matrix.traceAdjointMap (reductionMap D η) ρ * X) =
        Matrix.trace (ρ * reductionMap D η X) :=
    Matrix.trace_traceAdjointMap_mul (reductionMap D η) ρ X
  rw [hleft, sub_eq_zero]
  simp [reductionMap, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub,
    Matrix.trace_smul, mul_comm]

end Matrix

namespace ChoiJamiolkowski

open ChoiRectangular (choiMatrix choiMatrix_apply_single choiMatrix_add choiMatrix_smul)

variable {D : ℕ}

/-- The Choi matrix of the reduction map
\(T_\eta(X)=\operatorname{tr}(X)I-\eta^{-1}X\) is
\(D^{-1}I-\eta^{-1}|\Omega\rangle\langle\Omega|\). -/
theorem choiMatrix_reductionMap (η : ℝ) :
    choiMatrix (Matrix.reductionMap D η) =
      ((D : ℂ)⁻¹) • (1 : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) -
        ((η : ℂ)⁻¹) • Matrix.omegaProj D := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [choiMatrix_apply_single]
  by_cases hij : i = j <;> by_cases hab : a = b <;>
    simp [Matrix.reductionMap, Matrix.omegaProj_apply_ite, Matrix.single_apply, hij, hab, eq_comm,
      mul_sub, mul_comm]

/-- The Choi matrix of \(T_1 \circ \mathrm{transpose}\) is the normalized
antisymmetric-subspace operator \(D^{-1}(1-F)\). -/
theorem choiMatrix_reductionMap_one_comp_transpose :
    choiMatrix ((Matrix.reductionMap D 1).comp
      (Matrix.transposeLinearMapComplex (Fin D))) =
      ((D : ℂ)⁻¹) • ((1 : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) -
        Matrix.swapMatrix D) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [choiMatrix_apply_single, Matrix.reductionMap_one_comp_transpose_apply]
  by_cases h₂ : i₂ = j₂ <;>
    simp [Matrix.swapMatrix_apply, h₂, Matrix.one_apply, Matrix.single_apply, eq_comm, and_comm,
      mul_sub]

end ChoiJamiolkowski

namespace Matrix

variable {D : ℕ}

/-- The reduction map \(T_1(X)=\operatorname{tr}(X)I-X\) is completely copositive. Its
composition with transposition has Choi matrix \(D^{-1}(1-F)\), which is positive
semidefinite. -/
theorem reductionMap_one_isCompletelyCopositiveMap :
    IsCompletelyCopositiveMap (reductionMap D 1) := by
  rw [IsCompletelyCopositiveMap]
  refine (ChoiRectangular.isCPMap_iff_choiMatrix_posSemidef _).mpr ?_
  change (ChoiRectangular.choiMatrix
    ((reductionMap D 1).comp (transposeLinearMapComplex (Fin D)))).PosSemidef
  rw [ChoiJamiolkowski.choiMatrix_reductionMap_one_comp_transpose]
  exact (one_sub_swapMatrix_posSemidef D).smul (by positivity)

/-- The reduction map \(T_1\) is decomposable (indeed, completely copositive). -/
theorem reductionMap_one_isDecomposablePositiveMap :
    IsDecomposablePositiveMap (reductionMap D 1) := by
  refine ⟨0, reductionMap D 1, ?_, reductionMap_one_isCompletelyCopositiveMap, ?_⟩
  · refine ⟨0, Fin.elim0, ?_⟩
    intro X
    simp
  · simp

end Matrix
