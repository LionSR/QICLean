/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Choi.Rectangular
public import QICLean.Channel.Entanglement.Separable

/-!
# Entanglement-breaking maps and their Choi states

A linear map has separable reference-extended outputs on the positive cone
exactly when its normalized Choi matrix is separable. This is the
Choi criterion for entanglement breaking of Horodecki, Shor and Ruskai,
Theorem 4, with the output factor ordered first.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker MatrixOrder

noncomputable section

namespace Matrix

variable {a b r : ℕ}

local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
local notation "BiMat " m:max n:max => Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ

/-- A map breaks entanglement if applying it to one factor of any positive
joint input produces a separable matrix. For quantum channels this is the
usual criterion on joint density matrices; trace preservation is not part
of the predicate. -/
def IsEntanglementBreaking (T : Mat a →ₗ[ℂ] Mat b) : Prop :=
  ∀ (r : ℕ) (X : BiMat a r), X.PosSemidef → IsSeparable (tensorMapId T X)

private theorem partialTraceLeft_mul_left_kronecker_one_apply (B : Mat a) (X : BiMat a r)
    (k l : Fin r) :
    partialTraceLeft ((B ⊗ₖ (1 : Mat r)) * X) k l =
      ∑ i : Fin a, ∑ j : Fin a, B j i * X (i, k) (j, l) := by
  simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ,
    ite_true]
  rw [Finset.sum_comm]

private theorem partialTraceLeft_left_local_mul_comm (B : Mat a) (X : BiMat a r) :
    partialTraceLeft ((B ⊗ₖ (1 : Mat r)) * X) =
      partialTraceLeft (X * (B ⊗ₖ (1 : Mat r))) := by
  ext k l
  rw [partialTraceLeft_mul_left_kronecker_one_apply]
  simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [mul_comm]

private theorem partialTraceLeft_posSemidef_left_local_mul (B : Mat a) (hB : B.PosSemidef)
    (X : BiMat a r) (hX : X.PosSemidef) :
    (partialTraceLeft ((B ⊗ₖ (1 : Mat r)) * X)).PosSemidef := by
  let S := CFC.sqrt B
  let K := S ⊗ₖ (1 : Mat r)
  have hS : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hK : Kᴴ = K := by simp [K, conjTranspose_kronecker, hS.eq]
  have hKK : K * K = B ⊗ₖ (1 : Mat r) := by
    dsimp only [K]
    rw [← mul_kronecker_mul, one_mul]
    exact congrArg (fun A : Mat a => A ⊗ₖ (1 : Mat r))
      (CFC.sqrt_mul_sqrt_self B hB.nonneg)
  have he : partialTraceLeft ((B ⊗ₖ (1 : Mat r)) * X) = partialTraceLeft (K * X * Kᴴ) := by
    rw [hK, ← hKK, mul_assoc]
    exact partialTraceLeft_left_local_mul_comm S (K * X)
  rw [he]
  exact (hX.mul_mul_conjTranspose_same K).partialTraceLeft

private theorem tensorMapId_mapOfChoiMatrix_kronecker (A : Mat b) (B : Mat a) (X : BiMat a r) :
    tensorMapId (ChoiRectangular.mapOfChoiMatrix (A ⊗ₖ B)) X =
      (a : ℂ) • (A ⊗ₖ partialTraceLeft ((Bᵀ ⊗ₖ (1 : Mat r)) * X)) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [tensorMapId_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
    partialTraceLeft_mul_left_kronecker_one_apply]
  change (a : ℂ) * (∑ p : Fin a, ∑ q : Fin a, (A i j * B p q) * X (p, k) (q, l)) =
    (a : ℂ) * (A i j * ∑ p : Fin a, ∑ q : Fin a, B p q * X (p, k) (q, l))
  congr 1
  simp only [Finset.mul_sum, mul_assoc]

/-- Every linear map with separable Choi matrix sends positive joint inputs
to separable outputs for every finite untouched reference. -/
theorem isEntanglementBreaking_of_isSeparable_choiMatrix [NeZero a]
    {T : Mat a →ₗ[ℂ] Mat b} (hT : IsSeparable (ChoiRectangular.choiMatrix T)) :
    IsEntanglementBreaking T := by
  intro r X hX
  obtain ⟨ι, _, A, B, hAB, hJ⟩ := hT
  have hsum : T = ∑ i : ι, ChoiRectangular.mapOfChoiMatrix (A i ⊗ₖ B i) := by
    apply ChoiRectangular.choiMatrix_injective
    rw [ChoiRectangular.choiMatrix_sum, hJ]
    simp only [ChoiRectangular.choiMatrix_mapOfChoiMatrix]
  rw [hsum]
  have hXsum : tensorMapId (∑ i : ι, ChoiRectangular.mapOfChoiMatrix (A i ⊗ₖ B i)) X =
      ∑ i : ι, tensorMapId (ChoiRectangular.mapOfChoiMatrix (A i ⊗ₖ B i)) X := by
    ext ⟨p, k⟩ ⟨q, l⟩
    simp only [tensorMapId_apply, LinearMap.sum_apply, Matrix.sum_apply]
  rw [hXsum]
  apply isSeparable_sum Finset.univ
  intro i _
  rw [tensorMapId_mapOfChoiMatrix_kronecker]
  exact (isSeparable_kronecker (hAB i).1
    (partialTraceLeft_posSemidef_left_local_mul _ (hAB i).2.transpose X hX)).smul
      (c := (a : ℝ)) (by positivity)

/-- The normalized Choi matrix is the output on one half of a positive
maximally entangled projector, so it tests entanglement breaking exactly. -/
theorem isEntanglementBreaking_iff_isSeparable_choiMatrix [NeZero a]
    {T : Mat a →ₗ[ℂ] Mat b} :
    IsEntanglementBreaking T ↔ IsSeparable (ChoiRectangular.choiMatrix T) := by
  refine ⟨fun h => ?_, isEntanglementBreaking_of_isSeparable_choiMatrix⟩
  exact h a (omegaProj a) (posSemidef_vecMulVec_self_star (omegaVec a))

end Matrix
