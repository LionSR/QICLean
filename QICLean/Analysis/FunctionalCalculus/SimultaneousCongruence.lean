/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.FunctionalCalculus.MatrixSqrt

/-!
# Congruences of positive definite matrices to normal form

Congruence by its inverse square root takes a positive definite matrix to the identity. A further
unitary congruence then diagonalizes a second positive definite matrix.

## Main results

* `Matrix.conjTranspose_inv_sqrt_mul_self_mul_inv_sqrt_eq_one_of_posDef`: the congruence of a
  positive definite matrix by its inverse square root is the identity.
* `Matrix.PosDef.isUnit_det_inv_sqrt`: the inverse square root is invertible.
* `Matrix.PosDef.exists_simulDiag`: two positive definite matrices are brought to the identity and
  to a positive diagonal matrix by one congruence.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If A is positive definite, conjugation by its inverse square root
normalizes A to the identity. -/
theorem conjTranspose_inv_sqrt_mul_self_mul_inv_sqrt_eq_one_of_posDef
    (A : Matrix n n ℂ) (hA : A.PosDef) :
    ((CFC.sqrt A)⁻¹)ᴴ * A * (CFC.sqrt A)⁻¹ = 1 := by
  have hS := hA.isUnit_det_cfc_sqrt
  calc ((CFC.sqrt A)⁻¹)ᴴ * A * (CFC.sqrt A)⁻¹
      = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
        rw [conjTranspose_nonsing_inv, conjTranspose_cfc_sqrt,
          CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
    _ = 1 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hS, Matrix.mul_one,
          nonsing_inv_mul _ hS]

/-- The inverse square root of a positive definite matrix is invertible.

Auxiliary fact with no separate source statement: Wolf's Ch. 3 lemma (Making
positive maps trace preserving; `Notes/WolfNoteTexSource/ch03_positive_not_completely.tex`
lines 723--737) chooses $X=(T^*(\mathbb 1))^{-1/2}$ and uses its invertibility
implicitly; this lemma discharges that step. -/
theorem PosDef.isUnit_det_inv_sqrt {A : Matrix n n ℂ} (hA : A.PosDef) :
    IsUnit ((CFC.sqrt A)⁻¹).det :=
  (CFC.sqrt A).isUnit_nonsing_inv_det hA.isUnit_det_cfc_sqrt

/-- **Simultaneous diagonalization by congruence.** For positive definite `G₀` and `G₁` there are
an invertible `M` and a positive vector `q` with `Mᴴ G₀ M = 1` and `Mᴴ G₁ M = diag q`. -/
theorem PosDef.exists_simulDiag {G₀ G₁ : Matrix n n ℂ} (h₀ : G₀.PosDef) (h₁ : G₁.PosDef) :
    ∃ (M Minv : Matrix n n ℂ) (q : n → ℝ), Minv * M = 1 ∧ M * Minv = 1 ∧ (∀ j, 0 < q j) ∧
      Mᴴ * G₀ * M = 1 ∧ Mᴴ * G₁ * M = diagonal fun j ↦ (q j : ℂ) := by
  set R := (CFC.sqrt G₀)⁻¹
  have hR : Rᴴ * G₀ * R = 1 := conjTranspose_inv_sqrt_mul_self_mul_inv_sqrt_eq_one_of_posDef G₀ h₀
  have hu : IsUnit R := (isUnit_iff_isUnit_det _).mpr h₀.isUnit_det_inv_sqrt
  have hH : (Rᴴ * G₁ * R).PosDef := h₁.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu)
  let U : Matrix n n ℂ := hH.isHermitian.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hH.isHermitian.eigenvectorUnitary.property
  have hM : IsUnit (R * U).det :=
    (isUnit_iff_isUnit_det _).mp (hu.mul (IsUnit.of_mul_eq_one_right _ hU))
  have hdiag := hH.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hdiag
  refine ⟨R * U, (R * U)⁻¹, hH.isHermitian.eigenvalues, nonsing_inv_mul _ hM,
    mul_nonsing_inv _ hM, hH.eigenvalues_pos, ?_, ?_⟩
  · calc (R * U)ᴴ * G₀ * (R * U) = Uᴴ * (Rᴴ * G₀ * R) * U := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hR, Matrix.mul_one, hU]
  · calc (R * U)ᴴ * G₁ * (R * U) = Uᴴ * (Rᴴ * G₁ * R) * U := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := hdiag

end Matrix
