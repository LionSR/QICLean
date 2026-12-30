/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.CopositiveClosure
import QICLean.Channel.Choi.JamiolkowskiSpectrum
import QICLean.Channel.Entanglement.TransposeDepolarizingSeparable

/-!
# Local filtering, diagonal product states and convexity

We use only nonnegative weights and retain the zero operator throughout.
No bound on the trace is needed.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace Matrix

variable {a b c d : ℕ}
local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {E : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
  {F : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ}

/-- An arbitrary pair of rectangular local filters preserves separability. -/
theorem IsSeparable.localFilters
    {X : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (hX : IsSeparable X)
    (P : Matrix (Fin c) (Fin a) ℂ) (Q : Matrix (Fin d) (Fin b) ℂ) :
    IsSeparable ((P ⊗ₖ Q) * X * (P ⊗ₖ Q)ᴴ) := by
  obtain ⟨ι, _, A, B, h, rfl⟩ := hX
  rw [Matrix.mul_sum, Matrix.sum_mul, conjTranspose_kronecker]
  apply isSeparable_sum Finset.univ
  intro i _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  exact isSeparable_kronecker ((h i).1.mul_mul_conjTranspose_same _)
    ((h i).2.mul_mul_conjTranspose_same _)

/-- Arbitrary nonnegative diagonal populations give a separable matrix. -/
theorem isSeparable_diagonal {f : Fin a × Fin b → ℝ} (hf : ∀ x, 0 ≤ f x) :
    IsSeparable (diagonal (fun x => (f x : ℂ))) := by
  rw [← sum_single_eq_diagonal]
  apply isSeparable_sum Finset.univ
  rintro ⟨i, j⟩ _
  have h := (isSeparable_kronecker (single_mem_densityMatrices i).1
    (single_mem_densityMatrices j).1).smul (hf (i, j))
  simpa only [single_kronecker_single, mul_one, Matrix.smul_single, smul_eq_mul] using h

/-- Entanglement-breaking maps are closed under addition. -/
theorem IsEntanglementBreaking.add {G : Mat a →ₗ[ℂ] Mat b}
    (hE : IsEntanglementBreaking E) (hG : IsEntanglementBreaking G) :
    IsEntanglementBreaking (E + G) := by
  rw [isEntanglementBreaking_iff_isSeparable_choiMatrix, choiMatrix_add]
  exact (isEntanglementBreaking_iff_isSeparable_choiMatrix.mp hE).add
    (isEntanglementBreaking_iff_isSeparable_choiMatrix.mp hG)

/-- Entanglement-breaking maps are closed under nonnegative scaling. -/
theorem IsEntanglementBreaking.smul_nonneg {p : ℝ}
    (h : IsEntanglementBreaking E) (hp : 0 ≤ p) :
    IsEntanglementBreaking ((p : ℂ) • E) := by
  rw [isEntanglementBreaking_iff_isSeparable_choiMatrix, choiMatrix_smul]
  exact (isEntanglementBreaking_iff_isSeparable_choiMatrix.mp h).smul hp

/-- Discarding the input and preparing any positive matrix breaks entanglement. -/
theorem tracePrepareMap_isEntanglementBreaking {ρ : Mat b} (hρ : ρ.PosSemidef) :
    IsEntanglementBreaking (tracePrepareMap (α := Fin a) ρ) := by
  rw [isEntanglementBreaking_iff_isSeparable_choiMatrix, choiMatrix_tracePrepareMap]
  simpa only [one_div, Complex.ofReal_inv, Complex.ofReal_natCast] using
    (isSeparable_kronecker hρ (PosSemidef.one (n := Fin a))).smul
      (c := (a : ℝ)⁻¹) (by positivity)

/-- Transposing the output does not affect entanglement breaking. -/
theorem isEntanglementBreaking_transpose_comp_iff :
    IsEntanglementBreaking ((transposeLinearMapComplex (Fin b)).comp E) ↔
      IsEntanglementBreaking E :=
  ⟨fun h => transposeLinearMapComplex_isPositiveMap.comp_isEntanglementBreaking h,
    fun h => transposeLinearMapComplex_isPositiveMap.comp_isEntanglementBreaking h⟩

end Matrix
