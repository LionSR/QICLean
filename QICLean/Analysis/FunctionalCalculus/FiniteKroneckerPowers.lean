/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.Algebra.Kronecker.KroneckerFactorPositivity
import QICLean.Analysis.FunctionalCalculus.CfcKronecker
import Aesop.Main
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# Powers and traces of finite tensor products

A finite tensor product of Hermitian matrices is diagonal in the tensor products of their
eigenvectors. Real powers factor over finite tensor products of positive semidefinite matrices.
Together with multiplication and trace factorization, this gives the product law
for the overlaps used in finite-copy quantum hypothesis testing.
The factors may have different finite index types, and the empty product is included.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace Matrix

variable {N : ℕ} {I : Fin N → Type*} [∀ i, Fintype (I i)]

/-- The spectral form of a finite tensor product of Hermitian matrices: the tensor product of the
eigenvector unitaries diagonalizes it, with the products of the eigenvalues on the diagonal. -/
theorem piKronecker_spectral_form [∀ i, DecidableEq (I i)]
    {A : (i : Fin N) → Matrix (I i) (I i) ℂ} (hA : ∀ i, (A i).IsHermitian) :
    piKronecker A = piKronecker (fun i ↦ ((hA i).eigenvectorUnitary : Matrix (I i) (I i) ℂ)) *
      diagonal (fun x ↦ ((∏ i, (hA i).eigenvalues (x i) : ℝ) : ℂ)) *
        (piKronecker fun i ↦ ((hA i).eigenvectorUnitary : Matrix (I i) (I i) ℂ))ᴴ := by
  simp only [Complex.ofReal_prod]
  rw [← piKronecker_diagonal fun i j ↦ ((hA i).eigenvalues j : ℂ), conjTranspose_piKronecker,
    piKronecker_mul, piKronecker_mul]
  exact congrArg piKronecker (funext fun i ↦ (hA i).spectral_form)

/-- Real powers commute with a bijective change of matrix coordinates. -/
theorem PosSemidef.rpow_submatrix_equiv {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) (e : n ≃ m) (s : ℝ) :
    (A.submatrix e e) ^ s = (A ^ s).submatrix e e := by
  rw [CFC.rpow_eq_cfc_real (hA.submatrix e).nonneg, CFC.rpow_eq_cfc_real hA.nonneg]
  exact cfc_submatrix_equiv hA.isHermitian _ e.symm

/-- Real powers factor over finite tensor products of positive semidefinite matrices,
including singular factors, arbitrary real exponents, and the empty product. -/
theorem rpow_piKronecker [∀ i, DecidableEq (I i)]
    (A : (i : Fin N) → Matrix (I i) (I i) ℂ) (hA : ∀ i, (A i).PosSemidef) (s : ℝ) :
    (piKronecker A) ^ s = piKronecker (fun i ↦ (A i) ^ s) := by
  induction N with
  | zero =>
    have hzero (B : (i : Fin 0) → Matrix (I i) (I i) ℂ) : piKronecker B = 1 := by
      ext x y
      have hxy : x = y := Subsingleton.elim x y
      subst y
      simp
    rw [hzero, CFC.one_rpow, hzero]
  | succ N ih =>
    apply (submatrix_injective (Fin.consEquiv I).surjective (Fin.consEquiv I).surjective)
    dsimp only
    rw [← (piKronecker_posSemidef A hA).rpow_submatrix_equiv (Fin.consEquiv I),
      piKronecker_submatrix_cons, piKronecker_submatrix_cons,
      (hA 0).rpow_kronecker (piKronecker_posSemidef (Fin.tail A) (fun i ↦ hA i.succ)),
      ih (Fin.tail A) (fun i ↦ hA i.succ)]
    rfl

/-- Scalar homogeneity of real powers also holds for singular positive matrices
and nonnegative scalars, using the convention `0 ^ (0 : ℝ) = 1`. -/
theorem PosSemidef.smul_rpow {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (s : ℝ) :
    (c • A) ^ s = c ^ s • A ^ s := by
  rw [CFC.rpow_eq_cfc_real (hA.smul hc).nonneg, CFC.rpow_eq_cfc_real hA.nonneg]
  rw [← cfc_comp_smul c (fun x : ℝ ↦ x ^ s) A
    ((A.finite_real_spectrum.image _).continuousOn _),
    ← cfc_smul (c ^ s) (fun x : ℝ ↦ x ^ s) A (A.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun x hx ↦ Real.mul_rpow hc (spectrum_nonneg_of_nonneg hA.nonneg hx)

end Matrix
