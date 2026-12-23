/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.MatrixAlgebra.SkolemNoetherUnitary
public import QICLean.Channel.Schwarz.PositiveMapProperties
public import QICLean.Channel.Schwarz.TwoPositive
public import QICLean.Algebra.Kronecker.PartialTranspose
public import QICLean.Algebra.Kronecker.TensorMap
public import QICLean.Channel.KrausMap.LocalizedKrausCPTP

/-!
# Positive automorphisms of complex matrix algebras

A positive algebra automorphism of a nonzero full complex matrix algebra
preserves adjoints and is therefore a star-algebra automorphism.  Unitary
Skolem--Noether then realizes it as conjugation by a unitary matrix.

## Main results

* `exists_unitary_conj_of_positive_algEquiv_matrix`
* `exists_unitary_conj_of_positive_bijective_multiplicative_matrix_linearMap`

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Appendix C.4, lines 1955--1997
* [Wolf--Perez-Garcia 2010] arXiv:1005.4545, Theorem 8

Also includes the merged declarations for:
Decomposable positive maps preserve positivity on PPT states.
-/

@[expose] public section

section PositiveSkolemNoetherSection

open scoped Matrix

namespace Matrix

/-- A positive algebra automorphism of a nonzero full complex matrix algebra
is implemented by unitary conjugation.

The positivity assumption is imposed on the underlying linear map.  It gives
adjoint preservation, after which unitary Skolem--Noether applies.

Source: CPSV16, arXiv:1606.00608, Appendix C.4, lines 1955--1997, together
with Wolf--Perez-Garcia, arXiv:1005.4545, Theorem 8. -/
theorem exists_unitary_conj_of_positive_algEquiv_matrix
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (f : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ)
    (hf : IsPositiveMap f.toLinearMap) :
    ∃ U : Matrix.unitaryGroup n ℂ, ∀ M : Matrix n n ℂ,
      f M = (U : Matrix n n ℂ) * M * (U : Matrix n n ℂ)ᴴ := by
  let fstar : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix n n ℂ :=
    StarAlgEquiv.ofAlgEquiv f fun M ↦ by
      rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
      exact hf.map_conjTranspose M
  exact exists_unitary_conj_of_starAlgEquiv_matrix fstar

/-- A positive, bijective, multiplicative linear endomorphism of a
nonzero full complex matrix algebra is implemented by unitary conjugation.

This form permits applications in which the algebra equivalence has first
been constructed as a linear extension.

Source: CPSV16, arXiv:1606.00608, Appendix C.4, lines 1955--1997, together
with Wolf--Perez-Garcia, arXiv:1005.4545, Theorem 8. -/
theorem exists_unitary_conj_of_positive_bijective_multiplicative_matrix_linearMap
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hMul : ∀ A B, T (A * B) = T A * T B)
    (hBij : Function.Bijective T)
    (hPos : IsPositiveMap T) :
    ∃ U : Matrix.unitaryGroup n ℂ, ∀ M : Matrix n n ℂ,
      T M = (U : Matrix n n ℂ) * M * (U : Matrix n n ℂ)ᴴ := by
  obtain ⟨X, hX⟩ := hBij.2 1
  have hOne : T 1 = 1 := by
    calc
      T 1 = 1 * T 1 := (one_mul _).symm
      _ = T X * T 1 := by rw [hX]
      _ = T (X * 1) := (hMul X 1).symm
      _ = 1 := by rw [mul_one, hX]
  let f : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ :=
    AlgEquiv.ofBijective
      { toFun := T
        map_one' := hOne
        map_mul' := hMul
        map_zero' := T.map_zero
        map_add' := T.map_add
        commutes' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one, T.map_smul, hOne] }
      hBij
  have hfPos : IsPositiveMap f.toLinearMap := by
    intro M hM
    exact hPos M hM
  obtain ⟨U, hU⟩ := exists_unitary_conj_of_positive_algEquiv_matrix f hfPos
  exact ⟨U, hU⟩

end Matrix

end PositiveSkolemNoetherSection

section DecomposablePPTSection

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

variable {d d' k : ℕ}

namespace Matrix

/-- Ampliating `F` precomposed with transposition equals ampliating `F` after
taking the first-factor partial transpose of the input. Both sides evaluate `F`
on the matrix `X(j₁, i₂)(i₁, j₂)` at entry `(i₁, j₁)`: the left side transposes the
`(i₂, j₂)`-slice of `X` before feeding it to `F`, and the right side reads that
same transposed slice directly off `partialTransposeLeft X`. -/
theorem tensorMapId_comp_transposeLinearMapComplex
    (F : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ)
    (X : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ) :
    tensorMapId (F.comp (Matrix.transposeLinearMapComplex (Fin d))) X
      = tensorMapId F (partialTransposeLeft X) := by
  have hslice : ∀ i₂ j₂ : Fin k,
      (bipartiteSlice X i₂ j₂)ᵀ = bipartiteSlice (partialTransposeLeft X) i₂ j₂ := by
    intro i₂ j₂
    ext i₁ j₁
    simp [Matrix.transpose_apply, partialTransposeLeft_apply]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  change (F ((bipartiteSlice X i₂ j₂)ᵀ)) i₁ j₁
      = (F (bipartiteSlice (partialTransposeLeft X) i₂ j₂)) i₁ j₁
  rw [hslice]

end Matrix

/-- **Decomposable maps cannot detect PPT entanglement (Wolf Ch. 3).** If `E` is a
decomposable positive map and `ρ` is a PPT state (positive semidefinite with
positive partial transpose), then the ampliation `(E ⊗ id)(ρ)` is positive
semidefinite. The completely positive summand preserves positivity of `ρ`
directly; the completely copositive summand preserves positivity of `ρ`'s
partial transpose, which is exactly the PPT hypothesis. -/
theorem IsDecomposablePositiveMap.tensorMapId_posSemidef_of_isPPT
    {E : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (hE : IsDecomposablePositiveMap E)
    {ρ : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ}
    (hρ : ρ.PosSemidef) (hPPT : Matrix.IsPPT ρ) :
    (Matrix.tensorMapId E ρ).PosSemidef := by
  obtain ⟨Ecp, Eccp, hcp, hccp, rfl⟩ := hE
  have hsum : Matrix.tensorMapId (Ecp + Eccp) ρ
      = Matrix.tensorMapId Ecp ρ + Matrix.tensorMapId Eccp ρ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.tensorMapId_apply, LinearMap.add_apply, Matrix.add_apply]
  rw [hsum]
  have h1 : (Matrix.tensorMapId Ecp ρ).PosSemidef :=
    Matrix.tensorMapId_posSemidef_of_isCPMap hcp hρ
  have heq : Matrix.tensorMapId (Eccp.comp (Matrix.transposeLinearMapComplex (Fin d)))
      (Matrix.partialTransposeLeft ρ) = Matrix.tensorMapId Eccp ρ := by
    rw [Matrix.tensorMapId_comp_transposeLinearMapComplex Eccp (Matrix.partialTransposeLeft ρ),
      Matrix.partialTransposeLeft_partialTransposeLeft]
  have h2 : (Matrix.tensorMapId Eccp ρ).PosSemidef :=
    heq ▸ Matrix.tensorMapId_posSemidef_of_isCPMap hccp hPPT
  exact h1.add h2

/-- **Witness criterion for indecomposability (Wolf Ch. 3).** A PPT state on
which the ampliation of a positive map `E` fails to be positive semidefinite
witnesses that `E` is not decomposable, since decomposable maps preserve
positivity on PPT states
(`IsDecomposablePositiveMap.tensorMapId_posSemidef_of_isPPT`). -/
theorem not_isDecomposablePositiveMap_of_isPPT_not_tensorMapId_posSemidef
    {E : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    {ρ : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ}
    (hρ : ρ.PosSemidef) (hPPT : Matrix.IsPPT ρ)
    (hneg : ¬ (Matrix.tensorMapId E ρ).PosSemidef) :
    ¬ IsDecomposablePositiveMap E :=
  fun hE => hneg (hE.tensorMapId_posSemidef_of_isPPT hρ hPPT)

/-- A positive map detected by a PPT state is indecomposable. This is the map-side
contrapositive of the preservation theorem above. -/
theorem IsPositiveMap.isIndecomposablePositiveMap_of_isPPT_not_tensorMapId_posSemidef
    {E : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (hE : IsPositiveMap E)
    {ρ : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ}
    (hρ : ρ.PosSemidef) (hPPT : Matrix.IsPPT ρ)
    (hneg : ¬ (Matrix.tensorMapId E ρ).PosSemidef) :
    IsIndecomposablePositiveMap E :=
  ⟨hE, not_isDecomposablePositiveMap_of_isPPT_not_tensorMapId_posSemidef
    hρ hPPT hneg⟩

end DecomposablePPTSection
