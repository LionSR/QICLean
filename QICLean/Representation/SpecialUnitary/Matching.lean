/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.PiKronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
import QICLean.Representation.Permutation.DoubleCommutant
import QICLean.Representation.Twirl.UnitaryCommutant
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Intertwiners of tensor powers of the special unitary group with equal numbers of factors

Schur–Weyl duality in the direction of the first fundamental theorem of invariant theory: a matrix
from `(ℂ^Ω)^{⊗J}` to `(ℂ^Ω)^{⊗I}`, `|I| = |J|`, that intertwines `U^{⊗J}` and `U^{⊗I}` for every
`U ∈ SU(Ω)` is a combination of the matrices `δ_{x, y ∘ σ}` of the matchings `σ : I ≃ J` of the
two families of factors (`Matrix.mem_span_matching`).

An operator commuting with all unitary tensor powers commutes with the commutant of the copy
permutations (`TensorPower.commute_of_mem_commutant_of_forall_unitary`), so by the double
commutant theorem it is a combination of the copy permutations
(`PermutationRepresentation.mem_span_permOp`). The determinant is removed: a unitary matrix is a
scalar times a special unitary one, and the scalar acts by the same power on both sides.

For `|I| ≠ |J|` the invariants of `SU(Ω)` also contain the determinants; see
`QICLean/Representation/SpecialUnitary/Junction.lean`.

Adapted from LGTLean, `LGTLean/Rep/UnitaryTensorInvariants.lean` at commit `6286afc`, ported from
Lean v4.36 to v4.37; `PermutationRepresentation.mem_span_permOp` moved to
`QICLean/Representation/Permutation/DoubleCommutant.lean`.

## Main definitions

* `Matrix.matching` — the matrix `δ_{x, y ∘ σ}` of a matching `σ : I ≃ J` of tensor factors.

## Main results

* `Matrix.exists_smul_mem_specialUnitaryGroup` — a unitary matrix is a scalar times a special
  unitary matrix.
* `Matrix.mem_span_matching` — Schur–Weyl duality for `SU(Ω)` with equal numbers of factors.
-/

@[expose] public section

open Matrix

noncomputable section

namespace Matrix

open TensorPower PermutationRepresentation

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- A unitary matrix is a scalar times a special unitary matrix. -/
theorem exists_smul_mem_specialUnitaryGroup {U : Matrix Ω Ω ℂ} (hU : U ∈ unitaryGroup Ω ℂ) :
    ∃ c : ℂ, ∃ W ∈ specialUnitaryGroup Ω ℂ, U = c • W := by
  rcases isEmpty_or_nonempty Ω with h | h
  · exact ⟨1, 1, one_mem _, Subsingleton.elim _ _⟩
  · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq U.det (Fintype.card_pos (α := Ω))
    have hdet : ‖U.det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary hU)
    have hc1 : ‖c‖ = 1 := by
      rw [← hc, norm_pow] at hdet
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hdet
    have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc1
    refine ⟨c, c⁻¹ • U, mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩, by
      rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]⟩
    · rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff.mp hU]
      have : c⁻¹ * star c⁻¹ = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inv, hc1]
        simp
      rw [this, one_smul]
    · rw [det_smul, inv_pow, hc, inv_mul_cancel₀]
      exact fun h ↦ by simp [h] at hdet

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- **The matrix of a matching** `σ : I ≃ J` of the tensor factors: `δ_{x, y ∘ σ}`. -/
def matching (Ω : Type*) [DecidableEq Ω] (σ : I ≃ J) : Matrix (I → Ω) (J → Ω) ℂ :=
  Matrix.of fun x y ↦ if ∀ i, x i = y (σ i) then 1 else 0

/-- **Schur–Weyl duality for `SU(Ω)`**: a matrix from `(ℂ^Ω)^{⊗J}` to `(ℂ^Ω)^{⊗I}`, with as many
factors on both sides, that intertwines the tensor powers of every special unitary matrix is a
combination of the matrices of the matchings of the factors. -/
theorem mem_span_matching (hcard : Fintype.card I = Fintype.card J)
    {X : Matrix (I → Ω) (J → Ω) ℂ}
    (hX : ∀ U ∈ specialUnitaryGroup Ω ℂ,
      piKronecker (fun _ : I ↦ U) * X = X * piKronecker fun _ : J ↦ U) :
    X ∈ Submodule.span ℂ (Set.range (matching (I := I) (J := J) Ω)) := by
  classical
  let e : I ≃ Fin (Fintype.card J) := (Fintype.equivFin I).trans (finCongr hcard)
  let e' : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let ε : (Fin (Fintype.card J) → Ω) ≃ (I → Ω) := (Equiv.arrowCongr e (Equiv.refl Ω)).symm
  let ε' : (Fin (Fintype.card J) → Ω) ≃ (J → Ω) := (Equiv.arrowCongr e' (Equiv.refl Ω)).symm
  have hpow : ∀ U : Matrix Ω Ω ℂ, tensorPow U = (piKronecker fun _ : I ↦ U).submatrix ε ε := by
    intro U
    ext x y
    rw [tensorPow_apply, submatrix_apply, piKronecker_apply]
    exact (e.prod_comp fun j ↦ U (x j) (y j)).symm
  have hpow' : ∀ U : Matrix Ω Ω ℂ, tensorPow U = (piKronecker fun _ : J ↦ U).submatrix ε' ε' := by
    intro U
    ext x y
    rw [tensorPow_apply, submatrix_apply, piKronecker_apply]
    exact (e'.prod_comp fun j ↦ U (x j) (y j)).symm
  have hU : ∀ U ∈ unitaryGroup Ω ℂ, Commute (X.submatrix ε ε') (tensorPow U) := by
    intro U hU
    obtain ⟨c, W, hW, rfl⟩ := exists_smul_mem_specialUnitaryGroup hU
    have hc : tensorPow (k := Fintype.card J) (c • W) = c ^ Fintype.card J • tensorPow W := by
      ext x y
      simp [tensorPow_apply, Finset.prod_mul_distrib]
    rw [hc]
    refine Commute.smul_right ?_ _
    change X.submatrix ε ε' * tensorPow W = tensorPow W * X.submatrix ε ε'
    conv_lhs => rw [hpow']
    rw [hpow, submatrix_mul_equiv, submatrix_mul_equiv, hX W hW]
  have h := mem_span_permOp (copyPerm Ω (Fintype.card J)) (X := X.submatrix ε ε') fun Z hZ ↦
    commute_of_mem_commutant_of_forall_unitary hU Z hZ
  have h' := Submodule.apply_mem_span_image_of_mem_span
    ((reindexLinearEquiv ℂ ℂ ε ε').toLinearMap) h
  have hX' : reindexLinearEquiv ℂ ℂ ε ε' (X.submatrix ε ε') = X := by
    ext x y
    simp
  rw [LinearEquiv.coe_toLinearMap, hX'] at h'
  refine Submodule.span_mono ?_ h'
  rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
  refine ⟨(e.trans σ⁻¹).trans e'.symm, ?_⟩
  ext x y
  change (if ∀ i, x i = y (((e.trans σ⁻¹).trans e'.symm) i) then (1 : ℂ) else 0) =
    permOp (copyPerm Ω (Fintype.card J)) σ (ε.symm x) (ε'.symm y)
  rw [permOp_apply_apply]
  congr 1
  rw [eq_iff_iff, funext_iff]
  constructor
  · intro h j
    have := h (e.symm j)
    simpa [ε, ε', Equiv.arrowCongr] using this.symm
  · intro h i
    have := h (e i)
    simpa [ε, ε', Equiv.arrowCongr] using this.symm

end Matrix
