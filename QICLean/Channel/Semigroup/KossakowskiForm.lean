/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import QICLean.Analysis.Norm.MatrixOperatorSpace
public import QICLean.Channel.Semigroup.LindbladForm
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt

/-!
# Kossakowski Matrix Form — Wolf Theorem 7.1, Equation (7.23)

This file defines the Kossakowski matrix form of a quantum dynamical semigroup
generator (Wolf Equation 7.23) and proves its equivalence with the Lindblad form.

## Main definitions

* `TracelessBasisKossakowskiForm` — Wolf's Kossakowski data in a fixed basis
  of the traceless matrices, with a positive semidefinite Kossakowski matrix.
* `KossakowskiForm` — the algebraic variant for an arbitrary finite family:
  `L(ρ) = i[ρ,H] + ½ Σ_{k,l} C_{lk} ([F_k, ρ F_l†] + [F_k ρ, F_l†])`.

## Main results

* `gksl_iff_basis_kossakowskiForm` — Wolf's Theorem 7.1, Equation (7.23), for any prescribed
  basis of the traceless matrices.
* `exists_basis_kossakowskiForm_iff_lindbladForm` — Kossakowski form in a prescribed basis ↔
  Lindblad form.
* `kossakowski_iff_lindblad` — algebraic Kossakowski ↔ Lindblad conversion.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 7.1.2, Theorem 7.1, Equation 7.23]
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators NNReal MatrixOrder TNOperatorSpace
open Matrix

noncomputable section

variable {D : ℕ}

section KossakowskiForms

/-! ## Wolf Theorem 7.1: Kossakowski matrix form (Equation 7.23) -/

/-- The complex linear subspace of traceless matrices in `M_D(ℂ)`.

This is the space spanned by `F₁, …, F_{D²-1}` in Wolf, Theorem 7.1,
Equation (7.23). -/
def tracelessMatrixSubspace (D : ℕ) :
    Submodule ℂ (Matrix (Fin D) (Fin D) ℂ) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin D) ℂ ℂ)

/-- The space of traceless `D × D` matrices has dimension `D² - 1`, as used
in Wolf, Theorem 7.1, Equation (7.23). -/
theorem finrank_tracelessMatrixSubspace :
    Module.finrank ℂ (tracelessMatrixSubspace D) = D ^ 2 - 1 := by
  by_cases hD : D = 0
  · subst D
    simpa using
      (Module.finrank_eq_zero_of_subsingleton ℂ (tracelessMatrixSubspace 0))
  · have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin D) ℂ ℂ) :=
      LinearMap.surjective fun h ↦ hD (by
        simpa using LinearMap.congr_fun h (1 : Matrix (Fin D) (Fin D) ℂ))
    have hrn := (Matrix.traceLinearMap (Fin D) ℂ ℂ).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, Module.finrank_matrix,
      Module.finrank_self, Fintype.card_fin, mul_one, ← sq] at hrn
    change Module.finrank ℂ (LinearMap.ker (Matrix.traceLinearMap (Fin D) ℂ ℂ)) = _
    omega

/-- The **Kossakowski form** of a generator (Wolf Equation 7.23):
`L(ρ) = i[ρ,H] + ½ Σ_{k,l} C_{lk} ([F_k, ρ F_l†] + [F_k ρ, F_l†])`
where `C ≥ 0` is the Kossakowski matrix and `F` is the chosen family of
matrices. In the paper this family is a basis of traceless matrices; the
current structure states only the data used in the algebraic conversion to
Lindblad form. -/
structure KossakowskiForm (D : ℕ) where
  /-- The number of matrices in the chosen family `F`. -/
  n : ℕ
  /-- The Hamiltonian (must be Hermitian). -/
  H : Matrix (Fin D) (Fin D) ℂ
  /-- The family of matrices appearing in the Kossakowski sum. -/
  F : Fin n → Matrix (Fin D) (Fin D) ℂ
  /-- The Kossakowski matrix (must be PSD). -/
  C : Matrix (Fin n) (Fin n) ℂ
  /-- Hermiticity of H. -/
  H_hermitian : H.IsHermitian
  /-- PSD of C. -/
  C_posSemidef : C.PosSemidef

/-- The source-facing Kossakowski data of Wolf, Theorem 7.1, Equation (7.23).
The family `F₁, …, F_{D²-1}` is a basis of the traceless matrices, and
`C` is the positive semidefinite Kossakowski matrix in that fixed basis. -/
structure TracelessBasisKossakowskiForm (D : ℕ) where
  /-- The Hamiltonian `H`. -/
  H : Matrix (Fin D) (Fin D) ℂ
  /-- The fixed basis `F₁, …, F_{D²-1}` of the traceless matrices. -/
  F : Module.Basis (Fin (D ^ 2 - 1)) ℂ (tracelessMatrixSubspace D)
  /-- The Kossakowski matrix `C` in the basis `F`. -/
  C : Matrix (Fin (D ^ 2 - 1)) (Fin (D ^ 2 - 1)) ℂ
  /-- The Hamiltonian is Hermitian. -/
  H_hermitian : H.IsHermitian
  /-- The Kossakowski matrix is positive semidefinite. -/
  C_posSemidef : C.PosSemidef

/-- Forgetting that `F` is a basis of traceless matrices gives the algebraic
Kossakowski form with the same `H`, `F`, and `C`. -/
def TracelessBasisKossakowskiForm.toKossakowskiForm
    (K : TracelessBasisKossakowskiForm D) : KossakowskiForm D where
  n := D ^ 2 - 1
  H := K.H
  F := fun k ↦ K.F k
  C := K.C
  H_hermitian := K.H_hermitian
  C_posSemidef := K.C_posSemidef

/-- The linear map defined by a Kossakowski form. -/
def KossakowskiForm.toLinearMap (K : KossakowskiForm D) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ where
  toFun ρ :=
    Complex.I • (ρ * K.H - K.H * ρ) +
      (1 / 2 : ℂ) • ∑ k : Fin K.n, ∑ l : Fin K.n, K.C l k • (
        (K.F k * ρ * (K.F l)ᴴ - (K.F l)ᴴ * K.F k * ρ) +
        (K.F k * ρ * (K.F l)ᴴ - ρ * (K.F l)ᴴ * K.F k))
  map_add' ρ σ := by
    simp only [mul_add, add_mul, add_sub_add_comm, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' c ρ := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_add,
      smul_comm _ c, ← Finset.smul_sum]

/-- The linear map in Wolf's basis-level Kossakowski form (Equation (7.23)). -/
def TracelessBasisKossakowskiForm.toLinearMap
    (K : TracelessBasisKossakowskiForm D) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
  K.toKossakowskiForm.toLinearMap

/-- The Lindblad form obtained from Wolf's factorization
`C = (sqrt C)ᴴ * sqrt C` in the chosen traceless basis.

Its Lindblad operators are
`Lⱼ = ∑ₖ (sqrt C)ⱼₖ Fₖ`, as in the proof of Wolf, Theorem 7.1,
`Notes/WolfNoteTexSource/ch07_semigroup_structure.tex`, lines 258--263. -/
def TracelessBasisKossakowskiForm.sqrtLindbladForm
    (K : TracelessBasisKossakowskiForm D) : LindbladForm D where
  r := D ^ 2 - 1
  H := K.toKossakowskiForm.H
  L := fun j ↦ ∑ k, (CFC.sqrt K.C) j k • K.toKossakowskiForm.F k
  H_hermitian := K.toKossakowskiForm.H_hermitian

/-- The square-root Lindblad operators of a basis-level Kossakowski form are
traceless. -/
theorem TracelessBasisKossakowskiForm.sqrtLindbladForm_hasTracelessKraus
    (K : TracelessBasisKossakowskiForm D) :
    K.sqrtLindbladForm.HasTracelessKraus := by
  intro j
  simp only [TracelessBasisKossakowskiForm.sqrtLindbladForm,
    Matrix.trace_sum, Matrix.trace_smul]
  apply Finset.sum_eq_zero
  intro k _
  have hk : trace (K.F k : Matrix (Fin D) (Fin D) ℂ) = 0 := by
    exact (K.F k).property
  change (CFC.sqrt K.C) j k • trace (K.F k : Matrix (Fin D) (Fin D) ℂ) = 0
  rw [hk, smul_zero]

/-- Wolf's positive-semidefinite factorization of the Kossakowski matrix:
`C = (sqrt C)† * sqrt C`. -/
theorem KossakowskiForm.C_eq_conjTranspose_sqrt_mul_sqrt (K : KossakowskiForm D) :
    K.C = (CFC.sqrt K.C)ᴴ * CFC.sqrt K.C := by
  rw [Matrix.conjTranspose_cfc_sqrt, CFC.sqrt_mul_sqrt_self K.C K.C_posSemidef.nonneg]

/-! ### Auxiliary lemmas for Kossakowski ↔ Lindblad conversion -/

/-- Bilinear sum identity: `Σⱼ (Σₖ B_{jk}•Fₖ) * M * (Σₖ B_{jk}•Fₖ)†`
equals `Σₖₗ (B†B)_{lk} • (Fₖ * M * Fₗ†)`. Used in Kossakowski ↔ Lindblad. -/
theorem kraus_sum_eq_double_sum {r n : ℕ}
    (B : Matrix (Fin r) (Fin n) ℂ)
    (F : Fin n → Matrix (Fin D) (Fin D) ℂ)
    (M : Matrix (Fin D) (Fin D) ℂ) :
    ∑ j : Fin r, (∑ k, B j k • F k) * M * (∑ k, B j k • F k)ᴴ =
    ∑ k : Fin n, ∑ l : Fin n, (Bᴴ * B) l k • (F k * M * (F l)ᴴ) := by
  simp_rw [conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def]
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  rw [← Finset.sum_smul]; congr 1
  simp [conjTranspose_apply, Matrix.mul_apply, mul_comm]

/-- Adjoint variant: `Σⱼ Lⱼ†Lⱼ = Σₗ Σₖ (B†B)_{lk} • (Fₗ†Fₖ)`. -/
theorem adj_kraus_sum_eq_double_sum {r n : ℕ}
    (B : Matrix (Fin r) (Fin n) ℂ)
    (F : Fin n → Matrix (Fin D) (Fin D) ℂ) :
    ∑ j : Fin r, (∑ k, B j k • F k)ᴴ * (∑ k, B j k • F k) =
    ∑ l : Fin n, ∑ k : Fin n, (Bᴴ * B) l k • ((F l)ᴴ * F k) := by
  simp_rw [conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def]
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [← Finset.sum_smul]; congr 1

/-- A factorization `C = BᴴB` converts a Kossakowski form into the
corresponding Lindblad family `Lⱼ = ∑ₖ Bⱼₖ Fₖ`. -/
theorem KossakowskiForm.toLinearMap_eq_lindblad_of_factor
    {r : ℕ} (K : KossakowskiForm D)
    (B : Matrix (Fin r) (Fin K.n) ℂ)
    (hB : K.C = Bᴴ * B) :
    K.toLinearMap =
      (LindbladForm.mk r K.H (fun j ↦ ∑ k, B j k • K.F k) K.H_hermitian).toLinearMap := by
  ext1 ρ
  have hφ := kraus_sum_eq_double_sum B K.F ρ
  have hκ := adj_kraus_sum_eq_double_sum B K.F
  rw [← hB, Finset.sum_comm] at hκ
  rw [← hB] at hφ
  refine congrArg (Complex.I • (ρ * K.H - K.H * ρ) + ·) ?_
  simp only [dissipator, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum, hφ, hκ]
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_assoc]
  module

/-- The basis-level Kossakowski form and its square-root Lindblad form define
the same generator. -/
theorem TracelessBasisKossakowskiForm.toLinearMap_eq_sqrtLindbladForm
    (K : TracelessBasisKossakowskiForm D) :
    K.toLinearMap = K.sqrtLindbladForm.toLinearMap :=
  K.toKossakowskiForm.toLinearMap_eq_lindblad_of_factor _
    K.toKossakowskiForm.C_eq_conjTranspose_sqrt_mul_sqrt

/-- The Kossakowski form is equivalent to the Lindblad form:
diagonalizing `C = M†M` converts between the two.
(Wolf proof of Theorem 7.1, last paragraph) -/
theorem kossakowski_iff_lindblad
    (L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) :
    (∃ K : KossakowskiForm D, L = K.toLinearMap) ↔
    (∃ F : LindbladForm D, L = F.toLinearMap) := by
  constructor
  · rintro ⟨K, rfl⟩
    exact ⟨_, K.toLinearMap_eq_lindblad_of_factor _ K.C_eq_conjTranspose_sqrt_mul_sqrt⟩
  · rintro ⟨F, rfl⟩
    refine ⟨⟨F.r, F.H, F.L, 1, F.H_hermitian, Matrix.PosSemidef.one⟩, ?_⟩
    rw [KossakowskiForm.toLinearMap_eq_lindblad_of_factor (r := F.r) _ 1
      (by rw [Matrix.conjTranspose_one, Matrix.one_mul])]
    simp [Matrix.one_apply]

/-- For any basis `b` of the traceless matrices, a linear map has a Kossakowski form in the basis
`b` (Wolf, Theorem 7.1, Equation (7.23)) if and only if it has Lindblad form
(Equations (7.21)--(7.22)).

The reverse implication follows Wolf's proof: choose traceless Lindblad
operators, expand `Lⱼ = ∑ₖ Mⱼₖ Fₖ` in the given basis of the traceless matrices,
and take the Kossakowski matrix `C = MᴴM`. -/
theorem exists_basis_kossakowskiForm_iff_lindbladForm
    (b : Module.Basis (Fin (D ^ 2 - 1)) ℂ (tracelessMatrixSubspace D))
    (L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) :
    (∃ K : TracelessBasisKossakowskiForm D, K.F = b ∧ L = K.toLinearMap) ↔
    (∃ F : LindbladForm D, L = F.toLinearMap) := by
  constructor
  · rintro ⟨K, -, hK⟩
    exact (kossakowski_iff_lindblad L).mp ⟨K.toKossakowskiForm, hK⟩
  · rintro ⟨G, hG⟩
    obtain ⟨G', hG', htr⟩ := G.exists_traceless
    let v : Fin G'.r → tracelessMatrixSubspace D := fun j ↦
      ⟨G'.L j, by
        change trace (G'.L j) = 0
        exact htr j⟩
    let M : Matrix (Fin G'.r) (Fin (D ^ 2 - 1)) ℂ :=
      fun j k ↦ b.repr (v j) k
    have h_expand : ∀ j : Fin G'.r,
        G'.L j = ∑ k, M j k • (b k : Matrix (Fin D) (Fin D) ℂ) := by
      intro j
      have h := congrArg (tracelessMatrixSubspace D).subtype
        (b.sum_repr (v j)).symm
      simpa only [M, v, map_sum, map_smul, Submodule.subtype_apply] using h
    let K : TracelessBasisKossakowskiForm D :=
      ⟨G'.H, b, Mᴴ * M, G'.H_hermitian,
        Matrix.posSemidef_conjTranspose_mul_self M⟩
    refine ⟨K, rfl, hG.trans (hG'.symm.trans ?_)⟩
    refine Eq.trans ?_ (K.toKossakowskiForm.toLinearMap_eq_lindblad_of_factor M rfl).symm
    exact congrArg (fun L' ↦ (LindbladForm.mk G'.r G'.H L' G'.H_hermitian).toLinearMap)
      (funext h_expand)

/-- A linear map has a Kossakowski form in some basis of the traceless matrices if and only if it
has Lindblad form. The basis can be prescribed:
`exists_basis_kossakowskiForm_iff_lindbladForm`. -/
theorem tracelessBasisKossakowski_iff_lindbladForm
    (L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) :
    (∃ K : TracelessBasisKossakowskiForm D, L = K.toLinearMap) ↔
    (∃ F : LindbladForm D, L = F.toLinearMap) := by
  refine ⟨fun ⟨K, hK⟩ ↦ (exists_basis_kossakowskiForm_iff_lindbladForm K.F L).1 ⟨K, rfl, hK⟩,
    fun h ↦ ?_⟩
  obtain ⟨K, -, hK⟩ := (exists_basis_kossakowskiForm_iff_lindbladForm
    (Module.finBasisOfFinrankEq ℂ (tracelessMatrixSubspace D) finrank_tracelessMatrixSubspace)
    L).2 h
  exact ⟨K, hK⟩

/-- **Wolf Theorem 7.1, Equation (7.23).** Let `b` be any basis of the traceless matrices. A
linear map generates a semigroup of quantum channels if and only if it has a Kossakowski
representation in the basis `b` with a positive semidefinite Kossakowski matrix. -/
theorem gksl_iff_basis_kossakowskiForm
    (b : Module.Basis (Fin (D ^ 2 - 1)) ℂ (tracelessMatrixSubspace D))
    (L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) :
    IsGKSLGenerator L ↔
      ∃ K : TracelessBasisKossakowskiForm D, K.F = b ∧ L = K.toLinearMap := by
  rw [gksl_iff_lindbladForm, exists_basis_kossakowskiForm_iff_lindbladForm b]

/-- A linear map generates a semigroup of quantum channels if and only if it has a Kossakowski
representation in some basis of the traceless matrices with a positive semidefinite Kossakowski
matrix. For a prescribed basis see `gksl_iff_basis_kossakowskiForm`. -/
theorem gksl_iff_tracelessBasisKossakowskiForm
    (L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) :
    IsGKSLGenerator L ↔
      ∃ K : TracelessBasisKossakowskiForm D, L = K.toLinearMap := by
  rw [gksl_iff_lindbladForm, tracelessBasisKossakowski_iff_lindbladForm]

end KossakowskiForms

end -- noncomputable section
