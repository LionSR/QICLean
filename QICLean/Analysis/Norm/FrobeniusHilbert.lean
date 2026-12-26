/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.Matrix.Order
public import QICLean.Init.EmptyIndex
public import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Algebra.Matrix.MatrixTracePairing

/-!
# The Frobenius matrix space as a Hilbert space

This file develops the squared Frobenius norm of a finite complex matrix,
identifies the matrix space with the Euclidean space of its entries, constructs
the `ρ`-weighted Hilbert--Schmidt structure, and establishes the weighted
superoperator trace bound. The identification permits finite-dimensional
Hilbert-space results to be applied to matrix superoperators without introducing
a second norm on matrices.

## Main declarations

* `Matrix.frobeniusNormSq`: the squared Frobenius norm.
* `Matrix.frobeniusEquivEuclidean`: vectorization as a complex linear
  isometric equivalence.
* `Matrix.frobeniusEuclideanMap`: transport of a matrix superoperator through
  this equivalence.
* `Matrix.frobeniusEuclideanLinearEquiv`: transport of a linear equivalence
  between matrix spaces.
* `Matrix.frobeniusEuclideanMap_comp`: Frobenius transport preserves
  composition.
* `Matrix.hilbertSchmidtOperatorNorm`: the induced Hilbert--Schmidt operator
  norm of a matrix superoperator.
* `Matrix.frobenius_norm_apply_le_hilbertSchmidtOperatorNorm`: its defining
  application bound.
* `Matrix.norm_trace_comp_two_sided_mul_le_weighted`: bounds the operator trace
  of `F.comp (X ↦ Bᴴ * X * C)` by the weighted operator norm of `F` and the
  weighted norms of `B` and `C`.

Moved from TNLean, `TNLean/MPS/ParentHamiltonian/ProjectorDefect/WeightedVirtualHilbert.lean`
at commit `021ba0bd19` (Apache-2.0). `Matrix.frobeniusEquivEuclidean_single` was moved from TNLean,
`TNLean/MPS/ParentHamiltonian/BoundaryMap/GroundSpaceGram.lean` at commit `fd7e3b7d7c` (Apache-2.0),
and generalized from `Fin D` to arbitrary finite index types.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-! ### Frobenius norm squared -/

/-- The squared Frobenius norm of a finite complex matrix. -/
noncomputable def frobeniusNormSq (A : Matrix m n ℂ) : ℝ :=
  ‖A‖ ^ 2

theorem frobeniusNormSq_nonneg (A : Matrix m n ℂ) : 0 ≤ frobeniusNormSq A :=
  sq_nonneg _

theorem frobeniusNormSq_neg (A : Matrix m n ℂ) : frobeniusNormSq (-A) = frobeniusNormSq A := by
  simp [frobeniusNormSq]

theorem frobeniusNormSq_eq_sum_norm_sq (A : Matrix m n ℂ) :
    frobeniusNormSq A = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 :=
  frobenius_norm_sq_eq_sum A

theorem frobeniusNormSq_eq_re_trace_mul_conjTranspose (A : Matrix m n ℂ) :
    frobeniusNormSq A = (A * Aᴴ).trace.re := by
  rw [frobeniusNormSq_eq_sum_norm_sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Hilbert--Schmidt squares are invariant under a unitary change of the
rectangular codomain coordinates. -/
theorem frobeniusNormSq_unitary_mul [DecidableEq m]
    (U : Matrix m m ℂ) (A : Matrix m n ℂ) (hU : U ∈ unitaryGroup m ℂ) :
    frobeniusNormSq (U * A) = frobeniusNormSq A := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  rw [frobeniusNormSq_eq_re_trace_mul_conjTranspose, frobeniusNormSq_eq_re_trace_mul_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm U,
    Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one]

/-- Hilbert--Schmidt squares are invariant under a unitary change of the
rectangular domain coordinates. -/
theorem frobeniusNormSq_mul_unitary [DecidableEq n]
    (A : Matrix m n ℂ) (U : Matrix n n ℂ) (hU : U ∈ unitaryGroup n ℂ) :
    frobeniusNormSq (A * U) = frobeniusNormSq A := by
  have hUU : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  rw [frobeniusNormSq_eq_re_trace_mul_conjTranspose, frobeniusNormSq_eq_re_trace_mul_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul]

/-! ### Euclidean-space identification -/

/-- Column vectorization is a linear isometry from matrices with the
Frobenius norm to the Euclidean space of their entries. -/
noncomputable def frobeniusEquivEuclidean
    (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (n × m) where
  toFun A := WithLp.toLp 2 A.vec
  invFun x := of fun i j ↦ WithLp.ofLp x (j, i)
  map_add' A B := by
    apply PiLp.ext
    intro ji
    simp
  map_smul' c A := by
    apply PiLp.ext
    intro ji
    simp
  left_inv A := by
    ext i j
    simp
  right_inv x := by
    apply PiLp.ext
    intro ji
    simp
  norm_map' A := by
    change ‖WithLp.toLp 2 A.vec‖ = ‖A‖
    rw [Matrix.frobenius_norm_def, PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
    congr 2
    have hvec : WithLp.ofLp (WithLp.toLp 2 A.vec) = A.vec := rfl
    rw [hvec]
    simp only [Matrix.vec]
    calc
      ∑ x : n × m, ‖A x.snd x.fst‖ ^ 2 =
          ∑ j : n, ∑ i : m, ‖A i j‖ ^ 2 := by
        simpa only [Finset.univ_product_univ] using
          (Finset.sum_product'
            (s := (Finset.univ : Finset n)) (t := (Finset.univ : Finset m))
            (f := fun j i ↦ ‖A i j‖ ^ 2))
      _ = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := Finset.sum_comm
    simp only [Real.rpow_two, pow_two]

@[simp]
theorem frobeniusEquivEuclidean_apply
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusEquivEuclidean m n A = WithLp.toLp 2 A.vec :=
  rfl

@[simp]
theorem frobeniusEquivEuclidean_symm_apply
    {m n : Type*} [Fintype m] [Fintype n]
    (x : EuclideanSpace ℂ (n × m)) (i : m) (j : n) :
    (frobeniusEquivEuclidean m n).symm x i j = WithLp.ofLp x (j, i) :=
  rfl

/-- The Frobenius identification sends the matrix unit `Matrix.single a b 1` to the basis vector
at `(b, a)`. -/
theorem frobeniusEquivEuclidean_single
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (a : m) (b : n) :
    frobeniusEquivEuclidean m n (Matrix.single a b 1) = EuclideanSpace.single (b, a) (1 : ℂ) := by
  apply PiLp.ext
  rintro ⟨j, i⟩
  simp [frobeniusEquivEuclidean_apply, EuclideanSpace.single]

/-- On a complex Euclidean space the real inner product is the real part of the complex one.
Mathlib's `real_inner_eq_re_inner` is stated for the real structure obtained by restricting
scalars, not for the product structure that `EuclideanSpace ℂ ι` carries over `ℝ`. -/
theorem _root_.EuclideanSpace.real_inner_eq_re_inner {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℂ ι) : inner ℝ x y = (inner ℂ x y).re := by
  simp [PiLp.inner_apply, RCLike.inner_apply, Complex.inner]

/-- Under vectorization, the Euclidean inner product is the
Hilbert--Schmidt trace pairing. -/
theorem inner_frobeniusEquivEuclidean
    {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    inner ℂ (frobeniusEquivEuclidean m n A)
      (frobeniusEquivEuclidean m n B) = Matrix.trace (Aᴴ * B) := by
  rw [frobeniusEquivEuclidean_apply, frobeniusEquivEuclidean_apply,
    EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  exact Matrix.star_vec_dotProduct_vec A B

/-- Transport a linear map between matrix spaces to the corresponding
Euclidean spaces of entries. -/
noncomputable def frobeniusEuclideanMap
    {α β : Type*} [Fintype α] [Fintype β]
    (E : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    EuclideanSpace ℂ (α × α) →ₗ[ℂ] EuclideanSpace ℂ (β × β) :=
  (frobeniusEquivEuclidean β β).toLinearEquiv.toLinearMap.comp
    (E.comp (frobeniusEquivEuclidean α α).symm.toLinearEquiv.toLinearMap)

@[simp]
theorem frobeniusEuclideanMap_apply
    {α β : Type*} [Fintype α] [Fintype β]
    (E : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (X : Matrix α α ℂ) :
    frobeniusEuclideanMap E (frobeniusEquivEuclidean α α X) =
      frobeniusEquivEuclidean β β (E X) := by
  change frobeniusEquivEuclidean β β
      (E ((frobeniusEquivEuclidean α α).symm
        (frobeniusEquivEuclidean α α X))) =
    frobeniusEquivEuclidean β β (E X)
  rw [(frobeniusEquivEuclidean α α).symm_apply_apply]

/-! ### Hilbert--Schmidt operator norm -/

/-- The Hilbert--Schmidt `2 → 2` operator norm of a matrix superoperator,
transported through column vectorization. -/
noncomputable def hilbertSchmidtOperatorNorm
    {α β : Type*} [Fintype α] [Fintype β]
    (S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (frobeniusEuclideanMap S)‖

/-- The defining application bound for the Hilbert--Schmidt `2 → 2`
operator norm. -/
theorem frobenius_norm_apply_le_hilbertSchmidtOperatorNorm
    {α β : Type*} [Fintype α] [Fintype β]
    (S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (X : Matrix α α ℂ) :
    ‖S X‖ ≤ hilbertSchmidtOperatorNorm S * ‖X‖ := by
  have h := (LinearMap.toContinuousLinearMap (frobeniusEuclideanMap S)).le_opNorm
    (frobeniusEquivEuclidean α α X)
  simpa only [hilbertSchmidtOperatorNorm, frobeniusEuclideanMap_apply,
    LinearMap.coe_toContinuousLinearMap', LinearIsometryEquiv.norm_map] using h

/-- Transport a linear equivalence between finite matrix spaces through
Frobenius vectorization. -/
noncomputable def frobeniusEuclideanLinearEquiv
    {α β : Type*} [Fintype α] [Fintype β]
    (E : Matrix α α ℂ ≃ₗ[ℂ] Matrix β β ℂ) :
    EuclideanSpace ℂ (α × α) ≃ₗ[ℂ] EuclideanSpace ℂ (β × β) :=
  (frobeniusEquivEuclidean α α).toLinearEquiv.symm.trans
    (E.trans (frobeniusEquivEuclidean β β).toLinearEquiv)

/-- Frobenius transport of a linear equivalence agrees with its action on a
vectorized matrix. -/
@[simp]
theorem frobeniusEuclideanLinearEquiv_apply
    {α β : Type*} [Fintype α] [Fintype β]
    (E : Matrix α α ℂ ≃ₗ[ℂ] Matrix β β ℂ) (X : Matrix α α ℂ) :
    frobeniusEuclideanLinearEquiv E (frobeniusEquivEuclidean α α X) =
      frobeniusEquivEuclidean β β (E X) := by
  change frobeniusEquivEuclidean β β
      (E ((frobeniusEquivEuclidean α α).symm
        (frobeniusEquivEuclidean α α X))) =
    frobeniusEquivEuclidean β β (E X)
  rw [(frobeniusEquivEuclidean α α).symm_apply_apply]

/-- Frobenius transport preserves composition of linear maps between matrix
spaces. -/
@[simp]
theorem frobeniusEuclideanMap_comp
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (E : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (F : Matrix β β ℂ →ₗ[ℂ] Matrix γ γ ℂ) :
    frobeniusEuclideanMap (F.comp E) =
      (frobeniusEuclideanMap F).comp (frobeniusEuclideanMap E) := by
  apply LinearMap.ext
  intro x
  obtain ⟨X, rfl⟩ := (frobeniusEquivEuclidean α α).surjective x
  change frobeniusEuclideanMap (F.comp E)
      (frobeniusEquivEuclidean α α X) =
    frobeniusEuclideanMap F
      (frobeniusEuclideanMap E (frobeniusEquivEuclidean α α X))
  rw [frobeniusEuclideanMap_apply, frobeniusEuclideanMap_apply,
    frobeniusEuclideanMap_apply, LinearMap.comp_apply]

/-- For a matrix endomorphism, Frobenius transport is conjugation by the
vectorization equivalence. -/
theorem frobeniusEuclideanMap_eq_conj
    {α : Type*} [Fintype α]
    (E : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) :
    frobeniusEuclideanMap E =
      (frobeniusEquivEuclidean α α).toLinearEquiv.conj E := by
  rfl

/-- Frobenius transport carries conjugation by a matrix-space equivalence to
conjugation by the transported Euclidean-space equivalence. -/
theorem frobeniusEuclideanMap_conj
    {α β : Type*} [Fintype α] [Fintype β]
    (S : Matrix α α ℂ ≃ₗ[ℂ] Matrix β β ℂ)
    (E : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) :
    frobeniusEuclideanMap (S.conj E) =
      (frobeniusEuclideanLinearEquiv S).conj (frobeniusEuclideanMap E) := by
  rfl

end Matrix

section

open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.Frobenius

macro "weighted_matrix_instances " m:term:max ppSpace ρ:term:max ppSpace hρ:term:max " in" ppLine
    body:term : term =>
  `(letI : NormedAddCommGroup _ := Matrix.toMatrixNormedAddCommGroup $m $ρ $hρ
    letI : SeminormedAddCommGroup _ :=
      (Matrix.toMatrixNormedAddCommGroup $m $ρ $hρ).toSeminormedAddCommGroup
    letI : InnerProductSpace ℂ _ := Matrix.toMatrixInnerProductSpace $m $ρ ($hρ).posSemidef
    $body)

macro "weighted_matrix_instances " m:term:max ppSpace ρ:term:max ppSpace hρ:term:max : tactic =>
  `(tactic|
    (let : NormedAddCommGroup _ := Matrix.toMatrixNormedAddCommGroup $m $ρ $hρ
     let : SeminormedAddCommGroup _ :=
       (Matrix.toMatrixNormedAddCommGroup $m $ρ $hρ).toSeminormedAddCommGroup
     let : InnerProductSpace ℂ _ := Matrix.toMatrixInnerProductSpace $m $ρ ($hρ).posSemidef))

macro "weighted_matrix_norm_instances "
    m:term:max ppSpace ρ:term:max ppSpace hρ:term:max " in" ppLine
    body:term : term =>
  `(weighted_matrix_instances $m $ρ $hρ in
    letI : Norm _ := (Matrix.toMatrixNormedAddCommGroup $m $ρ $hρ).toNorm
    $body)

macro "weighted_matrix_norm_instances "
    m:term:max ppSpace ρ:term:max ppSpace hρ:term:max : tactic =>
  `(tactic|
    (weighted_matrix_instances $m $ρ $hρ
     let : Norm _ := (Matrix.toMatrixNormedAddCommGroup $m $ρ $hρ).toNorm))

namespace Matrix

noncomputable section

/-- Mathlib's weighted matrix inner product agrees, by cyclicity of the trace,
with the convention \(\operatorname{Tr}(\rho X^\dagger Y)\) in FNW 1992, equation (5.6). -/
theorem rhoWeighted_inner {n : Type*} [Fintype n] (ρ : Matrix n n ℂ)
    (hρ : ρ.PosDef) (X Y : Matrix n n ℂ) :
    weighted_matrix_norm_instances n ρ hρ in
    inner ℂ X Y = Matrix.trace (ρ * Xᴴ * Y) := by
  weighted_matrix_norm_instances n ρ hρ
  change Matrix.trace (Y * ρ * Xᴴ) = Matrix.trace (ρ * Xᴴ * Y)
  exact (Matrix.trace_mul_cycle ρ Xᴴ Y).symm

/-- The squared weighted norm is the real part of \(\operatorname{Tr}(\rho X^\dagger X)\). -/
theorem rhoWeighted_norm_sq {n : Type*} [Fintype n] (ρ : Matrix n n ℂ)
    (hρ : ρ.PosDef) (X : Matrix n n ℂ) :
    weighted_matrix_norm_instances n ρ hρ in
    ‖X‖ ^ 2 = (Matrix.trace (ρ * Xᴴ * X)).re := by
  weighted_matrix_norm_instances n ρ hρ
  calc
    ‖X‖ ^ 2 = (inner ℂ X X).re := (inner_self_eq_norm_sq (𝕜 := ℂ) X).symm
    _ = (Matrix.trace (ρ * Xᴴ * X)).re :=
      congrArg Complex.re (rhoWeighted_inner ρ hρ X X)

open scoped Classical in
private theorem inner_rightMul_cfcSqrt
    {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) (hρ : ρ.PosDef)
    (X Y : Matrix n n ℂ) :
    weighted_matrix_norm_instances n ρ hρ in
    inner ℂ (Matrix.frobeniusEquivEuclidean n n (X * CFC.sqrt ρ))
        (Matrix.frobeniusEquivEuclidean n n (Y * CFC.sqrt ρ)) = inner ℂ X Y := by
  weighted_matrix_norm_instances n ρ hρ
  rw [Matrix.inner_frobeniusEquivEuclidean, rhoWeighted_inner ρ hρ]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_cfc_sqrt]
  calc
    Matrix.trace (CFC.sqrt ρ * Xᴴ * (Y * CFC.sqrt ρ)) =
        Matrix.trace (CFC.sqrt ρ * (Xᴴ * Y) * CFC.sqrt ρ) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (CFC.sqrt ρ * CFC.sqrt ρ * (Xᴴ * Y)) :=
      Matrix.trace_mul_cycle (CFC.sqrt ρ) (Xᴴ * Y) (CFC.sqrt ρ)
    _ = Matrix.trace (ρ * Xᴴ * Y) := by
      rw [CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg]
      simp only [Matrix.mul_assoc]

/-- Right multiplication by \(\sqrt{\rho}\), followed by Frobenius vectorization,
is a complex linear isometric equivalence from the \(\rho\)-weighted matrix space
to the Euclidean space of its entries. -/
noncomputable def rhoWeightedEquivEuclidean
    {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    weighted_matrix_norm_instances n ρ hρ in
    Matrix n n ℂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (n × n) := by
  let e := (Matrix.frobeniusEquivEuclidean n n).toLinearEquiv
  weighted_matrix_norm_instances n ρ hρ
  exact {
    toFun X := e (X * CFC.sqrt ρ)
    invFun x := e.symm x * (CFC.sqrt ρ)⁻¹
    map_add' X Y := by
      rw [Matrix.add_mul, map_add]
    map_smul' c X := by
      rw [Matrix.smul_mul, map_smul]
      rfl
    left_inv X := by
      change e.symm (e (X * CFC.sqrt ρ)) * (CFC.sqrt ρ)⁻¹ = X
      rw [e.symm_apply_apply, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hρ.isUnit_det_cfc_sqrt, Matrix.mul_one]
    right_inv x := by
      change e ((e.symm x * (CFC.sqrt ρ)⁻¹) * CFC.sqrt ρ) = x
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hρ.isUnit_det_cfc_sqrt, Matrix.mul_one,
        e.apply_symm_apply]
    norm_map' X := by
      have hsquare : ‖e (X * CFC.sqrt ρ)‖ ^ 2 = ‖X‖ ^ 2 := by
        calc
          ‖e (X * CFC.sqrt ρ)‖ ^ 2 =
              (inner ℂ (e (X * CFC.sqrt ρ)) (e (X * CFC.sqrt ρ))).re :=
            (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
          _ = (inner ℂ X X).re :=
            congrArg Complex.re (inner_rightMul_cfcSqrt ρ hρ X X)
          _ = ‖X‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) X
      change ‖e (X * CFC.sqrt ρ)‖ = ‖X‖
      nlinarith [norm_nonneg (e (X * CFC.sqrt ρ)), norm_nonneg X]
  }

/-- The weighted Euclidean equivalence sends \(X\) to the Frobenius vectorization
of \(X\sqrt{\rho}\). -/
@[simp]
theorem rhoWeightedEquivEuclidean_apply
    {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : ρ.PosDef)
    (X : Matrix n n ℂ) :
    weighted_matrix_norm_instances n ρ hρ in
    rhoWeightedEquivEuclidean ρ hρ X =
      WithLp.toLp 2 (X * CFC.sqrt ρ).vec := by
  weighted_matrix_norm_instances n ρ hρ
  rfl

/-- The inverse weighted Euclidean equivalence applies inverse Frobenius
vectorization and then multiplies on the right by \((\sqrt{\rho})^{-1}\). -/
@[simp]
theorem rhoWeightedEquivEuclidean_symm_apply
    {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : ρ.PosDef)
    (x : EuclideanSpace ℂ (n × n)) :
    weighted_matrix_norm_instances n ρ hρ in
    (rhoWeightedEquivEuclidean ρ hρ).symm x =
      Matrix.of (fun i j => WithLp.ofLp x (j, i)) * (CFC.sqrt ρ)⁻¹ := by
  weighted_matrix_norm_instances n ρ hρ
  rfl

end

end Matrix

end

section WeightedSupertrace

open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Matrix

attribute [local instance 1001]
  ContinuousLinearMap.toNormedAddCommGroup
  ContinuousLinearMap.toNormedSpace
  ContinuousLinearMap.toNormedRing
  ContinuousLinearMap.toNormedAlgebra

noncomputable section

private theorem norm_frobeniusEquivEuclidean {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    ‖frobeniusEquivEuclidean n n X‖ = ‖X‖ :=
  (frobeniusEquivEuclidean n n).norm_map X

private theorem frobenius_norm_inv_sqrt_sq {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) : ‖(CFC.sqrt ρ)⁻¹‖ ^ 2 = (trace ρ⁻¹).re := by
  rw [← trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, conjTranspose_nonsing_inv,
    conjTranspose_cfc_sqrt, ← mul_inv_rev, CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg]

/-- The two-sided multiplier `X ↦ A * X * B` has Hilbert--Schmidt norm `‖A‖ * ‖B‖`. -/
private theorem sum_norm_mul_single_mul_sq {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) :
    ∑ i, ∑ j, ‖A * single i j 1 * B‖ ^ 2 = ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  have h (i j : Fin D) : ‖A * single i j 1 * B‖ ^ 2 =
      (∑ k, ‖A k i‖ ^ 2) * ∑ l, ‖B j l‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum, Finset.sum_mul_sum]
    simp [Matrix.mul_apply, single_apply, mul_pow, ite_and]
  simp only [h, ← Finset.sum_mul_sum, frobenius_norm_sq_eq_sum]
  rw [Finset.sum_comm]

/-- Factor `X ↦ Bᴴ * X * C` as `X ↦ (B * s)ᴴ * X` followed by `X ↦ s⁻¹ * X * C`. By cyclicity the
trace is a sum over matrix units, and the Cauchy--Schwarz inequality leaves the Hilbert--Schmidt
norms of the two multipliers `X ↦ (B * s) * X * s⁻¹` and `X ↦ s⁻¹ * X * (C * s)`. -/
private theorem norm_trace_comp_twoSided_le {D : ℕ}
    {s : Matrix (Fin D) (Fin D) ℂ} (hs : s.IsHermitian) (hdet : IsUnit s.det)
    (F : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ X, ‖F X * s‖ ≤ K * ‖X * s‖) (B C : Matrix (Fin D) (Fin D) ℂ) :
    ‖LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
        (F.comp ((LinearMap.mulLeft ℂ Bᴴ).comp (LinearMap.mulRight ℂ C)))‖ ≤
      ‖s⁻¹‖ ^ 2 * K * ‖B * s‖ * ‖C * s‖ := by
  let M := (LinearMap.mulLeft ℂ s⁻¹).comp (LinearMap.mulRight ℂ C)
  have hfac : (LinearMap.mulLeft ℂ Bᴴ).comp (LinearMap.mulRight ℂ C) =
      M.comp (LinearMap.mulLeft ℂ (B * s)ᴴ) := by
    ext1 X
    simp [M, conjTranspose_mul, hs.eq, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet]
  let a (x : Fin D × Fin D) := ‖(B * s) * single x.1 x.2 1 * s⁻¹‖
  let b (x : Fin D × Fin D) := ‖s⁻¹ * single x.1 x.2 1 * (C * s)‖
  have hterm (i j : Fin D) :
      ‖((B * s)ᴴ * F (M (single i j 1))) i j‖ ≤ K * (a (i, j) * b (i, j)) := by
    have hentry (G Y : Matrix (Fin D) (Fin D) ℂ) :
        (Gᴴ * Y) i j = trace ((G * single i j 1 * s⁻¹)ᴴ * (Y * s)) := by
      rw [conjTranspose_mul, conjTranspose_nonsing_inv, hs.eq, Matrix.mul_assoc, trace_mul_comm,
        Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one,
        conjTranspose_mul, Matrix.mul_assoc]
      simp [trace_single_mul]
    rw [hentry, ← inner_frobeniusEquivEuclidean]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_frobeniusEquivEuclidean, norm_frobeniusEquivEuclidean, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((hF _).trans_eq ?_) (norm_nonneg _)
    simp [M, b, Matrix.mul_assoc]
  have hsum (A B : Matrix (Fin D) (Fin D) ℂ) :
      √(∑ x : Fin D × Fin D, ‖A * single x.1 x.2 1 * B‖ ^ 2) = ‖A‖ * ‖B‖ := by
    rw [Fintype.sum_prod_type, sum_norm_mul_single_mul_sq, ← mul_pow, Real.sqrt_sq (by positivity)]
  rw [hfac, ← LinearMap.comp_assoc, LinearMap.trace_comp_comm', linearMap_trace_eq_sum_apply_single,
    ← Fintype.sum_prod_type']
  calc _ ≤ ∑ x, K * (a x * b x) := norm_sum_le_of_le _ fun x _ ↦ hterm x.1 x.2
    _ ≤ K * ((‖B * s‖ * ‖s⁻¹‖) * (‖s⁻¹‖ * ‖C * s‖)) := by
      rw [← Finset.mul_sum, ← hsum, ← hsum]
      exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hK
    _ = _ := by ring
end

/-- The algebraic trace pairing of a linear map with the two-sided multiplier
`X ↦ Bᴴ * X * C` is bounded by its operator norm for the `ρ`-weighted
Hilbert--Schmidt structure.  The weight loss is exactly
`(Matrix.trace ρ⁻¹).re`; in particular, no dimension-dependent factor occurs. -/
theorem norm_trace_comp_two_sided_mul_le_weighted
    {D : ℕ} (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (F : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (B C : Matrix (Fin D) (Fin D) ℂ) :
    weighted_matrix_norm_instances (Fin D) ρ hρ in
    ‖LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
        (F.comp ((LinearMap.mulLeft ℂ Bᴴ).comp (LinearMap.mulRight ℂ C)))‖ ≤
      (Matrix.trace ρ⁻¹).re *
        ‖(Module.End.toContinuousLinearMap (𝕜 := ℂ)
          (Matrix (Fin D) (Fin D) ℂ)) F‖ * ‖B‖ * ‖C‖ := by
  weighted_matrix_norm_instances (Fin D) ρ hρ
  let Φ := Module.End.toContinuousLinearMap (𝕜 := ℂ)
    (Matrix (Fin D) (Fin D) ℂ)
  -- The weighted norm of `X` is the Frobenius norm of `X * √ρ`.
  have hnorm (X : Matrix (Fin D) (Fin D) ℂ) :=
    (norm_frobeniusEquivEuclidean (X * CFC.sqrt ρ)).symm.trans
      ((rhoWeightedEquivEuclidean ρ hρ).norm_map X)
  have h := norm_trace_comp_twoSided_le (conjTranspose_cfc_sqrt ρ) hρ.isUnit_det_cfc_sqrt F
    (norm_nonneg (Φ F)) (fun X ↦ by rw [hnorm, hnorm]; exact (Φ F).le_opNorm X) B C
  rwa [hnorm, hnorm, frobenius_norm_inv_sqrt_sq ρ hρ] at h

end Matrix

end WeightedSupertrace
