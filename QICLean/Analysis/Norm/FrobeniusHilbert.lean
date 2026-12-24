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

Moved from TNLean, `TNLean/MPS/ParentHamiltonian/ProjectorDefect/WeightedVirtualHilbert.lean`,
`TNLean/MPS/Symmetry/ContinuousFamily/NearbyInjectiveAdjointActions.lean` at commit `021ba0bd19`
(Apache-2.0). `Matrix.frobeniusEquivEuclidean_single` was moved from TNLean,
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

section

open scoped Matrix Matrix.Norms.Frobenius

open Filter Topology

namespace Matrix

/-- Bond conjugation acting on the Euclidean space of matrix entries. -/
noncomputable def conjugationEuclideanCLM {D : ℕ} (V : Matrix (Fin D) (Fin D) ℂ) :
    EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D × Fin D) :=
  (frobeniusEuclideanMap ((LinearMap.mulRight ℂ Vᴴ).comp
    (LinearMap.mulLeft ℂ V))).toContinuousLinearMap

/-- Euclidean bond conjugation agrees with ordinary matrix conjugation. -/
theorem conjugationEuclideanCLM_apply {D : ℕ}
    (V X : Matrix (Fin D) (Fin D) ℂ) :
    conjugationEuclideanCLM V (frobeniusEquivEuclidean (Fin D) (Fin D) X) =
      frobeniusEquivEuclidean (Fin D) (Fin D) (V * X * Vᴴ) := by
  simp only [conjugationEuclideanCLM, LinearMap.coe_toContinuousLinearMap',
    frobeniusEuclideanMap_apply, LinearMap.comp_apply,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply]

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

private theorem frobenius_norm_eq_sqrt_sum_sq
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    ‖frobeniusEquivEuclidean m n A‖ = √(∑ i, ∑ j, ‖A i j‖ ^ (2 : ℕ)) := by
  rw [(frobeniusEquivEuclidean m n).norm_map, ← Real.sqrt_sq (norm_nonneg A),
    ← frobeniusNormSq, frobeniusNormSq_eq_sum_norm_sq]

private theorem frobenius_norm_inv_sqrt_sq
    {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    ‖frobeniusEquivEuclidean n n (CFC.sqrt ρ)⁻¹‖ ^ (2 : ℕ) = (Matrix.trace ρ⁻¹).re := by
  rw [(frobeniusEquivEuclidean n n).norm_map,
    ← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
    Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_cfc_sqrt,
    ← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg]

private theorem norm_trace_conjTranspose_mul_le_frobenius
    {m n : Type*} [Fintype m] [Fintype n] (P Q : Matrix m n ℂ) :
    ‖Matrix.trace (Pᴴ * Q)‖ ≤
      ‖frobeniusEquivEuclidean m n P‖ * ‖frobeniusEquivEuclidean m n Q‖ := by
  rw [← inner_frobeniusEquivEuclidean]
  exact norm_inner_le_norm _ _

private theorem frobeniusEquiv_norm_transpose
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    ‖frobeniusEquivEuclidean n m Aᵀ‖ = ‖frobeniusEquivEuclidean m n A‖ := by
  rw [(frobeniusEquivEuclidean n m).norm_map, (frobeniusEquivEuclidean m n).norm_map,
    frobenius_norm_transpose]

private noncomputable def weightedRightMulEquiv
    {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    Matrix n n ℂ ≃ₗ[ℂ] Matrix n n ℂ where
  toFun X := X * CFC.sqrt ρ
  invFun X := X * (CFC.sqrt ρ)⁻¹
  map_add' X Y := Matrix.add_mul X Y (CFC.sqrt ρ)
  map_smul' c X := by rw [Matrix.smul_mul]; rfl
  left_inv X := by
    change (X * CFC.sqrt ρ) * (CFC.sqrt ρ)⁻¹ = X
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hρ.isUnit_det_cfc_sqrt, Matrix.mul_one]
  right_inv X := by
    change (X * (CFC.sqrt ρ)⁻¹) * CFC.sqrt ρ = X
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hρ.isUnit_det_cfc_sqrt, Matrix.mul_one]

private def twoSidedTraceLeftFactor
    {D : ℕ} (P E : Matrix (Fin D) (Fin D) ℂ) (a d : Fin D) :
    Matrix (Fin D) (Fin D) ℂ :=
  fun i j ↦ P i a * E d j

private def twoSidedTraceRightFactor
    {D : ℕ} (P A : Matrix (Fin D) (Fin D) ℂ) (a d : Fin D) :
    Matrix (Fin D) (Fin D) ℂ :=
  fun i j ↦ A i a * star (P j d)

private theorem twoSided_apply_single_factorization
    {D : ℕ} (P A E : Matrix (Fin D) (Fin D) ℂ) (b c : Fin D) :
    (P * Aᴴ) * (Matrix.single b c 1 * (P * E)) =
      ∑ a, ∑ d, (star (A b a) * P c d) •
        twoSidedTraceLeftFactor P E a d := by
  classical
  ext i j
  have hcoord :
      (∑ d, (∑ a, P i a * star (A b a)) * (P c d * E d j)) =
        ∑ a, ∑ d, (star (A b a) * P c d) * (P i a * E d j) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    congr with a
    congr with d
    ring
  simpa [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ite_and, Finset.mul_sum,
    twoSidedTraceLeftFactor] using hcoord

private noncomputable def columnL2Norm
    {m n : Type*} [Fintype m] (A : Matrix m n ℂ) (j : n) : ℝ :=
  √(∑ i, ‖A i j‖ ^ (2 : ℕ))

private noncomputable def rowL2Norm
    {m n : Type*} [Fintype n] (A : Matrix m n ℂ) (i : m) : ℝ :=
  √(∑ j, ‖A i j‖ ^ (2 : ℕ))

private theorem frobenius_twoSidedTraceLeftFactor
    {D : ℕ} (P E : Matrix (Fin D) (Fin D) ℂ) (a d : Fin D) :
    ‖frobeniusEquivEuclidean (Fin D) (Fin D) (twoSidedTraceLeftFactor P E a d)‖ =
      columnL2Norm P a * rowL2Norm E d := by
  have hP : 0 ≤ ∑ i, ‖P i a‖ ^ (2 : ℕ) :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [frobenius_norm_eq_sqrt_sum_sq, columnL2Norm, rowL2Norm]
  have hmass :
      (∑ i, ∑ j, ‖twoSidedTraceLeftFactor P E a d i j‖ ^ (2 : ℕ)) =
        (∑ i, ‖P i a‖ ^ (2 : ℕ)) * ∑ j, ‖E d j‖ ^ (2 : ℕ) := by
    simp only [twoSidedTraceLeftFactor, norm_mul, mul_pow]
    simp_rw [← Finset.mul_sum]
    simp only [Finset.sum_mul]
  rw [hmass, Real.sqrt_mul hP]

private theorem frobenius_twoSidedTraceRightFactor
    {D : ℕ} (P A : Matrix (Fin D) (Fin D) ℂ) (a d : Fin D) :
    ‖frobeniusEquivEuclidean (Fin D) (Fin D) (twoSidedTraceRightFactor P A a d)‖ =
      columnL2Norm A a * columnL2Norm P d := by
  have hA : 0 ≤ ∑ i, ‖A i a‖ ^ (2 : ℕ) :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [frobenius_norm_eq_sqrt_sum_sq, columnL2Norm, columnL2Norm]
  have hmass :
      (∑ i, ∑ j, ‖twoSidedTraceRightFactor P A a d i j‖ ^ (2 : ℕ)) =
        (∑ i, ‖A i a‖ ^ (2 : ℕ)) * ∑ j, ‖P j d‖ ^ (2 : ℕ) := by
    simp only [twoSidedTraceRightFactor, norm_mul, norm_star, mul_pow]
    simp_rw [← Finset.mul_sum]
    simp only [Finset.sum_mul]
  rw [hmass, Real.sqrt_mul hA]

private theorem sum_mul_le_sqrt_sum_sq_mul_sqrt_sum_sq
    {ι : Type*} [Fintype ι] (f g : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∑ i, f i * g i ≤ √(∑ i, f i ^ (2 : ℕ)) * √(∑ i, g i ^ (2 : ℕ)) := by
  let S := ∑ i, f i * g i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hf i) (hg i)
  have hf2 : 0 ≤ ∑ i, f i ^ (2 : ℕ) :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg2 : 0 ≤ ∑ i, g i ^ (2 : ℕ) :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [← sq_le_sq₀ hS
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), mul_pow,
    Real.sq_sqrt hf2, Real.sq_sqrt hg2]
  simpa only [S, Finset.mem_univ, ↓reduceIte] using h

private theorem sum_columnL2Norm_mul_columnL2Norm_le
    {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    ∑ j, columnL2Norm A j * columnL2Norm B j ≤
      ‖frobeniusEquivEuclidean m n A‖ * ‖frobeniusEquivEuclidean m n B‖ := by
  have h := sum_mul_le_sqrt_sum_sq_mul_sqrt_sum_sq
    (fun j ↦ columnL2Norm A j) (fun j ↦ columnL2Norm B j)
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
  have hA : ∀ j, 0 ≤ ∑ i, ‖A i j‖ ^ (2 : ℕ) := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : ∀ j, 0 ≤ ∑ i, ‖B i j‖ ^ (2 : ℕ) := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hAsq : ∑ j, columnL2Norm A j ^ (2 : ℕ) =
      ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℕ) := by
    calc
      (∑ j, columnL2Norm A j ^ (2 : ℕ)) =
          ∑ j, ∑ i, ‖A i j‖ ^ (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        exact Real.sq_sqrt (hA j)
      _ = ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℕ) := Finset.sum_comm
  have hBsq : ∑ j, columnL2Norm B j ^ (2 : ℕ) =
      ∑ i, ∑ j, ‖B i j‖ ^ (2 : ℕ) := by
    calc
      (∑ j, columnL2Norm B j ^ (2 : ℕ)) =
          ∑ j, ∑ i, ‖B i j‖ ^ (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        exact Real.sq_sqrt (hB j)
      _ = ∑ i, ∑ j, ‖B i j‖ ^ (2 : ℕ) := Finset.sum_comm
  rw [hAsq, hBsq, ← frobenius_norm_eq_sqrt_sum_sq, ← frobenius_norm_eq_sqrt_sum_sq] at h
  exact h

private theorem sum_rowL2Norm_mul_columnL2Norm_le
    {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    ∑ i, rowL2Norm A i * columnL2Norm B i ≤
      ‖frobeniusEquivEuclidean n n A‖ * ‖frobeniusEquivEuclidean n n B‖ := by
  rw [← frobeniusEquiv_norm_transpose A]
  simpa only [rowL2Norm, columnL2Norm, Matrix.transpose_apply] using
    sum_columnL2Norm_mul_columnL2Norm_le Aᵀ B

private theorem trace_comp_twoSided_factorization
    {D : ℕ} (F : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (P A E : Matrix (Fin D) (Fin D) ℂ) :
    LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
        (F.comp ((LinearMap.mulLeft ℂ (P * Aᴴ)).comp
          (LinearMap.mulRight ℂ (P * E)))) =
      ∑ a, ∑ d, Matrix.trace
        ((twoSidedTraceRightFactor P A a d)ᴴ *
          F (twoSidedTraceLeftFactor P E a d)) := by
  classical
  rw [linearMap_trace_eq_sum_apply_single]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  simp_rw [twoSided_apply_single_factorization, map_sum, map_smul,
    Matrix.sum_apply, Matrix.smul_apply]
  simp only [smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, twoSidedTraceRightFactor, star_mul, star_star]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

private theorem weightedRightMulEquiv_conj_twoSidedMul
    {D : ℕ} (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (B C : Matrix (Fin D) (Fin D) ℂ) :
    let s := CFC.sqrt ρ
    let P := s⁻¹
    let A := B * s
    let E := C * s
    (weightedRightMulEquiv ρ hρ).conj
        ((LinearMap.mulLeft ℂ Bᴴ).comp (LinearMap.mulRight ℂ C)) =
      (LinearMap.mulLeft ℂ (P * Aᴴ)).comp (LinearMap.mulRight ℂ (P * E)) := by
  dsimp only
  apply LinearMap.ext
  intro X
  change (Bᴴ * (X * (CFC.sqrt ρ)⁻¹ * C)) * CFC.sqrt ρ =
    ((CFC.sqrt ρ)⁻¹ * (B * CFC.sqrt ρ)ᴴ) *
      (X * ((CFC.sqrt ρ)⁻¹ * (C * CFC.sqrt ρ)))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_cfc_sqrt,
    ← Matrix.mul_assoc (CFC.sqrt ρ)⁻¹ (CFC.sqrt ρ) Bᴴ,
    Matrix.nonsing_inv_mul _ hρ.isUnit_det_cfc_sqrt, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

private theorem norm_trace_comp_twoSided_le
    {D : ℕ} (F : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (P A E : Matrix (Fin D) (Fin D) ℂ) (K : ℝ)
    (hK : 0 ≤ K)
    (hF : ∀ X, ‖frobeniusEquivEuclidean (Fin D) (Fin D) (F X)‖ ≤
      K * ‖frobeniusEquivEuclidean (Fin D) (Fin D) X‖) :
    ‖LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
        (F.comp ((LinearMap.mulLeft ℂ (P * Aᴴ)).comp
          (LinearMap.mulRight ℂ (P * E))))‖ ≤
      K * (‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖ *
            ‖frobeniusEquivEuclidean (Fin D) (Fin D) A‖) *
        (‖frobeniusEquivEuclidean (Fin D) (Fin D) E‖ *
          ‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖) := by
  rw [trace_comp_twoSided_factorization]
  calc
    ‖∑ a, ∑ d, Matrix.trace
        ((twoSidedTraceRightFactor P A a d)ᴴ *
          F (twoSidedTraceLeftFactor P E a d))‖ ≤
        ∑ a, ∑ d, ‖Matrix.trace
          ((twoSidedTraceRightFactor P A a d)ᴴ *
            F (twoSidedTraceLeftFactor P E a d))‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ a, ∑ d, K *
        (columnL2Norm P a * columnL2Norm A a) *
          (rowL2Norm E d * columnL2Norm P d) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro d _
      calc
        ‖Matrix.trace ((twoSidedTraceRightFactor P A a d)ᴴ *
            F (twoSidedTraceLeftFactor P E a d))‖ ≤
            ‖frobeniusEquivEuclidean (Fin D) (Fin D)
                (twoSidedTraceRightFactor P A a d)‖ *
              ‖frobeniusEquivEuclidean (Fin D) (Fin D)
                (F (twoSidedTraceLeftFactor P E a d))‖ :=
          norm_trace_conjTranspose_mul_le_frobenius _ _
        _ ≤ ‖frobeniusEquivEuclidean (Fin D) (Fin D)
              (twoSidedTraceRightFactor P A a d)‖ *
            (K * ‖frobeniusEquivEuclidean (Fin D) (Fin D)
              (twoSidedTraceLeftFactor P E a d)‖) :=
          mul_le_mul_of_nonneg_left (hF _) (norm_nonneg _)
        _ = K * (columnL2Norm P a * columnL2Norm A a) *
            (rowL2Norm E d * columnL2Norm P d) := by
          rw [frobenius_twoSidedTraceRightFactor,
            frobenius_twoSidedTraceLeftFactor]
          ring
    _ = K * (∑ a, columnL2Norm P a * columnL2Norm A a) *
        ∑ d, rowL2Norm E d * columnL2Norm P d := by
      symm
      calc
        K * (∑ a, columnL2Norm P a * columnL2Norm A a) *
            (∑ d, rowL2Norm E d * columnL2Norm P d) =
            (∑ a, columnL2Norm P a * columnL2Norm A a) *
              (K * ∑ d, rowL2Norm E d * columnL2Norm P d) := by ring
        _ = ∑ a, (columnL2Norm P a * columnL2Norm A a) *
              (K * ∑ d, rowL2Norm E d * columnL2Norm P d) :=
          Finset.sum_mul _ _ _
        _ = ∑ a, ∑ d, K *
            (columnL2Norm P a * columnL2Norm A a) *
              (rowL2Norm E d * columnL2Norm P d) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          ring
    _ ≤ K * (‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖ *
          ‖frobeniusEquivEuclidean (Fin D) (Fin D) A‖) *
        (‖frobeniusEquivEuclidean (Fin D) (Fin D) E‖ *
          ‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖) := by
      have hleft := sum_columnL2Norm_mul_columnL2Norm_le P A
      have hright := sum_rowL2Norm_mul_columnL2Norm_le E P
      have hright_nonneg : 0 ≤ ∑ d, rowL2Norm E d * columnL2Norm P d :=
        Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      calc
        K * (∑ a, columnL2Norm P a * columnL2Norm A a) *
            (∑ d, rowL2Norm E d * columnL2Norm P d) ≤
            K * (‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖ *
              ‖frobeniusEquivEuclidean (Fin D) (Fin D) A‖) *
              (∑ d, rowL2Norm E d * columnL2Norm P d) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hleft hK) hright_nonneg
        _ ≤ K * (‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖ *
              ‖frobeniusEquivEuclidean (Fin D) (Fin D) A‖) *
            (‖frobeniusEquivEuclidean (Fin D) (Fin D) E‖ *
              ‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖) :=
          mul_le_mul_of_nonneg_left hright
            (mul_nonneg hK (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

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
  let s := CFC.sqrt ρ
  let P := s⁻¹
  let A := B * s
  let E := C * s
  let e := weightedRightMulEquiv ρ hρ
  let G := e.conj F
  let K := ‖Φ F‖
  have hK : 0 ≤ K := norm_nonneg _
  have hnorm_eq : ∀ X : Matrix (Fin D) (Fin D) ℂ,
      ‖frobeniusEquivEuclidean (Fin D) (Fin D) (X * s)‖ = ‖X‖ :=
    fun X ↦ (rhoWeightedEquivEuclidean ρ hρ).norm_map X
  have hG : ∀ X, ‖frobeniusEquivEuclidean (Fin D) (Fin D) (G X)‖ ≤
      K * ‖frobeniusEquivEuclidean (Fin D) (Fin D) X‖ := by
    intro X
    have hop := (Φ F).le_opNorm (e.symm X)
    have hinv : (e.symm X) * s = X := by
      change (X * s⁻¹) * s = X
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hρ.isUnit_det_cfc_sqrt,
        Matrix.mul_one]
    calc
      ‖frobeniusEquivEuclidean (Fin D) (Fin D) (G X)‖ = ‖F (e.symm X)‖ :=
        hnorm_eq (F (e.symm X))
      _ ≤ K * ‖e.symm X‖ := hop
      _ = K * ‖frobeniusEquivEuclidean (Fin D) (Fin D) X‖ := by
        rw [← hnorm_eq (e.symm X), hinv]
  have htrace :
      LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
          (F.comp ((LinearMap.mulLeft ℂ Bᴴ).comp (LinearMap.mulRight ℂ C))) =
        LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
          (G.comp ((LinearMap.mulLeft ℂ (P * Aᴴ)).comp
            (LinearMap.mulRight ℂ (P * E)))) := by
    rw [← weightedRightMulEquiv_conj_twoSidedMul ρ hρ B C]
    have hcomp :
        G.comp (e.conj ((LinearMap.mulLeft ℂ Bᴴ).comp
          (LinearMap.mulRight ℂ C))) =
          e.conj (F.comp ((LinearMap.mulLeft ℂ Bᴴ).comp
            (LinearMap.mulRight ℂ C))) := by
      apply LinearMap.ext
      intro X
      change e (F (e.symm (e (((LinearMap.mulLeft ℂ Bᴴ).comp
        (LinearMap.mulRight ℂ C)) (e.symm X))))) =
          e (F (((LinearMap.mulLeft ℂ Bᴴ).comp
            (LinearMap.mulRight ℂ C)) (e.symm X)))
      rw [e.symm_apply_apply]
    rw [hcomp, LinearMap.trace_conj']
  rw [htrace]
  have hbound := norm_trace_comp_twoSided_le G P A E K hK hG
  calc
    ‖LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
        (G.comp ((LinearMap.mulLeft ℂ (P * Aᴴ)).comp
          (LinearMap.mulRight ℂ (P * E))))‖ ≤
        K * (‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖ *
              ‖frobeniusEquivEuclidean (Fin D) (Fin D) A‖) *
          (‖frobeniusEquivEuclidean (Fin D) (Fin D) E‖ *
            ‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖) := hbound
    _ = (Matrix.trace ρ⁻¹).re * K * ‖B‖ * ‖C‖ := by
      have hA : ‖frobeniusEquivEuclidean (Fin D) (Fin D) A‖ = ‖B‖ := hnorm_eq B
      have hE : ‖frobeniusEquivEuclidean (Fin D) (Fin D) E‖ = ‖C‖ := hnorm_eq C
      have hP : ‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖ ^ (2 : ℕ) =
          (Matrix.trace ρ⁻¹).re := frobenius_norm_inv_sqrt_sq ρ hρ
      rw [hA, hE]
      calc
        K * (‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖ * ‖B‖) *
            (‖C‖ * ‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖) =
            K * ‖B‖ * ‖C‖ *
              ‖frobeniusEquivEuclidean (Fin D) (Fin D) P‖ ^ (2 : ℕ) := by ring
        _ = K * ‖B‖ * ‖C‖ * (Matrix.trace ρ⁻¹).re := by rw [hP]
        _ = (Matrix.trace ρ⁻¹).re * K * ‖B‖ * ‖C‖ := by ring

end Matrix

end WeightedSupertrace
