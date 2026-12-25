/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import QICLean.Algebra.Matrix.MinkowskiCanonicalPair
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Minkowski bilinear form, signature `(1, 3)` geometry, and negative-definite eigenbases

This module provides the foundational bilinear-form algebra and spectral helpers used to prove
the four-dimensional real Minkowski canonical-pair theorem in
`QICLean/Algebra/Matrix/MinkowskiCanonicalPairExistence.lean`.

## Main definitions

* `Matrix.minkowskiForm` — Minkowski bilinear form `u ⬝ᵥ (minkowskiMetric *ᵥ v)` on `Fin 4 → ℝ`
* `Matrix.minkowskiOrth` — `M`-orthogonal complement submodule of a finite vector family
* `Matrix.blockDiag211` — `4 × 4` block-diagonal matrix with top-left `2 × 2` block and two scalars
* `Matrix.blockDiag31` — `4 × 4` block-diagonal matrix with top-left `3 × 3` block and one scalar
* `Matrix.MinkowskiCanonicalData` — the four canonical-pair data families in signature `(1, 3)`

## Main results

* `Matrix.minkowskiForm_neg_of_orth_timelike` — nonzero vectors `M`-orthogonal to a timelike
  vector are strictly spacelike
* `Matrix.not_exists_two_dim_nonneg`, `Matrix.not_exists_two_dim_isotropic` — signature `(1, 3)`
  forbids two-dimensional positive-semidefinite or totally isotropic planes
* `Matrix.exists_neg_orthonormal_eigenbasis` — `M`-orthonormal eigenbasis of a Minkowski-selfadjoint
  matrix on any negative-definite invariant subspace
* `Matrix.iSup_maxGenEigenspace_eq_top_of_forall_eigenvalue_im_eq_zero` — real generalized
  eigenspace decomposition when all complex eigenvalues are real
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### Minkowski bilinear form and signature `(1, 3)` geometry -/

/-- The Minkowski bilinear form `uᵀ M v` on `Fin 4 → ℝ`. -/
def minkowskiForm (u v : Fin 4 → ℝ) : ℝ :=
  dotProduct u (minkowskiMetric *ᵥ v)

theorem minkowskiForm_eq (u v : Fin 4 → ℝ) :
    minkowskiForm u v = u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3 := by
  simp only [minkowskiForm, dotProduct, mulVec, minkowskiMetric, diagonal_apply, Fin.sum_univ_four,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  simp only [Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add, one_mul, neg_mul]
  ring

theorem minkowskiForm_symm (u v : Fin 4 → ℝ) : minkowskiForm u v = minkowskiForm v u := by
  rw [minkowskiForm_eq, minkowskiForm_eq]; ring

@[simp]
theorem minkowskiForm_zero_left (v : Fin 4 → ℝ) : minkowskiForm 0 v = 0 := by
  simp [minkowskiForm_eq]

@[simp]
theorem minkowskiForm_zero_right (u : Fin 4 → ℝ) : minkowskiForm u 0 = 0 := by
  simp [minkowskiForm_eq]

theorem minkowskiForm_add_left (u₁ u₂ v : Fin 4 → ℝ) :
    minkowskiForm (u₁ + u₂) v = minkowskiForm u₁ v + minkowskiForm u₂ v := by
  simp only [minkowskiForm_eq, Pi.add_apply]; ring

theorem minkowskiForm_add_right (u v₁ v₂ : Fin 4 → ℝ) :
    minkowskiForm u (v₁ + v₂) = minkowskiForm u v₁ + minkowskiForm u v₂ := by
  simp only [minkowskiForm_eq, Pi.add_apply]; ring

theorem minkowskiForm_sub_left (u₁ u₂ v : Fin 4 → ℝ) :
    minkowskiForm (u₁ - u₂) v = minkowskiForm u₁ v - minkowskiForm u₂ v := by
  simp only [minkowskiForm_eq, Pi.sub_apply]; ring

theorem minkowskiForm_sub_right (u v₁ v₂ : Fin 4 → ℝ) :
    minkowskiForm u (v₁ - v₂) = minkowskiForm u v₁ - minkowskiForm u v₂ := by
  simp only [minkowskiForm_eq, Pi.sub_apply]; ring

theorem minkowskiForm_smul_left (c : ℝ) (u v : Fin 4 → ℝ) :
    minkowskiForm (c • u) v = c * minkowskiForm u v := by
  simp only [minkowskiForm_eq, Pi.smul_apply, smul_eq_mul]; ring

theorem minkowskiForm_smul_right (c : ℝ) (u v : Fin 4 → ℝ) :
    minkowskiForm u (c • v) = c * minkowskiForm u v := by
  simp only [minkowskiForm_eq, Pi.smul_apply, smul_eq_mul]; ring

theorem minkowskiForm_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    minkowskiForm (∑ i ∈ s, f i) v = ∑ i ∈ s, minkowskiForm (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, minkowskiForm_add_left, ih, Finset.sum_insert ha]

theorem minkowskiForm_sum_right {ι : Type*} (s : Finset ι) (u : Fin 4 → ℝ) (f : ι → Fin 4 → ℝ) :
    minkowskiForm u (∑ i ∈ s, f i) = ∑ i ∈ s, minkowskiForm u (f i) := by
  rw [minkowskiForm_symm, minkowskiForm_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ minkowskiForm_symm _ _

theorem minkowskiForm_selfAdjoint {C : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : IsMinkowskiSelfAdjoint C) (u v : Fin 4 → ℝ) :
    minkowskiForm (C *ᵥ u) v = minkowskiForm u (C *ᵥ v) := by
  unfold minkowskiForm
  calc (C *ᵥ u) ⬝ᵥ (minkowskiMetric *ᵥ v)
      = (minkowskiMetric *ᵥ v) ⬝ᵥ (C *ᵥ u) := dotProduct_comm _ _
    _ = ((minkowskiMetric *ᵥ v) ᵥ* C) ⬝ᵥ u := dotProduct_mulVec _ _ _
    _ = u ⬝ᵥ (C.transpose *ᵥ (minkowskiMetric *ᵥ v)) := by rw [dotProduct_comm, mulVec_transpose]
    _ = u ⬝ᵥ ((C.transpose * minkowskiMetric) *ᵥ v) := by rw [mulVec_mulVec]
    _ = u ⬝ᵥ ((minkowskiMetric * C) *ᵥ v) := by
        rw [show C.transpose * minkowskiMetric = minkowskiMetric * C from hC]
    _ = u ⬝ᵥ (minkowskiMetric *ᵥ (C *ᵥ v)) := by rw [mulVec_mulVec]

/-- Every nonzero vector `M`-orthogonal to a timelike vector is strictly spacelike. -/
theorem minkowskiForm_neg_of_orth_timelike {u v : Fin 4 → ℝ}
    (hu : 0 < minkowskiForm u u) (huv : minkowskiForm u v = 0) (hv : v ≠ 0) :
    minkowskiForm v v < 0 := by
  rw [minkowskiForm_eq] at hu huv ⊢
  have hu0 : u 0 ≠ 0 := by
    intro h0; rw [h0] at hu; nlinarith
  have hv_sp : 0 < v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    by_contra hle
    have hv1 : v 1 = 0 := by nlinarith only [hle]
    have hv2 : v 2 = 0 := by nlinarith only [hle]
    have hv3 : v 3 = 0 := by nlinarith only [hle]
    have hv0 : v 0 = 0 := by
      have : u 0 * v 0 = 0 := by rw [hv1, hv2, hv3] at huv; linarith
      exact (mul_eq_zero.mp this).resolve_left hu0
    apply hv
    ext i; fin_cases i <;> assumption
  have hlag : u 0 ^ 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - v 0 ^ 2) =
      (u 0 ^ 2 - u 1 ^ 2 - u 2 ^ 2 - u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) +
      (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 1 * v 3 - u 3 * v 1) ^ 2 +
      (u 2 * v 3 - u 3 * v 2) ^ 2 := by
    have hmul : u 0 * v 0 = u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by linarith
    calc u 0 ^ 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - v 0 ^ 2)
        = u 0 ^ 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (u 0 * v 0) ^ 2 := by ring
      _ = u 0 ^ 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
            (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 := by rw [hmul]
      _ = _ := by ring
  have hpos : 0 < u 0 ^ 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - v 0 ^ 2) := by
    rw [hlag]
    nlinarith only [hu, hv_sp]
  have hpos' : 0 < v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - v 0 ^ 2 :=
    pos_of_mul_pos_right hpos (sq_nonneg (u 0))
  linarith

/-- Signature `(1, 3)` admits no two linearly independent vectors spanning a positive-semidefinite
plane for the Minkowski form. -/
theorem not_exists_two_dim_nonneg {u v : Fin 4 → ℝ}
    (hli : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0)
    (hnn : ∀ a b : ℝ, 0 ≤ minkowskiForm (a • u + b • v) (a • u + b • v)) : False := by
  let w : Fin 4 → ℝ := v 0 • u + (-u 0) • v
  have hw_nn : 0 ≤ minkowskiForm w w := hnn (v 0) (-u 0)
  have hw0 : w 0 = 0 := by simp [w]; ring
  rw [minkowskiForm_eq, hw0] at hw_nn
  have hw1 : w 1 = 0 := by nlinarith
  have hw2 : w 2 = 0 := by nlinarith
  have hw3 : w 3 = 0 := by nlinarith
  have hw_zero : w = 0 := by ext i; fin_cases i <;> assumption
  have ⟨hv0, hu0⟩ := hli (v 0) (-u 0) hw_zero
  have hu0' : u 0 = 0 := by linarith
  have hu_nn : 0 ≤ minkowskiForm u u := by simpa using hnn 1 0
  rw [minkowskiForm_eq, hu0'] at hu_nn
  have hu1 : u 1 = 0 := by nlinarith only [hu_nn]
  have hu2 : u 2 = 0 := by nlinarith only [hu_nn]
  have hu3 : u 3 = 0 := by nlinarith only [hu_nn]
  have hu_zero : u = 0 := by ext i; fin_cases i <;> assumption
  have ⟨h1, _⟩ := hli 1 0 (by simp [hu_zero])
  exact one_ne_zero h1

/-- Signature `(1, 3)` admits no two linearly independent mutually `M`-orthogonal isotropic
vectors. -/
theorem not_exists_two_dim_isotropic {u v : Fin 4 → ℝ}
    (hli : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0)
    (huu : minkowskiForm u u = 0) (huv : minkowskiForm u v = 0)
    (hvv : minkowskiForm v v = 0) : False :=
  not_exists_two_dim_nonneg hli fun a b ↦ by
    rw [minkowskiForm_add_left, minkowskiForm_add_right, minkowskiForm_add_right,
      minkowskiForm_smul_left, minkowskiForm_smul_right, minkowskiForm_smul_left,
      minkowskiForm_smul_right, minkowskiForm_smul_left, minkowskiForm_smul_right,
      minkowskiForm_smul_left, minkowskiForm_smul_right, minkowskiForm_symm v u,
      huu, huv, hvv]
    norm_num

/-- The `M`-orthogonal complement of a finite family of vectors in `Fin 4 → ℝ`. -/
def minkowskiOrth {k : ℕ} (v : Fin k → Fin 4 → ℝ) : Submodule ℝ (Fin 4 → ℝ) where
  carrier := {x | ∀ i : Fin k, minkowskiForm (v i) x = 0}
  zero_mem' _ := minkowskiForm_zero_right _
  add_mem' hx hy i := by rw [minkowskiForm_add_right, hx i, hy i, add_zero]
  smul_mem' r _ hx i := by rw [minkowskiForm_smul_right, hx i, mul_zero]

@[simp]
theorem mem_minkowskiOrth {k : ℕ} {v : Fin k → Fin 4 → ℝ} {x : Fin 4 → ℝ} :
    x ∈ minkowskiOrth v ↔ ∀ i : Fin k, minkowskiForm (v i) x = 0 :=
  Iff.rfl

/-- Dimension of the `M`-orthogonal complement of `k` vectors whose `M`-Gram matrix is
invertible is `4 - k`. -/
theorem finrank_minkowskiOrth_of_gram_isUnit {k : ℕ} (v : Fin k → Fin 4 → ℝ)
    (hG : IsUnit (Matrix.of fun i j : Fin k ↦ minkowskiForm (v i) (v j))) :
    Module.finrank ℝ (minkowskiOrth v) = 4 - k := by
  let φ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x i ↦ minkowskiForm (v i) x
      map_add' := fun x y ↦ funext fun i ↦ minkowskiForm_add_right (v i) x y
      map_smul' := fun c x ↦ funext fun i ↦ minkowskiForm_smul_right c (v i) x }
  have hker : LinearMap.ker φ = minkowskiOrth v := by
    ext x; simp [φ, funext_iff]
  have hsurj : Function.Surjective φ := by
    intro y
    let G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ minkowskiForm (v i) (v j)
    let c : Fin k → ℝ := G⁻¹ *ᵥ y
    refine ⟨∑ j, c j • v j, funext fun i ↦ ?_⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, minkowskiForm_sum_right,
      minkowskiForm_smul_right]
    have hmul : G *ᵥ c = y := by
      simp only [c, mulVec_mulVec, mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp hG), one_mulVec]
    simpa [G, mulVec, dotProduct, mul_comm] using congrFun hmul i
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun, hker] at hrn
  omega

/-! ### Block-diagonal builders and canonical-pair data -/

/-- `4 × 4` block-diagonal matrix with top-left `2 × 2` block `B` and bottom-right diagonal
entries `d₂, d₃`. -/
def blockDiag211 (B : Matrix (Fin 2) (Fin 2) ℝ) (d₂ d₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![B 0 0, B 0 1, 0, 0;
     B 1 0, B 1 1, 0, 0;
     0,     0,     d₂, 0;
     0,     0,     0, d₃]

/-- `4 × 4` block-diagonal matrix with top-left `3 × 3` block `B` and bottom-right entry `d₃`. -/
def blockDiag31 (B : Matrix (Fin 3) (Fin 3) ℝ) (d₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![B 0 0, B 0 1, B 0 2, 0;
     B 1 0, B 1 1, B 1 2, 0;
     B 2 0, B 2 1, B 2 2, 0;
     0,     0,     0,     d₃]

/-- The four canonical-pair data families for a `4 × 4` Minkowski-selfadjoint real matrix,
matching `GLRFourDimensionalPattern`. -/
inductive MinkowskiCanonicalData where
  | fourReal (d₀ d₁ d₂ d₃ : ℝ)
  | conjugatePair (a τ d₂ d₃ : ℝ) (hτ : τ ≠ 0)
  | realJordanTwo (ε : GLRSign) (a d₂ d₃ : ℝ)
  | realJordanThree (a d₃ : ℝ)

/-- Pattern tag associated with `MinkowskiCanonicalData`. -/
def MinkowskiCanonicalData.pattern : MinkowskiCanonicalData → GLRFourDimensionalPattern
  | .fourReal .. => .fourRealSingletons
  | .conjugatePair .. => .conjugatePairAndTwoRealSingletons
  | .realJordanTwo .. => .realJordanTwoAndTwoRealSingletons
  | .realJordanThree .. => .realJordanThreeAndRealSingleton

/-- Canonical real Jordan matrix `J` for a `4 × 4` Minkowski canonical pair. -/
def MinkowskiCanonicalData.jordan : MinkowskiCanonicalData → Matrix (Fin 4) (Fin 4) ℝ
  | .fourReal d₀ d₁ d₂ d₃ => diagonal ![d₀, d₁, d₂, d₃]
  | .conjugatePair a τ d₂ d₃ _ => blockDiag211 (realConjugatePairBlock a τ) d₂ d₃
  | .realJordanTwo _ a d₂ d₃ => blockDiag211 (realJordanBlock 2 a) d₂ d₃
  | .realJordanThree a d₃ => blockDiag31 (realJordanBlock 3 a) d₃

/-- Canonical signed reversal metric `N_J` for a `4 × 4` Minkowski canonical pair. -/
def MinkowskiCanonicalData.metric : MinkowskiCanonicalData → Matrix (Fin 4) (Fin 4) ℝ
  | .fourReal .. => minkowskiMetric
  | .conjugatePair .. => blockDiag211 (sipMatrix 2 ℝ) (-1) (-1)
  | .realJordanTwo ε .. => blockDiag211 (signedSipMatrix ε 2) (-1) (-1)
  | .realJordanThree .. => blockDiag31 (signedSipMatrix .negative 3) (-1)

theorem MinkowskiCanonicalData.metric_mul_self (data : MinkowskiCanonicalData) :
    data.metric * data.metric = 1 := by
  cases data with
  | fourReal => exact minkowskiMetric_mul_self
  | conjugatePair =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [MinkowskiCanonicalData.metric, blockDiag211, sipMatrix, finReversePerm,
        Matrix.mul_apply, Fin.sum_univ_four]
  | realJordanTwo ε =>
    cases ε <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [MinkowskiCanonicalData.metric, blockDiag211, signedSipMatrix, sipMatrix,
        finReversePerm, Matrix.mul_apply, Fin.sum_univ_four])
  | realJordanThree =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [MinkowskiCanonicalData.metric, blockDiag31, signedSipMatrix, sipMatrix,
        finReversePerm, Matrix.mul_apply, Fin.sum_univ_four]

theorem MinkowskiCanonicalData.metric_isUnit (data : MinkowskiCanonicalData) :
    IsUnit data.metric :=
  IsUnit.of_mul_eq_one _ data.metric_mul_self

/-! ### Orthonormal eigenbasis on negative-definite invariant subspaces -/

/-- The spectral theorem for an operator that is symmetric for an inner product given by its core,
so that no other norm on the space is involved. -/
private theorem exists_orthonormal_eigenbasis_of_core {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (core : InnerProductSpace.Core ℝ V) (T : V →ₗ[ℝ] V)
    (hT : ∀ x y, core.inner (T x) y = core.inner x (T y))
    {k : ℕ} (hk : Module.finrank ℝ V = k) :
    ∃ (b : Fin k → V) (d : Fin k → ℝ), (∀ i, T (b i) = d i • b i) ∧
      ∀ i j, core.inner (b i) (b j) = if i = j then 1 else 0 := by
  let : NormedAddCommGroup V := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  have hT : T.IsSymmetric := hT
  exact ⟨hT.eigenvectorBasis hk, hT.eigenvalues hk, hT.apply_eigenvectorBasis hk,
    orthonormal_iff_ite.mp (hT.eigenvectorBasis hk).orthonormal⟩

/-- Any `C`-invariant subspace `W ≤ ℝ⁴` on which the Minkowski form is negative definite admits
an `M`-orthonormal eigenbasis of `C` with real eigenvalues. -/
theorem exists_neg_orthonormal_eigenbasis {C : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : IsMinkowskiSelfAdjoint C) {W : Submodule ℝ (Fin 4 → ℝ)}
    (hW : ∀ x ∈ W, C *ᵥ x ∈ W) (hneg : ∀ x ∈ W, x ≠ 0 → minkowskiForm x x < 0)
    {k : ℕ} (hk : Module.finrank ℝ W = k) :
    ∃ (u : Fin k → Fin 4 → ℝ) (d : Fin k → ℝ),
      (∀ i, u i ∈ W) ∧
      (∀ i, C *ᵥ u i = d i • u i) ∧
      (∀ i j, minkowskiForm (u i) (u j) = if i = j then -1 else 0) := by
  obtain ⟨b, d, hb, horth⟩ := exists_orthonormal_eigenbasis_of_core (V := W)
    { inner := fun x y ↦ -minkowskiForm x.val y.val
      conj_inner_symm := fun x y ↦ by simp [minkowskiForm_symm y.val]
      re_inner_nonneg := fun x ↦ by
        rcases eq_or_ne x 0 with rfl | hx
        · simp [minkowskiForm]
        · simpa using (hneg x.val x.property (by simpa using hx)).le
      add_left := fun x y z ↦ by
        simp only [Submodule.coe_add, minkowskiForm_add_left, neg_add]
      smul_left := fun x y a ↦ by
        simp only [SetLike.val_smul, minkowskiForm_smul_left, conj_trivial, mul_neg]
      definite := fun x hx ↦ by
        by_contra h
        exact (hneg x.val x.property (by simpa using h)).ne (neg_eq_zero.mp hx) }
    (C.mulVecLin.restrict hW)
    (fun x y ↦ congrArg Neg.neg (minkowskiForm_selfAdjoint hC x.val y.val)) hk
  refine ⟨fun i ↦ (b i).val, d, fun i ↦ (b i).property, fun i ↦ congrArg Subtype.val (hb i),
    fun i j ↦ ?_⟩
  rw [neg_eq_iff_eq_neg.mp (horth i j)]
  split_ifs <;> simp

/-! ### Real generalized eigenspace decomposition and column-basis conversion -/

theorem minkowskiForm_eq_zero_of_mem_genEigenspace_ne {C : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : IsMinkowskiSelfAdjoint C) {a b : ℝ} (hab : a ≠ b) :
    ∀ {m n : ℕ} {x y : Fin 4 → ℝ},
      x ∈ Module.End.genEigenspace C.toLin' a m →
      y ∈ Module.End.genEigenspace C.toLin' b n →
      minkowskiForm x y = 0 := by
  intro m
  induction m with
  | zero =>
    intro n x y hx _
    have hx0 : x = 0 := by simpa [Module.End.genEigenspace_nat] using hx
    simp [hx0]
  | succ m ihm =>
    intro n
    induction n with
    | zero =>
      intro x y _ hy
      have hy0 : y = 0 := by simpa [Module.End.genEigenspace_nat] using hy
      simp [hy0]
    | succ n ihn =>
      intro x y hx hy
      have hx' : C *ᵥ x - a • x ∈ Module.End.genEigenspace C.toLin' a m := by
        rw [Module.End.genEigenspace_nat, LinearMap.mem_ker] at hx ⊢
        rw [pow_succ, mul_apply_eq_comp] at hx
        simpa [Matrix.toLin'_apply', Matrix.mulVecLin_apply] using hx
      have hy' : C *ᵥ y - b • y ∈ Module.End.genEigenspace C.toLin' b n := by
        rw [Module.End.genEigenspace_nat, LinearMap.mem_ker] at hy ⊢
        rw [pow_succ, mul_apply_eq_comp] at hy
        simpa [Matrix.toLin'_apply', Matrix.mulVecLin_apply] using hy
      have h1 : minkowskiForm (C *ᵥ x - a • x) y = 0 := ihm hx' hy
      have h2 : minkowskiForm x (C *ᵥ y - b • y) = 0 := ihn hx hy'
      rw [minkowskiForm_sub_left, minkowskiForm_smul_left] at h1
      rw [minkowskiForm_sub_right, minkowskiForm_smul_right,
        ← minkowskiForm_selfAdjoint hC] at h2
      have hdiff : (b - a) * minkowskiForm x y = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hab.symm)

theorem minkowskiForm_eq_zero_of_mem_maxGenEigenspace_ne {C : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : IsMinkowskiSelfAdjoint C) {a b : ℝ} (hab : a ≠ b) {x y : Fin 4 → ℝ}
    (hx : x ∈ Module.End.maxGenEigenspace C.toLin' a)
    (hy : y ∈ Module.End.maxGenEigenspace C.toLin' b) :
    minkowskiForm x y = 0 := by
  rw [Module.End.mem_maxGenEigenspace] at hx hy
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  have hm' : x ∈ Module.End.genEigenspace C.toLin' a m := by
    rw [Module.End.genEigenspace_nat]; exact hm
  have hn' : y ∈ Module.End.genEigenspace C.toLin' b n := by
    rw [Module.End.genEigenspace_nat]; exact hn
  exact minkowskiForm_eq_zero_of_mem_genEigenspace_ne hC hab hm' hn'

private theorem pow_sub_smul_re_eq {C : Matrix (Fin 4) (Fin 4) ℝ} (a : ℝ) :
    ∀ (m : ℕ) (w : Fin 4 → ℂ),
      (((C.toLin' - a • (1 : Module.End ℝ (Fin 4 → ℝ))) ^ m) (fun i ↦ (w i).re)) =
        fun i ↦ ((((C.map (algebraMap ℝ ℂ)).toLin' -
          (a : ℂ) • (1 : Module.End ℂ (Fin 4 → ℂ))) ^ m) w i).re := by
  intro m
  induction m with
  | zero => intro w; rfl
  | succ m ih =>
    intro w
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih w]
    ext i
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      Matrix.toLin'_apply', Matrix.mulVecLin_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, mulVec, dotProduct,
      map_apply, Complex.coe_algebraMap, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]

/-- If every complex eigenvalue of a real `4 × 4` matrix is real, then `ℝ⁴` is spanned by its
real generalized eigenspaces. -/
theorem iSup_maxGenEigenspace_eq_top_of_forall_eigenvalue_im_eq_zero
    {C : Matrix (Fin 4) (Fin 4) ℝ}
    (hreal : ∀ μ : ℂ, Module.End.HasEigenvalue (C.map (algebraMap ℝ ℂ)).toLin' μ → μ.im = 0) :
    ⨆ a : ℝ, Module.End.maxGenEigenspace C.toLin' a = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  let CC := C.map (algebraMap ℝ ℂ)
  let xC : Fin 4 → ℂ := fun i ↦ (x i : ℂ)
  have hxC : xC ∈ ⨆ μ : ℂ, Module.End.maxGenEigenspace CC.toLin' μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hxC
  obtain ⟨f, hf_mem, hf_sum⟩ := hxC
  have hterm : ∀ μ ∈ f.support,
      (fun i ↦ (f μ i).re) ∈ Module.End.maxGenEigenspace C.toLin' μ.re := by
    intro μ hμ
    have hne : f μ ≠ 0 := Finsupp.mem_support_iff.mp hμ
    have hge : f μ ∈ Module.End.maxGenEigenspace CC.toLin' μ := hf_mem μ
    rw [Module.End.mem_maxGenEigenspace] at hge ⊢
    obtain ⟨m, hm⟩ := hge
    have hex : ∃ n : ℕ, ((CC.toLin' - μ • (1 : Module.End ℂ (Fin 4 → ℂ))) ^ n) (f μ) = 0 :=
      ⟨m, hm⟩
    let k : ℕ := Nat.find hex
    have hk_spec : ((CC.toLin' - μ • (1 : Module.End ℂ (Fin 4 → ℂ))) ^ k) (f μ) = 0 :=
      Nat.find_spec hex
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
      rw [hk0, pow_zero, one_apply_eq_self] at hk_spec
      exact hne hk_spec
    let v : Fin 4 → ℂ := ((CC.toLin' - μ • (1 : Module.End ℂ (Fin 4 → ℂ))) ^ (k - 1)) (f μ)
    have hv_ne : v ≠ 0 := Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos)
    have hv_eig : CC.toLin' v = μ • v := by
      have hsub : (CC.toLin' - μ • (1 : Module.End ℂ (Fin 4 → ℂ))) v = 0 := by
        change ((CC.toLin' - μ • (1 : Module.End ℂ (Fin 4 → ℂ))) *
          (CC.toLin' - μ • (1 : Module.End ℂ (Fin 4 → ℂ))) ^ (k - 1)) (f μ) = 0
        rw [← pow_succ', Nat.sub_add_cancel hk_pos]
        exact hk_spec
      exact sub_eq_zero.mp (by simpa using hsub)
    have heig : Module.End.HasEigenvalue CC.toLin' μ := by
      rw [Module.End.hasEigenvalue_iff]
      intro hbot
      have hv_mem : v ∈ Module.End.eigenspace CC.toLin' μ :=
        Module.End.mem_eigenspace_iff.mpr hv_eig
      rw [hbot] at hv_mem
      exact hv_ne (by simpa using hv_mem)
    have him : μ.im = 0 := hreal μ heig
    have hμeq : (μ.re : ℂ) = μ := Complex.ext rfl (by simp [him])
    refine ⟨m, ?_⟩
    rw [pow_sub_smul_re_eq μ.re m (f μ), hμeq]
    ext i
    have hi : (((CC.toLin' - μ • (1 : Module.End ℂ (Fin 4 → ℂ))) ^ m) (f μ)) i = 0 :=
      congrFun hm i
    rw [show C.map (algebraMap ℝ ℂ) = CC from rfl, hi, Complex.zero_re]
    rfl
  have hx_eq : x = ∑ μ ∈ f.support, (fun i ↦ (f μ i).re) := by
    ext i
    have hi : (∑ μ ∈ f.support, f μ) i = xC i := by
      simpa [Finsupp.sum] using congrFun hf_sum i
    have hre := congrArg Complex.re hi
    simpa [xC, Finset.sum_apply, Complex.re_sum] using hre.symm
  rw [hx_eq]
  exact Submodule.sum_mem _ fun μ hμ ↦
    Submodule.mem_iSup_of_mem μ.re (hterm μ hμ)

/-- Convert a canonical column basis `v : Fin 4 → Fin 4 → ℝ` satisfying
`C *ᵥ v j = ∑ i, J i j • v i` and `minkowskiForm (v i) (v j) = N i j` into an invertible `X` with
`C = X⁻¹ * J * X` and `X * M * Xᵀ = N`. -/
theorem exists_canonical_pair_of_column_basis {C : Matrix (Fin 4) (Fin 4) ℝ}
    (data : MinkowskiCanonicalData) (v : Fin 4 → Fin 4 → ℝ)
    (hCS : ∀ j : Fin 4, C *ᵥ v j = ∑ i : Fin 4, data.jordan i j • v i)
    (hGram : ∀ i j : Fin 4, minkowskiForm (v i) (v j) = data.metric i j) :
    ∃ X : Matrix (Fin 4) (Fin 4) ℝ, IsUnit X ∧
      C = X⁻¹ * data.jordan * X ∧ X * minkowskiMetric * X.transpose = data.metric := by
  let S : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ v j i
  have hSM : S.transpose * minkowskiMetric * S = data.metric := by
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, S, of_apply]
    have := hGram i j
    simp only [minkowskiForm, dotProduct, mulVec] at this
    rw [← this]
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have hSdet : IsUnit S.det := by
    have hdet : S.det * minkowskiMetric.det * S.det = data.metric.det := by
      simpa [det_mul, det_transpose, mul_assoc] using congrArg Matrix.det hSM
    have hu : IsUnit (S.det * (minkowskiMetric.det * S.det)) := by
      rw [← mul_assoc, hdet]; exact (isUnit_iff_isUnit_det _).mp data.metric_isUnit
    exact isUnit_of_mul_isUnit_left hu
  have hSu : IsUnit S := (isUnit_iff_isUnit_det S).mpr hSdet
  have hCS_mat : C * S = S * data.jordan := by
    ext i j
    have hj := congrFun (hCS j) i
    simpa [Matrix.mul_apply, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, S, mul_comm] using hj
  refine ⟨S⁻¹, isUnit_nonsing_inv_iff.mpr hSu, ?_, ?_⟩
  · rw [nonsing_inv_nonsing_inv S hSdet, ← hCS_mat, mul_assoc, mul_nonsing_inv S hSdet, mul_one]
  · have hSinvT : S.transpose * S⁻¹.transpose = 1 := by
      simpa [transpose_mul, transpose_one] using congrArg Matrix.transpose (nonsing_inv_mul S hSdet)
    have hprod : (S.transpose * minkowskiMetric * S) *
        (S⁻¹ * minkowskiMetric * S⁻¹.transpose) = 1 := by
      calc (S.transpose * minkowskiMetric * S) * (S⁻¹ * minkowskiMetric * S⁻¹.transpose)
          = S.transpose * minkowskiMetric * (S * S⁻¹) * minkowskiMetric * S⁻¹.transpose := by
            simp only [mul_assoc]
        _ = S.transpose * (minkowskiMetric * minkowskiMetric) * S⁻¹.transpose := by
            rw [mul_nonsing_inv S hSdet, mul_one]; simp only [mul_assoc]
        _ = S.transpose * S⁻¹.transpose := by rw [minkowskiMetric_mul_self, mul_one]
        _ = 1 := hSinvT
    rw [hSM] at hprod
    calc S⁻¹ * minkowskiMetric * S⁻¹.transpose
        = (data.metric * data.metric) * (S⁻¹ * minkowskiMetric * S⁻¹.transpose) := by
          rw [data.metric_mul_self, one_mul]
      _ = data.metric * (data.metric * (S⁻¹ * minkowskiMetric * S⁻¹.transpose)) := by
          simp only [mul_assoc]
      _ = data.metric := by rw [hprod, mul_one]

end Matrix
