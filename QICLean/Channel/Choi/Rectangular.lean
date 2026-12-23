/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
public import QICLean.Algebra.Matrix.MatrixTracePairing
public import QICLean.Algebra.PartialTrace
public import QICLean.Algebra.Kronecker.MaximallyEntangled
public import QICLean.Algebra.Kronecker.TensorMap
public import QICLean.Channel.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Rectangular Choi–Jamiolkowski representation of maps

This file defines the Choi matrix of a linear map `T : M_d(ℂ) → M_{d'}(ℂ)`
between matrix algebras of possibly different dimensions and proves the full
Choi–Jamiolkowski one-to-one correspondence with the characterization clauses
of Wolf Chapter 2, Proposition 2.1 (Choi–Jamiolkowski representation of maps),
`Notes/WolfNoteTexSource/ch02_representations.tex`, lines 60–126.

## Main definitions

* `ChoiRectangular.choiMatrix T`: the Choi matrix
  `τ = (T ⊗ id_d)(|Ω⟩⟨Ω|)` of `T : M_d(ℂ) → M_{d'}(ℂ)`, an operator on
  `ℂ^{d'} ⊗ ℂ^d` (output factor first, input factor second, as in Wolf);
  `|Ω⟩ = (1/√d) Σⱼ |j,j⟩` is the normalized maximally entangled vector on the
  input factor.
* `ChoiRectangular.mapOfChoiMatrix τ`: the inverse correspondence recovering
  `T` from `τ` (Wolf Eq. (2.4)).

## Main results (Wolf Proposition 2.1, Eq. (2.1))

* `ChoiRectangular.mapOfChoiMatrix_choiMatrix` /
  `ChoiRectangular.choiMatrix_mapOfChoiMatrix` — the two assignments are
  mutual inverses
* `ChoiRectangular.trace_pairing` — the trace-pairing formula
  `tr[A T(B)] = d · tr[τ (A ⊗ Bᵀ)]`
* `ChoiRectangular.choiMatrix_isHermitian_iff_hermiticityPreserving` —
  Hermiticity clause: `τ = τ†` iff `T(B†) = T(B)†` for all `B`
* `ChoiRectangular.isCPMap_iff_choiMatrix_posSemidef` —
  complete-positivity clause: `T` is completely positive iff `τ ≥ 0`
* `ChoiRectangular.traceRight_choiMatrix` and
  `ChoiRectangular.unital_iff_traceRight_choiMatrix` — unitality clause:
  `T(𝟙) = 𝟙` iff `tr_B(τ) = 𝟙_{d'}/d`
* `ChoiRectangular.traceLeft_choiMatrix` and
  `ChoiRectangular.tracePreserving_iff_traceLeft_choiMatrix` —
  trace-preservation clause: `tr_A(τ) = (T*(𝟙))ᵀ/d`, hence `T*(𝟙) = 𝟙` iff
  `tr_A(τ) = 𝟙_d/d`
* `ChoiRectangular.trace_choiMatrix` — normalization clause:
  `tr(τ) = tr(T*(𝟙))/d`
* `ChoiRectangular.doublyStochastic_iff_partialTraces_proportional` —
  doubly-stochastic clause: `T(𝟙) ∝ 𝟙` and `T*(𝟙) ∝ 𝟙` iff `tr_A(τ) ∝ 𝟙`
  and `tr_B(τ) ∝ 𝟙`

## Design notes

The predicate `IsCPMap` (existence of a rectangular Kraus
representation) is used as the complete-positivity notion, matching the
Kraus-form characterization used in Wolf Theorem 2.1 (Kraus representation).
Equal-dimension maps use `ChoiRectangular.choiMatrix` directly at `d = d'`.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 2,
  Proposition 2.1][Wolf2012QChannels]
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix Finset BigOperators

namespace ChoiRectangular

variable {d d' : ℕ}

/-! ### The rectangular Choi matrix and its inverse -/

/-- The **Choi matrix** of a linear map `T : M_d(ℂ) → M_{d'}(ℂ)`:

  `τ = (T ⊗ id_d)(|Ω⟩⟨Ω|)`

where `|Ω⟩ = (1/√d) Σⱼ |j,j⟩` is the normalized maximally entangled vector on
the input factor `ℂ^d ⊗ ℂ^d`. The result is an operator on `ℂ^{d'} ⊗ ℂ^d`,
indexed by `Fin d' × Fin d` (output factor first, input factor second).

Wolf, Chapter 2, Proposition 2.1, Equation (2.1);
`Notes/WolfNoteTexSource/ch02_representations.tex`, line 66. -/
noncomputable def choiMatrix
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) :
    Matrix (Fin d' × Fin d) (Fin d' × Fin d) ℂ :=
  Matrix.tensorMapId T (Matrix.omegaProj d)

/-- Elementwise formula:
`τ (i₁,i₂) (j₁,j₂) = (T (bipartiteSlice (|Ω⟩⟨Ω|) i₂ j₂)) i₁ j₁`. -/
theorem choiMatrix_apply
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ)
    (i₁ j₁ : Fin d') (i₂ j₂ : Fin d) :
    choiMatrix T (i₁, i₂) (j₁, j₂) =
      (T (Matrix.bipartiteSlice (Matrix.omegaProj d) i₂ j₂)) i₁ j₁ := by
  simp [choiMatrix, Matrix.tensorMapId_apply]

/-- The entries of the Choi matrix on matrix units:
`τ (i₁,i₂) (j₁,j₂) = d⁻¹ · T(E_{i₂j₂}) i₁ j₁`. -/
theorem choiMatrix_apply_single
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ)
    (i₁ j₁ : Fin d') (i₂ j₂ : Fin d) :
    choiMatrix T (i₁, i₂) (j₁, j₂) = (d : ℂ)⁻¹ * T (Matrix.single i₂ j₂ 1) i₁ j₁ := by
  rw [choiMatrix_apply, Matrix.bipartiteSlice_omegaProj, map_smul, Matrix.smul_apply, smul_eq_mul]

/-- `choiMatrix` as a linear map in the superoperator argument. -/
noncomputable def choiMatrixLinearMap :
    (Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) →ₗ[ℂ]
      Matrix (Fin d' × Fin d) (Fin d' × Fin d) ℂ where
  toFun := choiMatrix
  map_add' T S := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [choiMatrix, Matrix.tensorMapId_apply]
  map_smul' c T := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [choiMatrix, Matrix.tensorMapId_apply]

@[simp] theorem choiMatrix_add
    (T S : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) :
    choiMatrix (T + S) = choiMatrix T + choiMatrix S :=
  (choiMatrixLinearMap (d := d) (d' := d')).map_add T S

@[simp] theorem choiMatrix_smul
    (c : ℂ)
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) :
    choiMatrix (c • T) = c • choiMatrix T :=
  (choiMatrixLinearMap (d := d) (d' := d')).map_smul c T

@[simp] theorem choiMatrix_neg
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) :
    choiMatrix (-T) = -choiMatrix T :=
  (choiMatrixLinearMap (d := d) (d' := d')).map_neg T

/-- The Choi assignment commutes with finite sums of maps. -/
theorem choiMatrix_sum {ι : Type*} (s : Finset ι)
    (T : ι → (Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ)) :
    choiMatrix (∑ i ∈ s, T i) = ∑ i ∈ s, choiMatrix (T i) :=
  map_sum (choiMatrixLinearMap (d := d) (d' := d')) T s

/-- The **inverse Choi assignment**: for an operator `τ` on `ℂ^{d'} ⊗ ℂ^d`,
the linear map `T : M_d(ℂ) → M_{d'}(ℂ)` with entries

  `T(B) i₁ j₁ = d · Σ_{i₂ j₂} τ (i₁,i₂) (j₁,j₂) · B i₂ j₂`.

This is Wolf, Chapter 2, Equation (2.4), the `τ ↦ T` direction of
Equation (2.1). -/
noncomputable def mapOfChoiMatrix
    (τ : Matrix (Fin d' × Fin d) (Fin d' × Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ where
  toFun B i₁ j₁ := (d : ℂ) * ∑ i₂ : Fin d, ∑ j₂ : Fin d,
    τ (i₁, i₂) (j₁, j₂) * B i₂ j₂
  map_add' X Y := by
    ext i₁ j₁
    change (d : ℂ) * ∑ i₂ : Fin d, ∑ j₂ : Fin d,
        τ (i₁, i₂) (j₁, j₂) * (X + Y) i₂ j₂ =
      (d : ℂ) * ∑ i₂ : Fin d, ∑ j₂ : Fin d, τ (i₁, i₂) (j₁, j₂) * X i₂ j₂ +
        (d : ℂ) * ∑ i₂ : Fin d, ∑ j₂ : Fin d, τ (i₁, i₂) (j₁, j₂) * Y i₂ j₂
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext i₁ j₁
    change (d : ℂ) * ∑ i₂ : Fin d, ∑ j₂ : Fin d,
        τ (i₁, i₂) (j₁, j₂) * (c • X) i₂ j₂ =
      c • ((d : ℂ) * ∑ i₂ : Fin d, ∑ j₂ : Fin d, τ (i₁, i₂) (j₁, j₂) * X i₂ j₂)
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    ring

/-! ### Mutual inverses -/

/-- The inverse Choi assignment on a matrix unit:
`T(E_{i₂j₂}) i₁ j₁ = d · τ (i₁,i₂) (j₁,j₂)`. -/
theorem mapOfChoiMatrix_single
    (τ : Matrix (Fin d' × Fin d) (Fin d' × Fin d) ℂ) (i₁ j₁ : Fin d') (i₂ j₂ : Fin d) :
    mapOfChoiMatrix τ (Matrix.single i₂ j₂ 1) i₁ j₁ = d * τ (i₁, i₂) (j₁, j₂) := by
  change (d : ℂ) * ∑ a, ∑ b, τ (i₁, a) (j₁, b) * Matrix.single i₂ j₂ (1 : ℂ) a b = _
  simp [Matrix.single_apply, ite_and]

/-- The forward-inverse composition `T ↦ τ ↦ T` is the identity: every linear
map is recovered from its Choi matrix. This is the direction `T → τ → T` of
Wolf, Proposition 2.1, proof (Equations (2.2)–(2.3)). -/
theorem mapOfChoiMatrix_choiMatrix
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) :
    mapOfChoiMatrix (choiMatrix T) = T := by
  refine Matrix.ext_linearMap _ fun i₂ j₂ ↦ LinearMap.ext_ring ?_
  ext i₁ j₁
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i₂).ne'
  change mapOfChoiMatrix (choiMatrix T) (Matrix.single i₂ j₂ 1) i₁ j₁ =
    T (Matrix.single i₂ j₂ 1) i₁ j₁
  rw [mapOfChoiMatrix_single, choiMatrix_apply_single, mul_inv_cancel_left₀ hd]

/-- The inverse-forward composition `τ ↦ T ↦ τ` is the identity: every operator
on `ℂ^{d'} ⊗ ℂ^d` is the Choi matrix of the map it defines. This is the
surjectivity of `T ↦ τ` in Wolf, Proposition 2.1, proof. -/
theorem choiMatrix_mapOfChoiMatrix
    (τ : Matrix (Fin d' × Fin d) (Fin d' × Fin d) ℂ) :
    choiMatrix (mapOfChoiMatrix τ) = τ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i₂).ne'
  rw [choiMatrix_apply_single, mapOfChoiMatrix_single, inv_mul_cancel_left₀ hd]

/-- The Choi assignment is injective: equal Choi matrices imply equal maps
(Wolf, Proposition 2.1: the correspondence is one-to-one). -/
theorem choiMatrix_injective :
    Function.Injective (choiMatrix (d := d) (d' := d')) :=
  Function.LeftInverse.injective mapOfChoiMatrix_choiMatrix

/-! ### The trace-pairing formula -/

/-- **Trace-pairing formula** (Wolf, Proposition 2.1, Equation (2.1), second
line): for all `A ∈ M_{d'}` and `B ∈ M_d`,

  `tr[A T(B)] = d · tr[τ (A ⊗ Bᵀ)]`. -/
theorem trace_pairing
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ)
    (A : Matrix (Fin d') (Fin d') ℂ) (B : Matrix (Fin d) (Fin d) ℂ) :
    (A * T B).trace = (d : ℂ) *
      ((choiMatrix T) * kroneckerMap (· * ·) A B.transpose).trace := by
  have hB (i j : Fin d') : T B i j = d * ∑ a, ∑ b, choiMatrix T (i, a) (j, b) * B a b := by
    conv_lhs => rw [← mapOfChoiMatrix_choiMatrix T]
    rfl
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, transpose_apply, hB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦
    Finset.sum_congr rfl fun j₂ _ ↦ by ring

/-! ### Complete positivity correspondence -/

section CPCorrespondence

/-- The Choi matrix of a Kraus map is a sum of rank-one outer products
(Wolf, Theorem 2.1, proof, Equation (2.9):
`τ = ∑ⱼ |ψⱼ⟩⟨ψⱼ|` with `|ψⱼ⟩ = (Kⱼ ⊗ 𝟙)|Ω⟩`). -/
theorem _root_.Channel.choiMatrix_eq_sum_vecMulVec_of_kraus {r : ℕ}
    (K : Fin r → Matrix (Fin d') (Fin d) ℂ)
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ)
    (hT : ∀ X, T X = ∑ i : Fin r, K i * X * (K i)ᴴ) :
    choiMatrix T =
      ∑ j : Fin r,
        Matrix.vecMulVec
          (fun p : Fin d' × Fin d => ((1 : ℂ) / ((d : ℝ).sqrt : ℂ)) * K j p.1 p.2)
          (star fun p : Fin d' × Fin d => ((1 : ℂ) / ((d : ℝ).sqrt : ℂ)) * K j p.1 p.2) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [choiMatrix_apply_single, hT]
  simp only [Matrix.sum_apply, Finset.mul_sum, Matrix.vecMulVec_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, ← MaximallyEntangled.inv_sqrt_mul_inv_sqrt]
  ring

/-- **Easy direction of the complete-positivity clause** (Wolf, Proposition
2.1): the Choi matrix of a map in rectangular Kraus form
`T(X) = Σⱼ Kⱼ X Kⱼ†` is a sum of rank-one outer products, hence positive
semidefinite. -/
theorem choiMatrix_of_kraus_posSemidef {r : ℕ}
    (K : Fin r → Matrix (Fin d') (Fin d) ℂ)
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ)
    (hT : ∀ X, T X = ∑ i : Fin r, K i * X * (K i)ᴴ) :
    (choiMatrix T).PosSemidef := by
  rw [Channel.choiMatrix_eq_sum_vecMulVec_of_kraus K T hT]
  exact Matrix.posSemidef_sum _ fun i _ ↦ Matrix.posSemidef_vecMulVec_self_star _

/-- The Kraus family reconstructed from a Choi-matrix decomposition into
rank-one outer products: writing `τ = Σₘ |ψₘ⟩⟨ψₘ|`, Wolf's Equation (1.13)
`|ψ⟩ = (X ⊗ 𝟙)|Ω⟩` gives `Kₘ = reshape(ψₘ)/c` with `c = 1/√d` the
maximally-entangled normalization constant. -/
noncomputable def krausOfChoiDecomp {ι : Type*} [Fintype ι]
    (v : ι → (Fin d' × Fin d) → ℂ) : ι → Matrix (Fin d') (Fin d) ℂ :=
  fun m a b => v m (a, b) / ((1 : ℂ) / ((d : ℝ).sqrt : ℂ))

/-- The reconstructed family `krausOfChoiDecomp` is a Kraus representation of
the underlying map (Wolf, Proposition 2.1, proof: decompose `τ` into rank-one
operators `|ψ⟩⟨ψ'|` and use `|ψ⟩ = (X ⊗ 𝟙)|Ω⟩` from Wolf, Equation (1.13)). -/
theorem krausOfChoiDecomp_spec
    {ι : Type*} [Fintype ι]
    {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (v : ι → (Fin d' × Fin d) → ℂ)
    (hchoi : choiMatrix T = ∑ m : ι, Matrix.vecMulVec (v m) (star (v m)))
    (X : Matrix (Fin d) (Fin d) ℂ) :
    T X = ∑ m : ι, krausOfChoiDecomp (d := d) v m * X * (krausOfChoiDecomp (d := d) v m)ᴴ := by
  conv_lhs => rw [← mapOfChoiMatrix_choiMatrix T, hchoi]
  ext i j
  change (d : ℂ) * ∑ a, ∑ b, (∑ m, Matrix.vecMulVec (v m) (star (v m))) (i, a) (j, b) * X a b = _
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, conjTranspose_apply,
    krausOfChoiDecomp, Finset.sum_mul, Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hd : ((d : ℝ).sqrt : ℂ) * ((d : ℝ).sqrt : ℂ) = d := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt d.cast_nonneg, Complex.ofReal_natCast]
  simp only [← hd, one_div, div_inv_eq_mul, star_mul', RCLike.star_def, Complex.conj_ofReal]
  ring

/-- The Hilbert–Schmidt products of the reconstructed Kraus operators are `d` times the inner
products of the vectors of the decomposition. -/
theorem trace_conjTranspose_krausOfChoiDecomp_mul {ι : Type*} [Fintype ι]
    (v : ι → (Fin d' × Fin d) → ℂ) (m n : ι) :
    ((krausOfChoiDecomp (d := d) v m)ᴴ * krausOfChoiDecomp (d := d) v n).trace =
      d * (star (v m) ⬝ᵥ v n) := by
  have hd : ((d : ℝ).sqrt : ℂ) * ((d : ℝ).sqrt : ℂ) = d := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt d.cast_nonneg, Complex.ofReal_natCast]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, krausOfChoiDecomp,
    dotProduct, Fintype.sum_prod_type, Finset.mul_sum, Pi.star_apply, ← hd, one_div,
    div_inv_eq_mul, star_mul', RCLike.star_def, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- A Choi-matrix decomposition into rank-one outer products yields a
rectangular Kraus family indexed by the same finite type (existential form of
`krausOfChoiDecomp_spec`). -/
theorem exists_kraus_of_choiMatrix_eq_sum_vecMulVec
    {ι : Type*} [Fintype ι]
    {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (v : ι → (Fin d' × Fin d) → ℂ)
    (hchoi : choiMatrix T = ∑ m : ι, Matrix.vecMulVec (v m) (star (v m))) :
    ∃ K : ι → Matrix (Fin d') (Fin d) ℂ, ∀ X, T X = ∑ m : ι, K m * X * (K m)ᴴ :=
  ⟨krausOfChoiDecomp (d := d) v, krausOfChoiDecomp_spec (T := T) v hchoi⟩

/-- **Complete-positivity clause** (Wolf, Proposition 2.1): a linear map
`T : M_d(ℂ) → M_{d'}(ℂ)` is completely positive — here in the rectangular
Kraus form `IsCPMap`, matching Wolf, Theorem 2.1 — if and only if its Choi
matrix is positive semidefinite. -/
theorem isCPMap_iff_choiMatrix_posSemidef
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) :
    IsCPMap T ↔ (choiMatrix T).PosSemidef := by
  constructor
  · rintro ⟨r, K, hK⟩
    exact choiMatrix_of_kraus_posSemidef K T hK
  · intro hτ
    classical
    obtain ⟨r, v, hchoi⟩ := (Matrix.posSemidef_iff_eq_sum_vecMulVec).mp hτ
    obtain ⟨K, hK⟩ :=
      exists_kraus_of_choiMatrix_eq_sum_vecMulVec (T := T) (ι := Fin r) v hchoi
    exact ⟨r, K, hK⟩

/-- Surjectivity of the Choi assignment on positive semidefinite operators:
every PSD `τ` on `ℂ^{d'} ⊗ ℂ^d` is the Choi matrix of a completely positive
map (Wolf, Proposition 2.1, proof: surjectivity of `T ↦ τ`). -/
theorem exists_isCPMap_of_posSemidef
    {τ : Matrix (Fin d' × Fin d) (Fin d' × Fin d) ℂ}
    (hτ : τ.PosSemidef) :
    ∃ T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ,
      IsCPMap T ∧ choiMatrix T = τ := by
  refine ⟨mapOfChoiMatrix τ, ?_, choiMatrix_mapOfChoiMatrix τ⟩
  rw [isCPMap_iff_choiMatrix_posSemidef, choiMatrix_mapOfChoiMatrix]
  exact hτ

end CPCorrespondence

/-! ### Hermiticity correspondence -/

/-- **Hermiticity clause** (Wolf, Proposition 2.1): the Choi matrix is
Hermitian if and only if `T(B†) = T(B)†` for all `B ∈ M_d`. -/
theorem choiMatrix_isHermitian_iff_hermiticityPreserving
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) :
    (choiMatrix T).IsHermitian ↔
      (∀ B : Matrix (Fin d) (Fin d) ℂ, T (Bᴴ) = (T B)ᴴ) := by
  have hstar (x : ℂ) : star ((d : ℂ)⁻¹ * x) = (d : ℂ)⁻¹ * star x := by simp
  constructor
  · intro hτ B
    have h (i j : Fin d) : T (Matrix.single j i 1) = (T (Matrix.single i j 1))ᴴ := by
      ext a b
      have hd : (d : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (Fin.pos i).ne')
      have h := hτ.apply (a, j) (b, i)
      rw [choiMatrix_apply_single, choiMatrix_apply_single, hstar] at h
      exact (mul_left_cancel₀ hd h).symm
    induction B using Matrix.induction_on' with
    | h_zero => simp
    | h_add p q hp hq => simp only [conjTranspose_add, map_add, hp, hq]
    | h_std_basis i j z =>
      rw [← mul_one z, ← smul_eq_mul, ← Matrix.smul_single, conjTranspose_smul,
        conjTranspose_single, star_one, map_smul, map_smul, h, conjTranspose_smul]
  · intro hT
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [conjTranspose_apply, choiMatrix_apply_single, choiMatrix_apply_single, hstar,
      ← conjTranspose_apply, ← hT, conjTranspose_single, star_one]

/-! ### Partial traces of the Choi matrix -/

section PartialTraceClauses

/-- The trace-pairing adjoint of `T` fixes the identity if and only if `T`
preserves the trace. -/
theorem traceAdjointMap_one_eq_one_iff_tracePreserving
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) :
    Matrix.traceAdjointMap T 1 = 1 ↔ IsTracePreservingMap T := by
  constructor
  · intro h X
    have h1 : (T X).trace = ((Matrix.traceAdjointMap T 1) * X).trace := by
      rw [Matrix.trace_traceAdjointMap_mul, Matrix.one_mul]
    rw [h1, h, Matrix.one_mul]
  · intro h
    apply (Matrix.ext_iff_trace_mul_right).2
    intro N
    rw [Matrix.trace_traceAdjointMap_mul, Matrix.one_mul, h N, Matrix.one_mul]

/-- **Right partial trace of the Choi matrix** (Wolf, Proposition 2.1,
unitality clause): tracing the input factor gives

  `tr_B(τ) = T(𝟙)/d`. -/
theorem traceRight_choiMatrix
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) :
    Matrix.partialTraceRight (choiMatrix T) = (1 / (d : ℂ)) • T 1 := by
  ext i j
  simp only [Matrix.partialTraceRight_apply, choiMatrix_apply_single, ← Finset.mul_sum]
  rw [← Matrix.sum_apply, ← map_sum, Matrix.sum_single_eq_diagonal, Matrix.diagonal_one, one_div,
    Matrix.smul_apply, smul_eq_mul]

/-- **Unitality clause** (Wolf, Proposition 2.1): `T(𝟙) = 𝟙` if and only if
`tr_B(τ) = 𝟙_{d'}/d`. -/
theorem unital_iff_traceRight_choiMatrix [NeZero d]
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) :
    T 1 = 1 ↔ Matrix.partialTraceRight (choiMatrix T) =
      (1 / (d : ℂ)) • (1 : Matrix (Fin d') (Fin d') ℂ) := by
  rw [traceRight_choiMatrix]
  exact (smul_right_injective _ (one_div_ne_zero (NeZero.ne (d : ℂ)))).eq_iff.symm

/-- **Left partial trace of the Choi matrix** (Wolf, Proposition 2.1,
trace-preservation clause): tracing the output factor gives

  `tr_A(τ) = (T*(𝟙))ᵀ/d`

where `T*` is the trace-pairing adjoint. -/
theorem traceLeft_choiMatrix
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) :
    Matrix.partialTraceLeft (choiMatrix T) =
      (1 / (d : ℂ)) • (Matrix.traceAdjointMap T 1).transpose := by
  ext i j
  have h := Matrix.trace_traceAdjointMap_mul T 1 (Matrix.single i j (1 : ℂ))
  rw [Matrix.trace_mul_single, Matrix.one_mul, MulOpposite.op_one, one_smul] at h
  simp only [Matrix.partialTraceLeft_apply, choiMatrix_apply_single, ← Finset.mul_sum]
  rw [one_div, Matrix.smul_apply, transpose_apply, h, smul_eq_mul]
  rfl

/-- **Trace-preservation clause** (Wolf, Proposition 2.1): `T` preserves the
trace — equivalently `T*(𝟙) = 𝟙` — if and only if `tr_A(τ) = 𝟙_d/d`. -/
theorem tracePreserving_iff_traceLeft_choiMatrix
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) :
    IsTracePreservingMap T ↔
      Matrix.partialTraceLeft (choiMatrix T) =
        (1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [traceLeft_choiMatrix, ← traceAdjointMap_one_eq_one_iff_tracePreserving]
  rcases d.eq_zero_or_pos with rfl | hd
  · exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · rw [(smul_right_injective _ (one_div_ne_zero (Nat.cast_ne_zero.2 hd.ne'))).eq_iff,
      transpose_eq_one]

/-- **Normalization clause** (Wolf, Proposition 2.1):
`tr(τ) = tr(T*(𝟙))/d`. -/
theorem trace_choiMatrix
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) :
    (choiMatrix T).trace = (1 / (d : ℂ)) * (Matrix.traceAdjointMap T 1).trace := by
  rw [← Matrix.trace_partialTraceLeft, traceLeft_choiMatrix, Matrix.trace_smul,
    Matrix.trace_transpose, smul_eq_mul]

/-- For a trace-preserving map `T : M_d(ℂ) → M_{d'}(ℂ)` with `d ≠ 0`,
the Choi matrix has unit trace: `tr(τ) = 1`. -/
theorem trace_choiMatrix_of_tracePreserving [NeZero d]
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ)
    (htp : IsTracePreservingMap T) :
    (choiMatrix T).trace = 1 := by
  rw [trace_choiMatrix, (traceAdjointMap_one_eq_one_iff_tracePreserving T).2 htp]
  simp [Matrix.trace_one, NeZero.ne d]

private theorem exists_smul_eq_smul_one_iff {n : Type*} [DecidableEq n] {c₀ : ℂ} (hc : c₀ ≠ 0)
    (M : Matrix n n ℂ) : (∃ c : ℂ, c₀ • M = c • 1) ↔ ∃ c : ℂ, M = c • 1 :=
  ⟨fun ⟨c, h⟩ ↦ ⟨c₀⁻¹ * c, by rw [← smul_smul, ← h, inv_smul_smul₀ hc]⟩,
    fun ⟨c, h⟩ ↦ ⟨c₀ * c, by rw [h, smul_smul]⟩⟩

/-- **Doubly-stochastic clause** (Wolf, Proposition 2.1): `T(𝟙) ∝ 𝟙` and
`T*(𝟙) ∝ 𝟙` if and only if `tr_A(τ) ∝ 𝟙` and `tr_B(τ) ∝ 𝟙`. -/
theorem doublyStochastic_iff_partialTraces_proportional [NeZero d]
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) :
    ((∃ c : ℂ, T 1 = c • (1 : Matrix (Fin d') (Fin d') ℂ)) ∧
      (∃ c : ℂ, Matrix.traceAdjointMap T 1 =
        c • (1 : Matrix (Fin d) (Fin d) ℂ))) ↔
    ((∃ c : ℂ, Matrix.partialTraceRight (choiMatrix T) =
        c • (1 : Matrix (Fin d') (Fin d') ℂ)) ∧
      (∃ c : ℂ, Matrix.partialTraceLeft (choiMatrix T) =
        c • (1 : Matrix (Fin d) (Fin d) ℂ))) := by
  have hd : (1 / (d : ℂ)) ≠ 0 := one_div_ne_zero (NeZero.ne (d : ℂ))
  rw [traceRight_choiMatrix, traceLeft_choiMatrix, exists_smul_eq_smul_one_iff hd,
    exists_smul_eq_smul_one_iff hd]
  refine and_congr_right' (exists_congr fun c ↦ ?_)
  rw [← transpose_inj, transpose_smul, transpose_one]

end PartialTraceClauses

end ChoiRectangular
