/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QICLean.Init.EmptyIndex
public import Mathlib.LinearAlgebra.Complex.Module
public import QICLean.Analysis.FunctionalCalculus.TraceCFC
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# Spectral decomposition lemmas for complex matrices

This file collects channel-agnostic linear-algebra lemmas that relate a complex
matrix to outer-product sums over its spectral data.

## Main results

* `Matrix.PosSemidef.exists_compact_spectral_isometry` — an isometric
  diagonal factorization indexed by the matrix rank;
  `Matrix.PosSemidef.exists_eq_mul_conjTranspose_of_rank_eq` — a factorization \(E E^\dagger\)
  with as many columns as the rank.
* `Matrix.trace_eq_sum_spectral_weights` — the trace of an isometric
  diagonal factorization.
* `Matrix.PosSemidef.eq_sum_vecMulVec_nonzero_eigs` — a positive semidefinite
  matrix equals the sum of the rank-one outer products from its nonzero
  eigenvalues and eigenvectors.
* `Matrix.PosSemidef.eq_sum_eigenvalue_smul_eigenprojector` — the weighted
  spectral decomposition into unit rank-one eigenprojectors.
* `Matrix.exists_unitary_diagonal_of_commute`: simultaneous diagonalization of commuting Hermitian
  matrices.
* `Matrix.IsHermitian.toEuclideanCLM_eigenvectorBasis`: hermitian eigenvectors in Euclidean space.

## Implementation notes

The compact rank indexing is adapted from `LionSR/TNLean`,
`TNLean/Algebra/KrausMarginalCoupling.lean`, commit
`6c340a425319a5438853fca437da18cd0a22450a`, with an isometric matrix
factorization in place of individual unit-vector identities.
-/

@[expose] public section

section MatrixSpectralDecomp

section MatrixSpectralDecomp

open scoped Matrix ComplexOrder
open Matrix Finset BigOperators

namespace Matrix

/-- The weighted spectral decomposition of a positive semidefinite matrix into
rank-one projectors onto the unit eigenvectors. -/
theorem PosSemidef.eq_sum_eigenvalue_smul_eigenprojector
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) :
    A = ∑ i : n, (hA.1.eigenvalues i : ℂ) •
      Matrix.vecMulVec (fun p => hA.1.eigenvectorUnitary p i)
        (fun p => star (hA.1.eigenvectorUnitary p i)) := by
  ext p q
  conv_lhs => rw [IsHermitian.spectral_form hA.1]
  simp only [Matrix.mul_apply (M := _ * _), mul_diagonal, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A positive semidefinite matrix equals the sum of the rank-one outer
products coming from its nonzero eigenvalues and eigenvectors. -/
theorem PosSemidef.eq_sum_vecMulVec_nonzero_eigs
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hApsd : A.PosSemidef) :
    A =
      ∑ i : {j // hApsd.1.eigenvalues j ≠ 0},
        Matrix.vecMulVec
          (fun p : n =>
            ((Real.sqrt (hApsd.1.eigenvalues i.val) : ℂ)) *
              hApsd.1.eigenvectorUnitary p i.val)
          (fun p : n =>
            star (((Real.sqrt (hApsd.1.eigenvalues i.val) : ℂ)) *
              hApsd.1.eigenvectorUnitary p i.val)) := by
  refine hApsd.eq_sum_eigenvalue_smul_eigenprojector.trans (Fintype.sum_of_injective Subtype.val
    Subtype.val_injective _ _ (fun i hi ↦ ?_) fun i ↦ ?_).symm
  · have h : hApsd.1.eigenvalues i = 0 := by simpa using hi
    rw [h, Complex.ofReal_zero, zero_smul]
  · ext p q
    have h : (√(hApsd.1.eigenvalues i) : ℂ) * √(hApsd.1.eigenvalues i) =
        hApsd.1.eigenvalues i := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hApsd.eigenvalues_nonneg i)]
    simp only [vecMulVec_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_apply, smul_eq_mul, ← h]
    ring

/-- A positive semidefinite matrix has an isometric spectral factorization
indexed by its rank, with strictly positive diagonal weights. -/
theorem PosSemidef.exists_compact_spectral_isometry {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ (a : Fin A.rank → ℝ) (U : Matrix n (Fin A.rank) ℂ),
      (∀ i, 0 < a i) ∧ Uᴴ * U = 1 ∧
      A = U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ := by
  classical
  let e : Fin A.rank ≃ {j : n // hA.isHermitian.eigenvalues j ≠ 0} :=
    Fintype.equivOfCardEq (by simp [hA.isHermitian.rank_eq_card_non_zero_eigs])
  let V : Matrix n n ℂ := hA.1.eigenvectorUnitary
  refine ⟨fun i ↦ hA.isHermitian.eigenvalues (e i), V.submatrix id fun i ↦ (e i).val,
    fun i ↦ (hA.eigenvalues_nonneg (e i)).lt_of_ne (e i).property.symm, ?_, ?_⟩
  · ext i j
    simpa only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
      Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq, submatrix_apply, id_eq] using
      congrFun₂ (Unitary.coe_star_mul_self hA.1.eigenvectorUnitary) (e i) (e j)
  · ext p q
    conv_lhs => rw [hA.eq_sum_eigenvalue_smul_eigenprojector]
    simp only [Matrix.mul_apply (M := _ * _), mul_diagonal, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul, conjTranspose_apply, submatrix_apply, id_eq]
    refine (Fintype.sum_of_injective (fun i ↦ (e i).val)
      (Subtype.val_injective.comp e.injective) _ _ (fun j hj ↦ ?_) fun _ ↦ by ring).symm
    have h : hA.1.eigenvalues j = 0 := by
      by_contra h
      exact hj ⟨e.symm ⟨j, h⟩, by simp⟩
    rw [h, Complex.ofReal_zero, zero_mul]

/-- A positive semidefinite matrix \(A\) of rank \(r\) is \(E E^\dagger\) for a matrix \(E\) with
\(r\) columns. -/
theorem PosSemidef.exists_eq_mul_conjTranspose_of_rank_eq {n : Type*} [Finite n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {r : ℕ} (hr : A.rank = r) :
    ∃ E : Matrix n (Fin r) ℂ, A = E * Eᴴ := by
  have := Fintype.ofFinite n
  subst hr
  obtain ⟨a, U, ha, _, h⟩ := hA.exists_compact_spectral_isometry
  refine ⟨U * diagonal fun i ↦ ((Real.sqrt (a i) : ℝ) : ℂ), ?_⟩
  have hsq : (diagonal fun i ↦ ((Real.sqrt (a i) : ℝ) : ℂ)) *
      (diagonal fun i ↦ ((Real.sqrt (a i) : ℝ) : ℂ))ᴴ = diagonal fun i ↦ (a i : ℂ) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    ext i
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (ha i).le]
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Uᴴ, hsq, ← Matrix.mul_assoc]
  exact h

/-- The trace of an isometric diagonal factorization is the sum of its
real spectral weights, including the rank-zero case. -/
theorem trace_eq_sum_spectral_weights {n : Type*} [Fintype n]
    {r : ℕ} (U : Matrix n (Fin r) ℂ) (hU : Uᴴ * U = 1)
    (a : Fin r → ℝ) :
    (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ).trace =
      ((∑ i, a i : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
  simp only [Complex.ofReal_sum]

end Matrix

end MatrixSpectralDecomp

section CommutingHermitian

/-!
## Simultaneous diagonalization of commuting Hermitian matrices

Two commuting Hermitian matrices `A, B` have a common orthonormal eigenbasis: there is a
unitary `U` and real vectors `a, b` with `A = U diag(a) U*` and `B = U diag(b) U*`. The basis
is collected from orthonormal bases of the nonzero joint eigenspaces.

### Main results

* `Matrix.exists_unitary_diagonal_of_commute`.
* `Matrix.exists_unitary_diagonal_of_commute_conjTranspose`, for families commuting with each
  other's adjoints; for one matrix, the diagonalization of a normal matrix.

### References

* Two-dimensional area-law manuscript (September 24, 2026), proof of Lemma 3.2
  (`lem:initial-buffer`), `02-initial.tex`, line 383: "In a common eigenbasis …".

Independently written; no upstream Lean proof text is reused.
-/

open Module.End

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A finite family of pairwise commuting Hermitian matrices is diagonal in a common
orthonormal basis. The labels of the real diagonals need not be distinct. -/
theorem exists_unitary_diagonal_of_pairwise_commute {ι : Type*} [Finite ι]
    (A : ι → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian)
    (hAB : ∀ i j, Commute (A i) (A j)) :
    ∃ (U : Matrix n n ℂ) (c : ι → n → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ i, A i = U * diagonal (fun j ↦ (c i j : ℂ)) * Uᴴ := by
  classical
  let T (i : ι) := toEuclideanLin (A i)
  have hT (i : ι) : (T i).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (hA i)
  have hcomm : Pairwise (fun i j ↦ Commute (T i) (T j)) := by
    intro i j _
    change T i * T j = T j * T i
    ext v k
    simp [T, toLpLin_apply, mulVec_mulVec, (hAB i j).eq]
  let V (c : ι → ℂ) : Submodule ℂ (EuclideanSpace ℂ n) := ⨅ i, eigenspace (T i) (c i)
  have hint : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hT hcomm
  have hint' := (DirectSum.isInternal_ne_bot_iff (A := V)).mpr hint
  have hfin : Set.Finite {c : ι → ℂ | V c ≠ ⊥} := by
    apply (Set.Finite.pi' (fun i ↦ Module.End.finite_hasEigenvalue (T i))).subset
    intro c hc i
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
    exact hasEigenvalue_of_hasEigenvector
      ⟨(Submodule.mem_iInf (fun j ↦ eigenspace (T j) (c j))).mp hv i, hv0⟩
  let : Fintype {c : ι → ℂ // V c ≠ ⊥} := hfin.fintype
  have hortho := (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT).comp
    (Subtype.val_injective (p := fun c ↦ V c ≠ ⊥))
  have hn : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  set b₀ := hint'.subordinateOrthonormalBasis hn hortho
  set e := Fintype.equivFin n
  set b := b₀.reindex e.symm
  let idx (j : n) := hint'.subordinateOrthonormalBasisIndex hn (e j) hortho
  have hmem (j : n) : b j ∈ V (idx j) := by
    simpa [b, idx] using hint'.subordinateOrthonormalBasis_subordinate hn (e j) hortho
  have hev (i : ι) (j : n) : b j ∈ eigenspace (T i) ((idx j).val i) :=
    (Submodule.mem_iInf (fun k ↦ eigenspace (T k) ((idx j).val k))).mp (hmem j) i
  have hreal (i : ι) (j : n) : (((idx j).val i).re : ℂ) = (idx j).val i := by
    have h := (hT i).conj_eigenvalue_eq_self
      (hasEigenvalue_of_hasEigenvector ⟨hev i j, b.orthonormal.ne_zero j⟩)
    exact Complex.conj_eq_iff_re.mp h
  set U := (EuclideanSpace.basisFun n ℂ).toBasis.toMatrix b.toBasis
  have hUu := (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary b
  rw [mem_unitaryGroup_iff'] at hUu
  have hUu' : U * Uᴴ = 1 := mul_eq_one_comm.mp hUu
  have hU : ∀ i j, U i j = b j i := fun i j ↦ by
    simp [U, Module.Basis.toMatrix_apply]
  -- The matrix of a common eigenbasis intertwines each matrix with its diagonal form.
  have hcol : ∀ (T : Matrix n n ℂ) (c : n → ℂ), (∀ j, toEuclideanLin T (b j) = c j • b j) →
      T = U * diagonal c * Uᴴ := by
    intro T c hT
    have hTU : T * U = U * diagonal c := by
      ext i j
      have h := congrArg (fun v : EuclideanSpace ℂ n ↦ v i) (hT j)
      simp only [toLpLin_apply, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply, mulVec,
        dotProduct] at h
      rw [mul_diagonal, Matrix.mul_apply, hU]
      simp only [hU]
      rw [h, mul_comm]
    calc T = T * (U * Uᴴ) := by rw [hUu', Matrix.mul_one]
      _ = U * diagonal c * Uᴴ := by rw [← Matrix.mul_assoc, hTU]
  refine ⟨U, fun i j ↦ ((idx j).val i).re, hUu, hUu', fun i ↦ hcol (A i) _ fun j ↦ ?_⟩
  rw [hreal]
  exact mem_eigenspace_iff.mp (hev i j)

/-- Two commuting Hermitian matrices have a common orthonormal eigenbasis. -/
theorem exists_unitary_diagonal_of_commute {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hAB : A * B = B * A) :
    ∃ (U : Matrix n n ℂ) (a b : n → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      A = U * diagonal (fun i ↦ (a i : ℂ)) * Uᴴ ∧ B = U * diagonal (fun i ↦ (b i : ℂ)) * Uᴴ := by
  let F : Bool → Matrix n n ℂ := fun b ↦ if b then B else A
  have hF (b : Bool) : (F b).IsHermitian := by
    cases b
    · exact hA
    · exact hB
  have hcomm (i j : Bool) : Commute (F i) (F j) := by
    cases i <;> cases j
    · exact Commute.refl _
    · exact hAB
    · exact hAB.symm
    · exact Commute.refl _
  obtain ⟨U, c, hU, hU', hdiag⟩ := exists_unitary_diagonal_of_pairwise_commute F hF hcomm
  exact ⟨U, c false, c true, hU, hU', hdiag false, hdiag true⟩

open scoped ComplexStarModule in
/-- A finite family of matrices commuting with each other and with each other's adjoints is
diagonal in a common orthonormal basis. For one matrix this is the diagonalization of a normal
matrix. -/
theorem exists_unitary_diagonal_of_commute_conjTranspose {ι : Type*} [Finite ι]
    (A : ι → Matrix n n ℂ) (hA : ∀ i j, Commute (A i) (A j))
    (hA' : ∀ i j, Commute (A i) (A j)ᴴ) :
    ∃ (U : Matrix n n ℂ) (c : ι → n → ℂ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ i, A i = U * diagonal (c i) * Uᴴ := by
  let H (p : ι × Bool) : selfAdjoint (Matrix n n ℂ) := if p.2 then ℜ (A p.1) else ℑ (A p.1)
  have hcomm {i : ι} {B : Matrix n n ℂ} (h : Commute (A i) B) (h' : Commute (A i)ᴴ B)
      (b : Bool) : Commute (H (i, b) : Matrix n n ℂ) B := by
    cases b
    · change Commute (ℑ (A i) : Matrix n n ℂ) B
      rw [imaginaryPart_apply_coe]
      exact ((h.sub_left h').smul_left _).smul_left _
    · change Commute (ℜ (A i) : Matrix n n ℂ) B
      rw [realPart_apply_coe]
      exact (h.add_left h').smul_left _
  obtain ⟨U, a, hU, hU', h⟩ := exists_unitary_diagonal_of_pairwise_commute
    (fun p ↦ (H p : Matrix n n ℂ)) (fun p ↦ (H p).property) fun p q ↦
      hcomm (hcomm (hA q.1 p.1) (hA' p.1 q.1).symm q.2).symm
        (hcomm (hA' q.1 p.1) (commute_star_star.2 (hA q.1 p.1)) q.2).symm p.2
  refine ⟨U, fun i k ↦ a (i, true) k + Complex.I * a (i, false) k, hU, hU', fun i ↦ ?_⟩
  have h1 : (ℜ (A i) : Matrix n n ℂ) = _ := h (i, true)
  have h2 : (ℑ (A i) : Matrix n n ℂ) = _ := h (i, false)
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart (A i), h1, h2]
  rw [← smul_mul_assoc, ← mul_smul_comm, ← add_mul, ← mul_add, ← diagonal_smul, diagonal_add]
  rfl

end Matrix

end CommutingHermitian

end MatrixSpectralDecomp

section EuclideanEigenvectorBasis

/-!
## Hermitian eigenvectors in Euclidean space

The finite-dimensional spectral theorem gives an orthonormal eigenbasis of
a Hermitian matrix. Its eigenvector equation is stated here for the
continuous linear action on Euclidean space. This is the Euclidean form of
`Matrix.IsHermitian.mulVec_eigenvectorBasis` in Mathlib's
`Analysis/Matrix/Spectrum.lean`; it supplies the spectral coordinates used
in ALVV, arXiv:1602.08828v2, Lemma `lem:hard-trunc`, lines 955–968.
-/

namespace Matrix.IsHermitian

/-- A Hermitian matrix acts diagonally on its chosen Euclidean eigenbasis.
This is Mathlib's spectral-theorem identity
`Matrix.IsHermitian.mulVec_eigenvectorBasis`, expressed as a continuous
linear map on Euclidean space. It is used in the low-energy comparisons
of ALVV, arXiv:1602.08828v2, Lemma `lem:hard-trunc`, lines 955–968. -/
theorem toEuclideanCLM_eigenvectorBasis
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (j : n) :
    Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := n) A (hA.eigenvectorBasis j) =
      (hA.eigenvalues j : 𝕜) • hA.eigenvectorBasis j := by
  apply WithLp.ofLp_injective 2
  simpa only [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul,
    RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hA.mulVec_eigenvectorBasis j

end Matrix.IsHermitian

end EuclideanEigenvectorBasis
