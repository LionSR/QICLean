/-
Copyright (c) 2026 Sirui Lu and QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import QICLean.Spectral.Jordan.BlockDirectSum
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Tactic.NoncommRing

/-!
# Operator-norm comparison under similarity and unitary Schur triangularization

This file formalizes the basis-level comparison used in Wolf's Equation
(8.108) and the finite-dimensional complex Schur decomposition needed for
Wolf's proof of Equation (8.111). It deliberately keeps a chosen invertible
similarity `A, B` explicit. Wolf defines the Jordan condition number `κ_T` as
an infimum over all Jordan bases. `QICLean.Spectral.Jordan.ConditionNumber`
supplies the limiting comparison when a common Jordan-power norm has been
established.

Source: Wolf (2012), Chapter 8, Equations (8.108) and (8.111), local source
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 1247--1254.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An invertible change of basis has condition factor at least one. -/
theorem one_le_l2_opNorm_mul_of_mul_eq_one [Nonempty ι] (P Q : Matrix ι ι ℂ) (hPQ : P * Q = 1) :
    1 ≤ ‖P‖ * ‖Q‖ := by
  simpa only [hPQ, norm_one] using l2_opNorm_mul P Q

/-- Equation (8.108) for one chosen similarity `X = A J A⁻¹`, with the
inverse supplied as `B`.

No Jordan-normal-form existence or minimization of the condition factor is
assumed here. -/
theorem l2_opNorm_pow_similarity_bounds [Nonempty ι]
    (A B J X : Matrix ι ι ℂ)
    (hAB : A * B = 1) (hBA : B * A = 1) (hX : X = A * J * B) (n : ℕ) :
    (‖A‖ * ‖B‖)⁻¹ * ‖J ^ n‖ ≤ ‖X ^ n‖ ∧
      ‖X ^ n‖ ≤ (‖A‖ * ‖B‖) * ‖J ^ n‖ := by
  have hcond : 0 < ‖A‖ * ‖B‖ :=
    zero_lt_one.trans_le (one_le_l2_opNorm_mul_of_mul_eq_one A B hAB)
  have hpow : X ^ n = A * J ^ n * B := by
    induction n with
    | zero => simpa only [pow_zero, Matrix.mul_one] using hAB.symm
    | succ n ih =>
        rw [pow_succ, ih, hX, pow_succ]
        calc
          A * J ^ n * B * (A * J * B) = A * J ^ n * (B * A) * J * B := by
            simp only [Matrix.mul_assoc]
          _ = A * (J ^ n * J) * B := by
            rw [hBA]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hpow' : J ^ n = B * X ^ n * A := by
    rw [hpow]
    symm
    calc
      B * (A * J ^ n * B) * A = (B * A) * J ^ n * (B * A) := by
        simp only [Matrix.mul_assoc]
      _ = J ^ n := by rw [hBA, Matrix.one_mul, Matrix.mul_one]
  constructor
  · have hle : ‖J ^ n‖ ≤ (‖A‖ * ‖B‖) * ‖X ^ n‖ := by
      calc
        ‖J ^ n‖ = ‖B * X ^ n * A‖ := by rw [hpow']
        _ ≤ ‖B * X ^ n‖ * ‖A‖ := l2_opNorm_mul _ _
        _ ≤ (‖B‖ * ‖X ^ n‖) * ‖A‖ := by
          gcongr
          exact l2_opNorm_mul _ _
        _ = (‖A‖ * ‖B‖) * ‖X ^ n‖ := by ring
    exact (inv_mul_le_iff₀ hcond).2 hle
  · rw [hpow]
    calc
      ‖A * J ^ n * B‖ ≤ ‖A * J ^ n‖ * ‖B‖ := l2_opNorm_mul _ _
      _ ≤ (‖A‖ * ‖J ^ n‖) * ‖B‖ := by
        gcongr
        exact l2_opNorm_mul _ _
      _ = (‖A‖ * ‖B‖) * ‖J ^ n‖ := by ring

/-- Polynomial-exponential scaling after an explicit similarity to a finite
sum of genuine Jordan blocks. The upper bound holds at every positive
exponent and the printed lower constant holds from `d - 1` onward.

**Scope restriction:** this constructs the constants for supplied block data
and a chosen similarity, not for an arbitrary channel or its infimum. The
theorem for positive trace-preserving maps is
`IsPositiveMap.asymptotic_convergence_jordan`.
See `docs/paper-gaps/wolf_thm823_jordan_scaling_qualifications.tex`.
Source: Wolf Eqs. (8.106)--(8.108), lines 1226--1267. -/
theorem exists_pos_pow_similarity_jordanBlockDirectSum_bounds
    {β : Type*} [Fintype β] [DecidableEq β]
    (D : β → ℕ) [∀ i, NeZero (D i)] (a : β → ℂ) (k : β)
    (hmod : ∀ i, ‖a i‖ ≤ ‖a k‖)
    (hdim : ∀ i, ‖a i‖ = ‖a k‖ → D i ≤ D k)
    (hk0 : 0 < ‖a k‖) (hk1 : ‖a k‖ ≤ 1)
    (P Q X : Matrix (Σ i, Fin (D i)) (Σ i, Fin (D i)) ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hX : X = P * jordanBlockDirectSum D a * Q) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      (∀ n : ℕ, 0 < n → ‖X ^ n‖ ≤ C₂ * ‖a k‖ ^ n * (n : ℝ) ^ (D k - 1)) ∧
      ∀ n : ℕ, D k - 1 ≤ n →
        (‖P‖ * ‖Q‖)⁻¹ * ((‖a k‖ * (D k - 1 : ℕ))⁻¹) ^ (D k - 1) *
          ‖a k‖ ^ n * (n : ℝ) ^ (D k - 1) ≤ ‖X ^ n‖ := by
  have : Nonempty (Σ i, Fin (D i)) := ⟨⟨k, 0⟩⟩
  have hc : 0 < ‖P‖ * ‖Q‖ :=
    zero_lt_one.trans_le (one_le_l2_opNorm_mul_of_mul_eq_one P Q hPQ)
  obtain ⟨C, hC, hupper⟩ :=
    exists_pos_jordanBlockDirectSum_pow_le_polynomial D a k hmod hdim hk0 hk1
  refine ⟨(‖P‖ * ‖Q‖) * C, mul_pos hc hC, ?_, ?_⟩
  · intro n hn
    have hb := (l2_opNorm_pow_similarity_bounds P Q _ X hPQ hQP hX n).2
    exact hb.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hupper n hn) hc.le)
  · intro n hn
    have hb := (l2_opNorm_pow_similarity_bounds P Q _ X hPQ hQP hX n).1
    refine le_trans ?_ hb
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (le_l2_opNorm_jordanBlockDirectSum_pow_polynomial D a k hk0 n hn)
      (inv_nonneg.mpr hc.le)

/-- Zero maximal modulus after a supplied Jordan similarity gives exact
vanishing from the largest block dimension onward. It does not imply
vanishing at earlier positive exponents.
Source qualification: Wolf Eq. (8.107), documented in
`docs/paper-gaps/wolf_thm823_jordan_scaling_qualifications.tex`. -/
theorem pow_eq_zero_of_similarity_jordanBlockDirectSum_maximal_zero
    {β : Type*} [Fintype β] [DecidableEq β]
    (D : β → ℕ) [∀ i, NeZero (D i)] (a : β → ℂ) (k : β)
    (hmod : ∀ i, ‖a i‖ ≤ ‖a k‖)
    (hdim : ∀ i, ‖a i‖ = ‖a k‖ → D i ≤ D k) (hk0 : ‖a k‖ = 0)
    (P Q X : Matrix (Σ i, Fin (D i)) (Σ i, Fin (D i)) ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hX : X = P * jordanBlockDirectSum D a * Q) (n : ℕ) (hn : D k ≤ n) :
    X ^ n = 0 := by
  have : Nonempty (Σ i, Fin (D i)) := ⟨⟨k, 0⟩⟩
  have hb := (l2_opNorm_pow_similarity_bounds P Q _ X hPQ hQP hX n).2
  rw [jordanBlockDirectSum_pow_eq_zero_of_maximal_zero D a k hmod hdim hk0 n hn,
    norm_zero, mul_zero] at hb
  exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))

end Matrix

section UnitarySchurTriangularization

open Module
open scoped ComplexConjugate InnerProductSpace Matrix

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

private theorem exists_orthonormalBasis_toMatrix_isUpperTriangular_aux
    (n : ℕ) (hn : finrank ℂ E = n) (T : Module.End ℂ E) :
    ∃ b : OrthonormalBasis (Fin n) ℂ E,
      (LinearMap.toMatrix b.toBasis b.toBasis T).IsUpperTriangular := by
  induction n using Nat.strong_induction_on generalizing E with
  | ind n ih =>
      rcases n with _ | n
      · let b := (stdOrthonormalBasis ℂ E).reindex (finCongr hn)
        refine ⟨b, ?_⟩
        intro i
        exact Fin.elim0 i
      · let _ : Nontrivial E := finrank_pos_iff.mp (by
          rw [hn]
          exact Nat.zero_lt_succ n)
        obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T.adjoint
        obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
        have hv0 : v ≠ 0 := hv.2
        let K : Submodule ℂ E := (ℂ ∙ v)ᗮ
        have hK_invariant : ∀ x ∈ K, T x ∈ K := by
          intro x hx
          change x ∈ (ℂ ∙ v)ᗮ at hx
          change T x ∈ (ℂ ∙ v)ᗮ
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hx ⊢
          rw [← T.adjoint_inner_right, hv.apply_eq_smul, inner_smul_right, hx, mul_zero]
        let T_K : Module.End ℂ K := T.restrict hK_invariant
        let _ : Fact (finrank ℂ E = n + 1) := ⟨hn⟩
        have hKdim : finrank ℂ K = n := by
          simpa [K] using Submodule.finrank_orthogonal_span_singleton (n := n) hv0
        obtain ⟨bK, hbK⟩ := ih n (Nat.lt_succ_self n) hKdim T_K
        let w : E := (‖v‖⁻¹ : ℂ) • v
        let q : Fin (n + 1) → E := Fin.snoc (fun i ↦ (bK i : E)) w
        have hw_norm : ‖w‖ = 1 := by
          simpa [w] using norm_smul_inv_norm (𝕜 := ℂ) hv0
        have hq : Orthonormal ℂ q := by
          constructor
          · intro i
            cases i using Fin.lastCases with
            | last => simpa [q] using hw_norm
            | cast i =>
                simp only [q, Fin.snoc_castSucc]
                change ‖(bK i : E)‖ = 1
                simpa only [Submodule.norm_coe] using bK.norm_eq_one i
          · intro i j hij
            cases i using Fin.lastCases with
            | last =>
                cases j using Fin.lastCases with
                | last => exact (hij rfl).elim
                | cast j =>
                    have hj : ⟪v, (bK j : E)⟫_ℂ = 0 :=
                      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bK j).property
                    simp [q, w, inner_smul_left, hj]
            | cast i =>
                cases j using Fin.lastCases with
                | last =>
                    have hi : ⟪(bK i : E), v⟫_ℂ = 0 :=
                      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bK i).property
                    simp [q, w, inner_smul_right, hi]
                | cast j =>
                    have hij' : i ≠ j := by
                      intro h
                      apply hij
                      exact congrArg Fin.castSucc h
                    simpa [q] using bK.orthonormal.inner_eq_zero hij'
        let b : OrthonormalBasis (Fin (n + 1)) ℂ E := OrthonormalBasis.mk hq <|
          (hq.linearIndependent.span_eq_top_of_card_eq_finrank' (by simpa using hn.symm)).ge
        have hbq : ∀ i, b i = q i := fun i ↦ by simp [b]
        refine ⟨b, ?_⟩
        intro i j hji
        cases i using Fin.lastCases with
        | last =>
            cases j using Fin.lastCases with
            | last => exact (lt_irrefl _ hji).elim
            | cast j =>
                rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
                  OrthonormalBasis.repr_apply_apply, hbq]
                rw [show b.toBasis j.castSucc = b j.castSucc from rfl, hbq]
                have hTj : T (bK j : E) ∈ K := hK_invariant _ (bK j).property
                have hinner : ⟪w, T (bK j : E)⟫_ℂ = 0 := by
                  have : ⟪v, T (bK j : E)⟫_ℂ = 0 :=
                    Submodule.mem_orthogonal_singleton_iff_inner_right.mp hTj
                  simp [w, inner_smul_left, this]
                simpa [q] using hinner
        | cast i =>
            cases j using Fin.lastCases with
            | last => exact (not_lt_of_ge (Fin.le_last _) hji).elim
            | cast j =>
                have hji' : j < i := by simpa using hji
                have hzero := hbK hji'
                rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
                  OrthonormalBasis.repr_apply_apply, hbq]
                rw [show b.toBasis j.castSucc = b j.castSucc from rfl, hbq]
                rw [LinearMap.toMatrix_apply, bK.coe_toBasis_repr_apply,
                  OrthonormalBasis.repr_apply_apply] at hzero
                simpa [q, T_K, LinearMap.restrict_apply] using hzero

/-- A complex endomorphism admits an orthonormal basis in which its matrix is upper triangular.

The proof is the finite-dimensional Schur induction.  It includes the case
`finrank ℂ E = 0`; no nontriviality assumption on `E` is required. -/
theorem exists_orthonormalBasis_toMatrix_isUpperTriangular (T : Module.End ℂ E) :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E,
      (LinearMap.toMatrix b.toBasis b.toBasis T).IsUpperTriangular :=
  exists_orthonormalBasis_toMatrix_isUpperTriangular_aux (finrank ℂ E) rfl T

end LinearMap

namespace Matrix

/-- **Unitary Schur triangularization over the complex numbers.**

For every complex square matrix `A`, there is a unitary matrix `U` and an upper-triangular
matrix `R` such that `A = U * R * Uᴴ`.  The diagonal entries of `R` are exactly the eigenvalues
of `A`, with the statement expressed using `A.mulVecLin`.  The result includes `m = 0`. -/
theorem exists_unitary_schur_triangularization {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) :
    ∃ (U : Matrix.unitaryGroup (Fin m) ℂ)
        (R : Matrix (Fin m) (Fin m) ℂ),
      R.IsUpperTriangular ∧
      A = (U : Matrix (Fin m) (Fin m) ℂ) * R *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ ∧
      (∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z ↔ ∃ i : Fin m, R i i = z) := by
  let T : Module.End ℂ (EuclideanSpace ℂ (Fin m)) := A.toLpLin 2 2
  obtain ⟨b, hR⟩ := LinearMap.exists_orthonormalBasis_toMatrix_isUpperTriangular_aux
    m (by simpa only [Fintype.card_fin] using
      (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin m))) T
  let e : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)) :=
    EuclideanSpace.basisFun (Fin m) ℂ
  let R : Matrix (Fin m) (Fin m) ℂ := LinearMap.toMatrix b.toBasis b.toBasis T
  let U : Matrix.unitaryGroup (Fin m) ℂ :=
    ⟨e.toBasis.toMatrix b.toBasis, e.toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨U, R, hR, ?_, ?_⟩
  · have hUstar : (U : Matrix (Fin m) (Fin m) ℂ)ᴴ = b.toBasis.toMatrix e := by
      have hUb : (U : Matrix (Fin m) (Fin m) ℂ) * b.toBasis.toMatrix e = 1 := by
        change e.toBasis.toMatrix b.toBasis * b.toBasis.toMatrix e.toBasis = 1
        exact Module.Basis.toMatrix_mul_toMatrix_flip e.toBasis b.toBasis
      have hunit : (U : Matrix (Fin m) (Fin m) ℂ)ᴴ *
          (U : Matrix (Fin m) (Fin m) ℂ) = 1 := by
        simpa only [← Matrix.star_eq_conjTranspose] using
          (Matrix.mem_unitaryGroup_iff'.mp U.property)
      calc
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ =
            (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * 1 := (mul_one _).symm
        _ = (U : Matrix (Fin m) (Fin m) ℂ)ᴴ *
            ((U : Matrix (Fin m) (Fin m) ℂ) * b.toBasis.toMatrix e) := by rw [hUb]
        _ = ((U : Matrix (Fin m) (Fin m) ℂ)ᴴ *
            (U : Matrix (Fin m) (Fin m) ℂ)) * b.toBasis.toMatrix e :=
              (mul_assoc _ _ _).symm
        _ = b.toBasis.toMatrix e := by rw [hunit, one_mul]
    rw [hUstar]
    change A = e.toBasis.toMatrix b.toBasis * LinearMap.toMatrix b.toBasis b.toBasis T *
      b.toBasis.toMatrix e.toBasis
    have hchange :
        e.toBasis.toMatrix b.toBasis * LinearMap.toMatrix b.toBasis b.toBasis T *
            b.toBasis.toMatrix e.toBasis = LinearMap.toMatrix e.toBasis e.toBasis T :=
      basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
        (b := e.toBasis) (b' := b.toBasis) (c := e.toBasis) (c' := b.toBasis) (f := T)
    rw [hchange]
    simp [T, e, EuclideanSpace.basisFun_toBasis, Matrix.toLpLin_eq_toLin]
  · intro z
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]
    have hAchar : T.charpoly = A.charpoly := by
      simp [T, Matrix.toLpLin_eq_toLin, Matrix.charpoly_toLin]
    have hRchar : R.charpoly = T.charpoly := LinearMap.charpoly_toMatrix T b.toBasis
    rw [← hAchar, ← hRchar, Matrix.charpoly_of_isUpperTriangular R hR]
    rw [Polynomial.isRoot_prod]
    simp only [Finset.mem_univ, true_and, Polynomial.root_X_sub_C]

-- The theorem includes the empty complex matrix without a `Nonempty (Fin m)` hypothesis.
private example := exists_unitary_schur_triangularization
  (0 : Matrix (Fin 0) (Fin 0) ℂ)

-- The nilpotent two-dimensional Jordan block is a nonnormal test case.
private example := exists_unitary_schur_triangularization
  (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)

end Matrix

end UnitarySchurTriangularization
