/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Jordan.ConditionNumber
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.AdjoinRoot
import QICLean.Algebra.Module.CoordInner
import QICLean.Spectral.Jordan.BlockComparison

/-!
# Existence of complex Jordan normal form

Every finite-dimensional complex endomorphism admits a Jordan basis, so every
complex square matrix is similar to a normalized Jordan matrix in the sense of
`Matrix.IsJordanMatrix`.  In particular, the admissible family
`Matrix.jordanConditionFactors X` of Wolf's Jordan condition number is always
nonempty.

The proof applies the structure theorem for finitely generated torsion modules over a principal
ideal domain to `V` as a module over `ℂ[X]`, where `X` acts as the endomorphism. The module is a
direct sum of modules `ℂ[X] / (p ^ e)` with `p` irreducible, that is, `p` is associated to `X - a`
for some `a : ℂ`. The classes of `(X - a) ^ (e - 1 - j)` for `j < e` are a Jordan chain in this
summand.

## Main results

* `Module.End.exists_jordanBasis` — Jordan basis for any finite-dimensional
  complex endomorphism.
* `Module.End.exists_jordanBasis_of_isNilpotent` — for a nilpotent endomorphism all
  eigenvalues of the blocks are zero.
* `Matrix.exists_jordanNormalForm` — every complex square matrix is similar to
  a normalized Jordan matrix (`Matrix.IsJordanMatrix`).
* `Matrix.jordanConditionFactors_nonempty` — Wolf's admissible Jordan-basis
  family is always nonempty.
* `Matrix.one_le_jordanConditionNumber_of_nonempty` — on a nonzero space,
  `1 ≤ Matrix.jordanConditionNumber X` unconditionally.

## References

* Michael M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 8,
  lines 1221--1224 (`Notes/WolfNoteTexSource/ch08_distance_measures.tex`).
-/

@[expose] public section

noncomputable section

open Matrix Module
open scoped Matrix.Norms.L2Operator

/-! ### Jordan chains in the cyclic summands -/

section JordanBasis

open Polynomial DirectSum

/-- The classes of `(X - a)^(e-1-j)`, `j < e`, form a Jordan chain of `X` in `ℂ[X] / (p^e)`, where
`p` is an irreducible polynomial with root `a`. -/
private theorem exists_basis_quotient_irreducible_pow {p : ℂ[X]} (hp : Irreducible p) (e : ℕ) :
    ∃ (a : ℂ) (b : Basis (Fin e) ℂ (ℂ[X] ⧸ ℂ[X] ∙ p ^ e)), ∀ j,
      (X : ℂ[X]) • b j = a • b j + if h : (j : ℕ) = 0 then 0 else b ⟨j - 1, by omega⟩ := by
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible ℂ hp
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (by simp [hdeg])
  have hassoc : Associated (X - C a) p :=
    (irreducible_X_sub_C a).associated_of_dvd hp (dvd_iff_isRoot.mpr ha)
  let π := (ℂ[X] ∙ p ^ e).mkQ
  have hπ {m : ℕ} (hm : e ≤ m) : π ((X - C a) ^ m) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Ideal.mem_span_singleton.mpr 
      ((pow_dvd_pow_of_dvd hassoc.symm.dvd e).trans (pow_dvd_pow _ hm))
  let x : Fin e → ℂ[X] ⧸ ℂ[X] ∙ p ^ e := fun j ↦ π ((X - C a) ^ (e - 1 - j))
  have hcard : Fintype.card (Fin e) = finrank ℂ (ℂ[X] ⧸ ℂ[X] ∙ p ^ e) := by
    have h := finrank_quotient_span_eq_natDegree (f := p ^ e)
    rw [natDegree_pow, natDegree_eq_of_degree_eq_some (n := 1) hdeg, mul_one] at h
    rw [Fintype.card_fin]
    exact h.symm
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range x) := by
    rintro y -
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [← sum_taylor_eq f a, Polynomial.sum, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [← smul_eq_C_mul]
    change π _ ∈ _
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    by_cases hk : k < e
    · refine Submodule.subset_span ⟨⟨e - 1 - k, by omega⟩, ?_⟩
      simp only [x]
      congr 2
      omega
    · rw [hπ (not_lt.mp hk)]
      exact Submodule.zero_mem _
  refine ⟨a, basisOfTopLeSpanOfCardEqFinrank x hspan hcard, fun j ↦ ?_⟩
  simp only [coe_basisOfTopLeSpanOfCardEqFinrank, x]
  have key (m : ℕ) : (X : ℂ[X]) • π ((X - C a) ^ m) =
      a • π ((X - C a) ^ m) + π ((X - C a) ^ (m + 1)) := by
    rw [← map_smul, ← LinearMap.map_smul_of_tower, ← map_add, smul_eq_C_mul, smul_eq_mul]
    congr 1
    ring
  rw [key]
  congr 1
  split_ifs with h
  · exact hπ (by omega)
  · congr 2
    omega

/-- The matrix of an endomorphism in a basis of Jordan chains. -/
private theorem toMatrix_eq_jordanBlockDirectSum {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f : Module.End ℂ V} {K : ℕ} {D : Fin K → ℕ} {a : Fin K → ℂ}
    (b : Basis (Σ i : Fin K, Fin (D i)) ℂ V)
    (hb : ∀ i j, f (b ⟨i, j⟩) = a i • b ⟨i, j⟩ +
      if h : (j : ℕ) = 0 then 0 else b ⟨i, ⟨j - 1, by omega⟩⟩) :
    LinearMap.toMatrix b b f = Matrix.jordanBlockDirectSum D a := by
  classical
  rw [← LinearMap.toMatrix_toLin b b (Matrix.jordanBlockDirectSum D a)]
  congr 1
  refine b.ext fun ⟨i, j⟩ ↦ ?_
  rw [hb, Matrix.toLin_self, Fintype.sum_sigma, Finset.sum_eq_single i
    (fun k _ hk ↦ by simp [jordanBlockDirectSum, blockDiagonal'_apply, hk]) (by simp)]
  simp only [jordanBlockDirectSum, blockDiagonal'_apply_eq, jordanBlock, Matrix.add_apply, add_smul,
    Finset.sum_add_distrib, Matrix.smul_apply, Matrix.one_apply, nilpotentShift_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, ite_smul, zero_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  congr 1
  split_ifs with h
  · exact (Finset.sum_eq_zero fun x _ ↦ ite_eq_right (by omega)).symm
  · rw [Finset.sum_eq_single ⟨j - 1, by omega⟩ (fun x _ hx ↦ ite_eq_right fun hx' ↦ hx
      (Fin.ext (by simp; omega))) (by simp), ite_eq_left (by simp; omega)]

/-- Every linear endomorphism of a finite-dimensional complex vector space
admits a Jordan basis, in which its matrix is a finite direct sum of
positive-dimensional normalized Jordan blocks. -/
theorem Module.End.exists_jordanBasis {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (f : Module.End ℂ V) :
    ∃ (K : ℕ) (D : Fin K → ℕ) (a : Fin K → ℂ)
      (b : Module.Basis (Σ i : Fin K, Fin (D i)) ℂ V),
      (∀ i, 0 < D i) ∧ LinearMap.toMatrix b b f = Matrix.jordanBlockDirectSum D a := by
  classical
  obtain ⟨ι, _, p, hp, e, ⟨φ⟩⟩ := Module.equiv_directSum_of_isTorsion
    (AEval.isTorsion_of_finiteDimensional ℂ V f)
  choose a b hb using fun i ↦ exists_basis_quotient_irreducible_pow (hp i) (e i)
  let ψ := (AEval'.of f).trans (φ.restrictScalars ℂ)
  have hψ (v : V) : ψ (f v) = (X : ℂ[X]) • ψ v := by
    change φ (AEval'.of f (f v)) = _
    rw [← AEval'.X_smul_of, map_smul]
    rfl
  let B : Basis (Σ i, Fin (e i)) ℂ V := (DFinsupp.basis b).map ψ.symm
  have hB (i : ι) (j : Fin (e i)) : f (B ⟨i, j⟩) = a i • B ⟨i, j⟩ +
      if h : (j : ℕ) = 0 then 0 else B ⟨i, ⟨j - 1, by omega⟩⟩ := by
    have hBψ (j : Fin (e i)) : ψ (B ⟨i, j⟩) = DirectSum.lof ℂ[X] ι _ i (b i j) := by
      simp only [B, Basis.map_apply, LinearEquiv.apply_symm_apply]
      exact DFinsupp.basis_apply _ _
    apply ψ.injective
    rw [hψ, map_add, map_smul, hBψ, ← map_smul, hb, map_add, LinearMap.map_smul_of_tower]
    congr 1
    split_ifs
    · simp only [map_zero]
    · rw [hBψ]
  -- keep the nontrivial cyclic factors and number them
  let r := Fintype.equivFin {i // 0 < e i}
  let σ : (Σ k : Fin (Fintype.card {i // 0 < e i}), Fin (e (r.symm k))) ≃ Σ i, Fin (e i) :=
    Equiv.ofBijective (fun x ↦ ⟨r.symm x.1, x.2⟩) ⟨by
      rintro ⟨k, j⟩ ⟨k', j'⟩ h
      obtain rfl : k = k' := r.symm.injective (Subtype.ext (congrArg Sigma.fst h))
      simpa using h, by
      rintro ⟨i, j⟩
      obtain ⟨k, hk⟩ := r.symm.surjective ⟨i, j.pos⟩
      obtain rfl : (r.symm k : ι) = i := congrArg Subtype.val hk
      exact ⟨⟨k, j⟩, rfl⟩⟩
  exact ⟨_, _, fun k ↦ a (r.symm k), B.reindex σ.symm, fun k ↦ (r.symm k).property,
    toMatrix_eq_jordanBlockDirectSum _ fun k j ↦ by
      simp only [Basis.coe_reindex, Function.comp_apply, Equiv.symm_symm]
      exact hB (r.symm k) j⟩

/-- Every nilpotent endomorphism of a finite-dimensional complex vector space
admits a Jordan basis, in which its matrix is a direct sum of zero-eigenvalue
Jordan blocks. -/
theorem Module.End.exists_jordanBasis_of_isNilpotent {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (N : Module.End ℂ V) (hN : IsNilpotent N) :
    ∃ (K : ℕ) (D : Fin K → ℕ) (b : Module.Basis (Σ i : Fin K, Fin (D i)) ℂ V),
      (∀ i, 0 < D i) ∧
      LinearMap.toMatrix b b N = Matrix.jordanBlockDirectSum D (fun _ ↦ 0) := by
  obtain ⟨K, D, a, b, hD, hb⟩ := Module.End.exists_jordanBasis N
  refine ⟨K, D, b, hD, hb.trans (congrArg _ (funext fun i ↦ ?_))⟩
  -- the diagonal of a nilpotent upper triangular matrix vanishes
  obtain ⟨k, hk⟩ := hN
  have h : LinearMap.toMatrixAlgEquiv b (N ^ k) = 0 := by rw [hk, map_zero]
  rw [map_pow, show LinearMap.toMatrixAlgEquiv b N = jordanBlockDirectSum D a from hb,
    jordanBlockDirectSum, ← blockDiagonal'_pow] at h
  have h0 := congrFun (congrFun h ⟨i, ⟨0, hD i⟩⟩) ⟨i, ⟨0, hD i⟩⟩
  rw [blockDiagonal'_apply_eq, Pi.pow_apply, jordanBlock_pow_apply] at h0
  exact eq_zero_of_pow_eq_zero (by simpa using h0)

end JordanBasis

/-- The generalized eigenspaces over the eigenvalues already span the whole
space (over an algebraically closed field, non-eigenvalues contribute trivial
summands). -/
theorem _root_.Module.End.iSup_maxGenEigenspace_hasEigenvalue_eq_top {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) :
    ⨆ μ ∈ {μ | f.HasEigenvalue μ}, f.maxGenEigenspace μ = ⊤ := by
  apply top_unique
  rw [← f.iSup_maxGenEigenspace_eq_top]
  refine iSup_le fun μ ↦ ?_
  by_cases hμ : f.HasEigenvalue μ
  · exact le_biSup f.maxGenEigenspace hμ
  · have hbot : f.maxGenEigenspace μ = ⊥ := by
      by_contra hne
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
      obtain ⟨k, hk⟩ := (f.mem_maxGenEigenspace μ x).mp hx
      apply hμ
      exact f.hasEigenvalue_of_hasGenEigenvalue <| (Submodule.ne_bot_iff _).mpr
        ⟨x, (Module.End.mem_genEigenspace).mpr ⟨k, le_rfl, LinearMap.mem_ker.mpr hk⟩, hx0⟩
    rw [hbot]
    exact bot_le

/-! ### Matrix Jordan normal form existence -/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every complex square matrix is similar to a normalized Jordan matrix.
Source: Wolf (2012), Chapter 8, lines 1221--1224. -/
theorem exists_jordanNormalForm (X : Matrix ι ι ℂ) :
    ∃ P Q J : Matrix ι ι ℂ, P * Q = 1 ∧ Q * P = 1 ∧
      IsJordanMatrix J ∧ X = P * J * Q := by
  obtain ⟨K, D, a, b, hD, hb⟩ := Module.End.exists_jordanBasis X.toLin'
  have hcard : Fintype.card ι = Fintype.card (Σ i : Fin K, Fin (D i)) := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fintype_fun_eq_card] at h1
    exact h1
  let e : ι ≃ Σ i : Fin K, Fin (D i) := Fintype.equivOfCardEq hcard
  let b' : Module.Basis ι ℂ (ι → ℂ) := b.reindex e.symm
  let std : Module.Basis ι ℂ (ι → ℂ) := Pi.basisFun ℂ ι
  have hJ : LinearMap.toMatrix b' b' X.toLin' = (jordanBlockDirectSum D a).submatrix e e := by
    ext i j
    have h := congrFun (congrFun hb (e i)) (e j)
    simpa only [b', LinearMap.toMatrix_apply, Module.Basis.coe_reindex,
      Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
      Function.comp_apply, submatrix_apply] using h
  refine ⟨std.toMatrix b', b'.toMatrix std, (jordanBlockDirectSum D a).submatrix e e,
    std.toMatrix_mul_toMatrix_flip b', b'.toMatrix_mul_toMatrix_flip std,
    ⟨K, D, a, e, hD, rfl⟩, ?_⟩
  rw [← hJ, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  exact (Matrix.toMatrix'_mulVecLin X).symm

/-- Wolf's admissible family of Jordan-basis condition factors is nonempty for
every complex square matrix. -/
theorem jordanConditionFactors_nonempty (X : Matrix ι ι ℂ) :
    (jordanConditionFactors X).Nonempty := by
  obtain ⟨P, Q, J, hPQ, hQP, hJ, hX⟩ := exists_jordanNormalForm X
  exact ⟨‖P‖ * ‖Q‖, P, Q, J, hPQ, hQP, hJ, hX, rfl⟩

/-- On a nonzero finite-dimensional space, Wolf's Jordan condition number is
always at least one (no separate Jordan-form hypothesis required). -/
theorem one_le_jordanConditionNumber_of_nonempty [Nonempty ι] (X : Matrix ι ι ℂ) :
    1 ≤ jordanConditionNumber X :=
  one_le_jordanConditionNumber X (jordanConditionFactors_nonempty X)

end Matrix
