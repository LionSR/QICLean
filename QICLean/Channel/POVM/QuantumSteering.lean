/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Matrix.MatrixTracePairing
public import QICLean.Algebra.Hermitian.OrthogonalProjection
public import QICLean.Channel.KrausMap.KrausCPTP
public import QICLean.Channel.POVM.Basic
public import QICLean.Algebra.Kronecker.TensorMap
public import QICLean.Channel.Schmidt.Rank
import QICLean.Channel.Dilation.OrderedCP
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Channel.Schmidt.MaximalOverlap
import QICLean.Channel.KrausMap.SingleKrausPositivity
import QICLean.Analysis.Norm.MatrixOperatorSpace

/-!
# Quantum steering via instruments (Wolf Chapter 1, Proposition 1.3)

This file proves Wolf's quantum-steering proposition: for a density operator
`ρ` with purification `ψ`, every convex decomposition `ρ = Σᵢ λᵢ ρᵢ` is
realized by an instrument acting on the purifying system.

Local source: `Notes/WolfNoteTexSource/ch01_deconstructing_quantum.tex`,
lines 348--357 (statement) and 359--370 (proof sketch).

## Main definitions

* `Matrix.IsPurification`: `ψ` purifies `ρ` if tracing out the second factor
  of `|ψ⟩⟨ψ|` gives `ρ` (line 348).
* `Matrix.IsConvexDecomposition`: the standard unpacking of "convex
  decomposition" — nonnegative weights summing to one, density-operator
  summands, and the weighted sum equal to `ρ`.

## Main results

* `Matrix.partialTraceRight_idTensorMap_vecMulVec`: for any linear map `T`
  on Bob's system and any bipartite vector `ψ`, tracing out Bob's system
  after applying `id ⊗ T` to `|ψ⟩⟨ψ|` equals `C (T*(1))ᵀ Cᴴ`, where `C` is
  the coefficient matrix of `ψ` and `T*` is the trace-pairing adjoint. This
  is the general (purification-independent) form of the identity Wolf
  derives at line 364 for the canonical purification `ψ = (√ρ ⊗ 1)|Ω⟩`.
* `Matrix.exists_instrument_of_isConvexDecomposition`: **Wolf Proposition
  1.3 (Quantum steering)**. For every convex decomposition `ρ = Σᵢ λᵢ ρᵢ`
  there is an instrument `{Tᵢ}` on Bob's system with
  `λᵢ • ρᵢ = Tr_B[(id ⊗ Tᵢ)(|ψ⟩⟨ψ|)]` for every `i`.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 1,
  Proposition (Quantum steering)][Wolf2012QChannels]
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Finset

namespace Matrix

variable {dA dB : ℕ}

/-! ### Purifications and convex decompositions -/

/-- **Purification** (Wolf, line 348): a bipartite vector `ψ` purifies the
density operator `ρ` if tracing out the second factor of `|ψ⟩⟨ψ|` recovers
`ρ`. -/
def IsPurification (ρ : Matrix (Fin dA) (Fin dA) ℂ) (ψ : Fin dA × Fin dB → ℂ) : Prop :=
  Matrix.partialTraceRight (Matrix.vecMulVec ψ (star ψ)) = ρ

/-- **Convex decomposition**: the standard unpacking of Wolf's phrase
"convex decomposition `ρ = Σᵢ λᵢ ρᵢ`" — nonnegative weights summing to one,
each `ρᵢ` a density operator, and the weighted sum equal to `ρ`. -/
def IsConvexDecomposition {n : ℕ} (ρ : Matrix (Fin dA) (Fin dA) ℂ)
    (lam : Fin n → ℝ) (rho' : Fin n → Matrix (Fin dA) (Fin dA) ℂ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ (∀ i, (rho' i).PosSemidef) ∧
    (∀ i, (rho' i).trace = 1) ∧ (∑ i, lam i • rho' i = ρ)

/-! ### The trace-pairing adjoint of a single-Kraus map -/

/-- The trace-pairing adjoint of a single-Kraus map `X ↦ V X Vᴴ` evaluated
at the identity is `Vᴴ V`. -/
theorem traceAdjointMap_singleKrausMap_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (V : Matrix β α ℂ) :
    Matrix.traceAdjointMap (singleKrausMap V) (1 : Matrix β β ℂ) = Vᴴ * V := by
  rw [Matrix.traceAdjointMap_singleKrausMap, singleKrausMap_apply, Matrix.mul_one,
    Matrix.conjTranspose_conjTranspose]

/-! ### Partial-trace consequence of the transpose trick -/

/-- The `(i₁, j₁)`-block of `vecMulVec ψ (star ψ)` is the outer product of
the corresponding rows of the coefficient matrix. -/
private theorem bipartiteBlock_vecMulVec_eq (ψ : Fin dA × Fin dB → ℂ) (i₁ j₁ : Fin dA) :
    Matrix.bipartiteBlock (Matrix.vecMulVec ψ (star ψ)) i₁ j₁ =
      Matrix.vecMulVec (Matrix.schmidtCoeffMatrix ψ i₁)
        (star (Matrix.schmidtCoeffMatrix ψ j₁)) := by
  ext i₂ j₂
  simp only [Matrix.bipartiteBlock_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.schmidtCoeffMatrix_apply]

/-- **Partial-trace consequence of the transpose trick** (Wolf, line 364, in
general purification-independent form): for any linear map `T` on Bob's system
and any bipartite vector `ψ` with coefficient matrix `C`, tracing out Bob's
system after applying `id ⊗ T` to `|ψ⟩⟨ψ|` equals
`C (T*(1))ᵀ Cᴴ`, where `T*` is the trace-pairing adjoint of `T`.

Wolf derives this for the specific canonical purification `ψ = (√ρ ⊗ 1)|Ω⟩`;
the identity holds for an arbitrary purification since it only uses the
coefficient matrix of `ψ` and linearity, not the particular form of `C`. -/
theorem partialTraceRight_idTensorMap_vecMulVec {dB' : ℕ} (ψ : Fin dA × Fin dB → ℂ)
    (T : Matrix (Fin dB) (Fin dB) ℂ →ₗ[ℂ] Matrix (Fin dB') (Fin dB') ℂ) :
    Matrix.partialTraceRight (Matrix.idTensorMap T (Matrix.vecMulVec ψ (star ψ))) =
      Matrix.schmidtCoeffMatrix ψ * (Matrix.traceAdjointMap T 1)ᵀ *
        (Matrix.schmidtCoeffMatrix ψ)ᴴ := by
  set C := Matrix.schmidtCoeffMatrix ψ with hC
  set M := Matrix.traceAdjointMap T (1 : Matrix (Fin dB') (Fin dB') ℂ) with hM
  ext i₁ j₁
  have hstep :
      Matrix.partialTraceRight (Matrix.idTensorMap T (Matrix.vecMulVec ψ (star ψ))) i₁ j₁ =
        Matrix.trace (T (Matrix.bipartiteBlock (Matrix.vecMulVec ψ (star ψ)) i₁ j₁)) := by
    simp only [Matrix.partialTraceRight_apply, Matrix.idTensorMap_apply, Matrix.trace]
    rfl
  rw [hstep, bipartiteBlock_vecMulVec_eq]
  have hadj : Matrix.trace (T (Matrix.vecMulVec (C i₁) (star (C j₁)))) =
      Matrix.trace (M * Matrix.vecMulVec (C i₁) (star (C j₁))) := by
    rw [Matrix.trace_traceAdjointMap_mul T 1 (Matrix.vecMulVec (C i₁) (star (C j₁))),
      Matrix.one_mul]
  rw [hadj, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  change (M *ᵥ C i₁) ⬝ᵥ (star (C j₁)) = (C * Mᵀ * Cᴴ) i₁ j₁
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-! ### The steering instrument construction -/

variable {n : ℕ} {ρ : Matrix (Fin dA) (Fin dA) ℂ}

/-- **Unnormalized POVM steering.** Let `ρ = C Cᴴ`, and let `ρ = ∑ᵢ σᵢ` be a
finite nonempty decomposition into positive matrices. Then a POVM on the
purifying space realizes every summand by the steering sandwich `σᵢ = C (Pᵢ)ᵀ Cᴴ`.

This is the unnormalized form of the construction in Wolf Proposition 1.3
(lines 348--370). It is useful for decompositions of Choi operators, whose
summands need not have unit trace. -/
theorem exists_povm_of_sum_posSemidef
    {α : Type*} [Finite α] {n : ℕ} [NeZero n]
    {ρ : Matrix α α ℂ} {C : Matrix α (Fin dB) ℂ}
    (hCC : C * Cᴴ = ρ)
    (sigma : Fin n → Matrix α α ℂ)
    (hsigma : ∀ i, (sigma i).PosSemidef)
    (hsum : ∑ i, sigma i = ρ) :
    ∃ P : POVM dB n, ∀ i, sigma i = C * (P.ops i)ᵀ * Cᴴ := by
  classical
  have := Fintype.ofFinite α
  choose a ha using fun i ↦ CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (hsigma i).nonneg
  simp only [star_eq_conjTranspose] at ha
  -- The matrices `aᵢ` stacked above each other factor through `Cᴴ` by a contraction `K`.
  let A : Matrix (Fin n × α) α ℂ := of fun p x ↦ a p.1 p.2 x
  obtain ⟨K, hK, hAK⟩ := exists_contraction_mul_of_conjTranspose_mul_le A Cᴴ (by
    rw [conjTranspose_conjTranspose, hCC, ← hsum]
    refine le_of_eq ?_
    ext x y
    simp [ha, A, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply])
  let k (i : Fin n) : Matrix α (Fin dB) ℂ := K.submatrix (Prod.mk i) id
  have hKk : Kᴴ * K = ∑ i, (k i)ᴴ * k i := by
    ext x y
    simp [k, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  have hk (i) : a i = k i * Cᴴ := congrArg (fun X ↦ X.submatrix (Prod.mk i) id) hAK
  have hs (i) : sigma i = C * ((k i)ᴴ * k i) * Cᴴ := by
    rw [ha, hk, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  -- The effects are `kᵢᴴ kᵢ`, up to the transpose; the first one takes the rest of the identity.
  have hrest : C * (1 - Kᴴ * K) * Cᴴ = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hCC, hKk, Matrix.mul_sum,
      Matrix.sum_mul, ← hsum, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ ↦ hs i
  refine ⟨⟨fun i ↦ ((k i)ᴴ * k i + if i = 0 then 1 - Kᴴ * K else 0)ᵀ, fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · refine ((posSemidef_conjTranspose_mul_self _).add ?_).transpose
    split_ifs
    exacts [Matrix.le_iff.1 hK, PosSemidef.zero]
  · rw [← transpose_sum, Finset.sum_add_distrib, ← hKk, Finset.sum_ite_eq' _ (0 : Fin n)]
    simp
  · rw [transpose_transpose, Matrix.mul_add, Matrix.add_mul, ← hs]
    split_ifs <;> simp [hrest]

/-- **Wolf Proposition (Quantum steering)**, Chapter 1, lines 348--357;
proof sketch lines 359--370. For a density operator `ρ` with purification
`ψ` and any convex decomposition `ρ = Σᵢ λᵢ ρᵢ`, there is an instrument
`{Tᵢ}` acting on Bob's system realizing the decomposition: tracing out
Bob's system after applying `id ⊗ Tᵢ` to `|ψ⟩⟨ψ|` recovers `λᵢ ρᵢ`.

That `ρ` is a density operator need not be assumed: it is positive semidefinite
because it has a purification, and has trace one because it is a convex
combination of trace-one operators. -/
theorem exists_instrument_of_isConvexDecomposition
    {ψ : Fin dA × Fin dB → ℂ} (hpsi : IsPurification ρ ψ)
    {lam : Fin n → ℝ} {rho' : Fin n → Matrix (Fin dA) (Fin dA) ℂ}
    (hdecomp : IsConvexDecomposition ρ lam rho') :
    ∃ T : Instrument dB n, ∀ i, lam i • rho' i =
      Matrix.partialTraceRight (Matrix.idTensorMap (T.maps i) (Matrix.vecMulVec ψ (star ψ))) := by
  classical
  obtain ⟨hlam0, hlamsum, hrho'psd, -, hsum⟩ := hdecomp
  have hCC : schmidtCoeffMatrix ψ * (schmidtCoeffMatrix ψ)ᴴ = ρ := by
    rw [← partialTraceRight_vecMulVec_eq]
    exact hpsi
  have : NeZero n := ⟨by rintro rfl; simp at hlamsum⟩
  obtain ⟨P, hP⟩ := exists_povm_of_sum_posSemidef hCC
    (fun i ↦ lam i • rho' i) (fun i ↦ (hrho'psd i).smul (hlam0 i)) hsum
  -- Measure `P` and keep the state `K X Kᴴ`, where `Kᴴ K` is the effect.
  have hadj (i) : traceAdjointMap (singleKrausMap (P.naimarkKraus i)) 1 = P.ops i := by
    rw [traceAdjointMap_singleKrausMap_one, ← P.naimarkKraus_spec i]
  refine ⟨⟨fun i ↦ singleKrausMap (P.naimarkKraus i), fun i ↦ singleKrausMap_isCPMap _,
    fun X ↦ ?_⟩, fun i ↦ ?_⟩
  · have h (i) : (singleKrausMap (P.naimarkKraus i) X).trace = (P.ops i * X).trace := by
      rw [← hadj i, trace_traceAdjointMap_mul, Matrix.one_mul]
    rw [LinearMap.sum_apply, trace_sum, Finset.sum_congr rfl fun i _ ↦ h i, ← trace_sum,
      ← Finset.sum_mul, P.sum_eq_one, Matrix.one_mul]
  · rw [partialTraceRight_idTensorMap_vecMulVec, hadj i]
    exact hP i

end Matrix
