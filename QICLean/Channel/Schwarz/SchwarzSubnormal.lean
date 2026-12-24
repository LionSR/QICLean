/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Basic
public import QICLean.Analysis.FunctionalCalculus.CfcConjugation
public import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Channel.Schwarz.SchwarzNormal
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Norm.MatrixOperatorSpace

/-!
# Schwarz inequalities for subnormal and commuting dominant operators

The extensions of the Schwarz inequality for normal operators in Wolf's Chapter 5. Both apply
Wolf Proposition 5.1 to the positive subunital map `X ↦ T(X₁₁)` on a larger matrix algebra and to
a normal operator whose north-west block is the given one.

## Main declarations

* `KadisonSchwarz.IsSubnormal`
* `KadisonSchwarz.schwarz_inequality_subnormal_operator`: Wolf Theorem 5.5
* `KadisonSchwarz.commuting_dominant_right_bound`: if `D ≥ 0` commutes with `A` and dominates
  `Aᴴ A`, then it dominates `A Aᴴ`
* `KadisonSchwarz.schwarz_inequality_commuting_dominant_operator`: Wolf Theorem 5.6

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Theorems 5.5 and 5.6][Wolf2012QChannels]
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

namespace KadisonSchwarz

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- An operator is subnormal if it is the north-west block of a normal operator
on a larger space `H ⊕ H⊥`. -/
def IsSubnormal (A : Mat) : Prop :=
  ∃ E : ℕ,
    ∃ B : Matrix (Fin D) (Fin E) ℂ,
      ∃ C : Matrix (Fin E) (Fin E) ℂ,
        let N : Matrix (Fin D ⊕ Fin E) (Fin D ⊕ Fin E) ℂ := Matrix.fromBlocks A B 0 C
        Nᴴ * N = N * Nᴴ

/-- The Schwarz inequality for the north-west corner of a normal operator: Wolf Proposition 5.1
for the positive subunital map `X ↦ T(X₁₁)`. -/
private theorem schwarz_toBlocks₁₁_of_normal {E : Type*} [Fintype E]
    (T : Mat →ₗ[ℂ] Mat) (hPos : IsPositiveMap T) (hSub : T 1 ≤ (1 : Mat))
    (N : Matrix (Fin D ⊕ E) (Fin D ⊕ E) ℂ) (hNormal : Nᴴ * N = N * Nᴴ) :
    T Nᴴ.toBlocks₁₁ * T N.toBlocks₁₁ ≤ T (Nᴴ * N).toBlocks₁₁ ∧
      T N.toBlocks₁₁ * T Nᴴ.toBlocks₁₁ ≤ T (Nᴴ * N).toBlocks₁₁ := by
  classical
  let S : Matrix (Fin D ⊕ E) (Fin D ⊕ E) ℂ →ₗ[ℂ] Mat :=
    { toFun X := T X.toBlocks₁₁
      map_add' X Y := T.map_add X.toBlocks₁₁ Y.toBlocks₁₁
      map_smul' c X := T.map_smul c X.toBlocks₁₁ }
  have hS : IsPositiveMap S := fun X hX ↦ hPos _ (hX.submatrix Sum.inl)
  have hS1 : S 1 ≤ 1 := by
    change T (toBlocks₁₁ 1) ≤ 1
    rwa [← fromBlocks_one, toBlocks_fromBlocks₁₁]
  refine ⟨Matrix.le_iff.2 (schwarz_inequality_normal_operator S hS hS1 N hNormal), ?_⟩
  have h := schwarz_inequality_normal_operator S hS hS1 Nᴴ (by simpa using hNormal.symm)
  rw [conjTranspose_conjTranspose, ← hNormal] at h
  exact Matrix.le_iff.2 h

/-- **Wolf Theorem 5.5**: Schwarz inequality for subnormal operators. -/
theorem schwarz_inequality_subnormal_operator
    (T : Mat →ₗ[ℂ] Mat)
    (hPos : IsPositiveMap T)
    (hSub : T 1 ≤ (1 : Mat))
    (A : Mat)
    (hSubnormal : IsSubnormal A) :
    T (Aᴴ) * T A ≤ T (Aᴴ * A) ∧ T A * T (Aᴴ) ≤ T (Aᴴ * A) := by
  obtain ⟨E, B, C, hNormal⟩ := hSubnormal
  simpa [fromBlocks_conjTranspose, fromBlocks_multiply] using
    schwarz_toBlocks₁₁_of_normal T hPos hSub _ hNormal

/-- The order-theoretic step in Wolf Theorem 5.6: if `D ≥ 0` commutes with `A` and dominates
`Aᴴ A`, then it also dominates `Q = A Aᴴ`. Indeed `Q² = A (Aᴴ A) Aᴴ ≤ A D Aᴴ = D Q`; since `D`
and `Q` commute, this says `q² ≤ d q` for their joint eigenvalues, so `q ≤ d`. -/
theorem commuting_dominant_right_bound
    (A Dom : Mat)
    (hDomPos : Dom.PosSemidef)
    (hComm : Commute Dom A)
    (hDom : Aᴴ * A ≤ Dom) :
    A * Aᴴ ≤ Dom := by
  have hDA : Commute Dom Aᴴ := by
    simpa [star_eq_conjTranspose, hDomPos.isHermitian.eq] using hComm.star_star
  have hQ := posSemidef_self_mul_conjTranspose A
  obtain ⟨U, d, q, hU, -, hD, hAA⟩ := exists_unitary_diagonal_of_commute hDomPos.isHermitian
    hQ.isHermitian (hComm.mul_right hDA).eq
  have hdiag (d : Fin D → ℂ) (hd : (U * diagonal d * Uᴴ).PosSemidef) (j : Fin D) : 0 ≤ d j := by
    refine posSemidef_diagonal_iff.1 ?_ j
    simpa only [Matrix.mul_assoc, hU, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ U, Matrix.one_mul]
      using hd.conjTranspose_mul_mul_same U
  have hmul (d e : Fin D → ℂ) : U * diagonal d * Uᴴ * (U * diagonal e * Uᴴ) =
      U * diagonal (d * e) * Uᴴ := by
    rw [Matrix.mul_assoc (U * _), ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc U, diagonal_mul_diagonal]
    rfl
  have h : (Dom * (A * Aᴴ) - (A * Aᴴ) * (A * Aᴴ)).PosSemidef := by
    simpa only [Matrix.mul_sub, Matrix.sub_mul, ← hComm.eq, Matrix.mul_assoc] using
      (Matrix.le_iff.1 hDom).mul_mul_conjTranspose_same A
  rw [hAA, hD, hmul, hmul, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub] at h
  rw [Matrix.le_iff, hAA, hD, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  refine (posSemidef_diagonal_iff.2 fun j ↦ ?_).mul_mul_conjTranspose_same U
  have hd := hdiag _ (hD ▸ hDomPos) j
  have hq := hdiag _ (hAA ▸ hQ) j
  have h := hdiag _ h j
  simp only [Pi.mul_apply] at h
  norm_cast at hd hq h ⊢
  rcases hq.eq_or_lt with h0 | h0
  · simpa [← h0] using hd
  · nlinarith

/-- **Wolf Theorem 5.6**: Schwarz inequality for commuting dominant operators.

If `T` is a positive subunital linear map, `D ≥ 0` commutes with `A`, and
`Aᴴ * A ≤ D`, then `T(Aᴴ) T(A) ≤ T(D)` and `T(A) T(Aᴴ) ≤ T(D)`.

With `R = √(D - Aᴴ A)` and `L = √(D - A Aᴴ)` one has `A R = L A`, so `N = [[A, L], [R, -Aᴴ]]` is
normal with `Nᴴ N = N Nᴴ = D ⊕ D`. -/
theorem schwarz_inequality_commuting_dominant_operator
    (T : Mat →ₗ[ℂ] Mat)
    (hPos : IsPositiveMap T)
    (hSub : T 1 ≤ (1 : Mat))
    (A Dom : Mat)
    (hDomPos : Dom.PosSemidef)
    (hComm : Commute Dom A)
    (hDom : Aᴴ * A ≤ Dom) :
    T (Aᴴ) * T A ≤ T Dom ∧ T A * T (Aᴴ) ≤ T Dom := by
  have hR := Matrix.le_iff.1 hDom
  have hL := Matrix.le_iff.1 (commuting_dominant_right_bound A Dom hDomPos hComm hDom)
  let R : Mat := CFC.sqrt (Dom - Aᴴ * A)
  let L : Mat := CFC.sqrt (Dom - A * Aᴴ)
  have hR2 : R * R = Dom - Aᴴ * A := CFC.sqrt_mul_sqrt_self _ hR.nonneg
  have hL2 : L * L = Dom - A * Aᴴ := CFC.sqrt_mul_sqrt_self _ hL.nonneg
  have hRs : Rᴴ = R := Matrix.conjTranspose_cfc_sqrt _
  have hLs : Lᴴ = L := Matrix.conjTranspose_cfc_sqrt _
  have hLA : L * A = A * R := by
    have h := ConditionalMovement.QuantumSSA.cfc_intertwine hL.isHermitian hR.isHermitian A
      (by rw [Matrix.sub_mul, Matrix.mul_sub, hComm.eq, Matrix.mul_assoc]) Real.sqrt
    rwa [← cfcₙ_eq_cfc, ← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt _ hL.nonneg,
      ← CFC.sqrt_eq_real_sqrt _ hR.nonneg] at h
  have hAL : Aᴴ * L = R * Aᴴ := by simpa [hRs, hLs] using congrArg conjTranspose hLA
  let N : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℂ := fromBlocks A L R (-Aᴴ)
  have h1 : Nᴴ * N = fromBlocks Dom 0 0 Dom := by
    simp [N, fromBlocks_conjTranspose, fromBlocks_multiply, hRs, hLs, hR2, hL2, hLA, hAL]
  have h2 : N * Nᴴ = fromBlocks Dom 0 0 Dom := by
    simp [N, fromBlocks_conjTranspose, fromBlocks_multiply, hRs, hLs, hR2, hL2, hLA, hAL]
  have h := schwarz_toBlocks₁₁_of_normal T hPos hSub N (h1.trans h2.symm)
  rw [h1] at h
  simpa [N, fromBlocks_conjTranspose] using h

end KadisonSchwarz
