/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Channel.Entanglement.SingletProduct
public import QICLean.Channel.KrausMap.KrausFamilyComp

/-!
# Independent separable operations on the two word registers

The parties may share a finite random choice at each letter.
The whole operation preserves a bound on Schmidt number in
any common numbering of the local word basis.
-/

@[expose] public section

noncomputable section

namespace QuantumInfo.SeparableOperation

open Matrix Matrix.FullDimension Finset
open scoped Matrix Kronecker

variable {X : Type} [Fintype X]

/-- One product Kraus branch preserves the Schmidt rank bound. -/
theorem rank_le (S : SeparableOperation X X X X) (j : S.Index) (a : X × X → ℂ) :
    schmidtRank (S.toKrausFamily.op j *ᵥ a) ≤ schmidtRank a := by
  rw [toKrausFamily_op, schmidtRank, schmidtRank, schmidtCoeffMatrix_kronecker_mulVec]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- Separable operations preserve Schmidt number even without a
trace constraint. Both word registers use the chosen local basis. -/
theorem schmidt_le (S : SeparableOperation X X X X) {m k : ℕ} (e : Fin m ≃ X)
    {A : Matrix (X × X) (X × X) ℂ}
    (h : HasSchmidtNumberLE k (A.submatrix (e.prodCongr e) (e.prodCongr e))) :
    HasSchmidtNumberLE k ((S.map A).submatrix (e.prodCongr e) (e.prodCongr e)) := by
  rw [ensemble_iff] at h ⊢
  obtain ⟨I, _, z, hz, rfl⟩ := h
  refine ⟨S.Index × I, inferInstance, fun p ↦ S.toKrausFamily.op p.1 *ᵥ z p.2,
    fun p ↦ (S.rank_le _ _).trans (hz p.2), ?_⟩
  rw [map_apply, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_vecMulVec_mul_conjTranspose, toKrausFamily_op]

/-- Finite random basis changes, with the conjugate basis at the second party. -/
def shared {J : Type} [Fintype J] (p : J → ℝ) (U : J → Matrix X X ℂ) :
    SeparableOperation X X X X :=
  ⟨J, fun j ↦ (Real.sqrt (p j) : ℂ) • U j, fun j ↦ (U j)ᴴᵀ⟩

private theorem shared_factor {c : ℝ} (hc : 0 ≤ c) (A B : Matrix X X ℂ) :
    ((Real.sqrt c : ℂ) • A) * B * ((Real.sqrt c : ℂ) • A)ᴴ = (c : ℂ) • (A * B * Aᴴ) := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hc]

theorem shared_map {J : Type} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    (U : J → Matrix X X ℂ) (A : Matrix (X × X) (X × X) ℂ) :
    (shared p U).map A =
      ∑ j, (p j : ℂ) • ((U j ⊗ₖ (U j)ᴴᵀ) * A * (U j ⊗ₖ (U j)ᴴᵀ)ᴴ) := by
  rw [map_apply]
  exact sum_congr rfl fun j _ ↦ by
    change (((Real.sqrt (p j) : ℂ) • U j) ⊗ₖ (U j)ᴴᵀ) * A *
      (((Real.sqrt (p j) : ℂ) • U j) ⊗ₖ (U j)ᴴᵀ)ᴴ = _
    rw [smul_kronecker, shared_factor (hp j)]

theorem shared_tp [DecidableEq X] {J : Type} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hs : ∑ j, p j = 1) {U : J → Matrix X X ℂ} (h : ∀ j, (U j)ᴴ * U j = 1) :
    (shared p U).IsTP := by
  apply KrausFamily.isTP_iff_forall_trace_map.mpr
  intro A
  change ((shared p U).map A).trace = A.trace
  have hu (j : J) : (U j ⊗ₖ (U j)ᴴᵀ)ᴴ * (U j ⊗ₖ (U j)ᴴᵀ) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, h,
      conjTranspose_transpose_eq_transpose_conjTranspose, conjTranspose_conjTranspose,
      ← transpose_mul, h, transpose_one, one_kronecker_one]
  have he (j : J) : trace ((U j ⊗ₖ (U j)ᴴᵀ) * A * (U j ⊗ₖ (U j)ᴴᵀ)ᴴ) = A.trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  rw [shared_map hp, trace_sum]
  simp only [trace_smul, he, ← Finset.sum_smul, ← Complex.ofReal_sum, hs,
    Complex.ofReal_one, one_smul]

section Product

variable {I : Type} [Fintype I] [DecidableEq I] (D : I → ℕ)

/-- Independent record choices. The two output registers stay
in party-major order. -/
def independent (S : ∀ i, SeparableOperation (Fin (D i)) (Fin (D i)) (Fin (D i)) (Fin (D i))) :
    SeparableOperation (Word D) (Word D) (Word D) (Word D) := by
  classical
  exact ⟨(i : I) → (S i).Index, fun j ↦ piKronecker fun i ↦ (S i).left (j i),
    fun j ↦ piKronecker fun i ↦ (S i).right (j i)⟩

variable (S : ∀ i, SeparableOperation (Fin (D i)) (Fin (D i)) (Fin (D i)) (Fin (D i)))

theorem independent_op (j : (i : I) → (S i).Index) :
    (independent D S).toKrausFamily.op j = gather D fun i ↦ (S i).toKrausFamily.op (j i) := by
  ext ⟨x, y⟩ ⟨a, b⟩
  change ((piKronecker fun i ↦ (S i).left (j i)) ⊗ₖ
    (piKronecker fun i ↦ (S i).right (j i))) (x, y) (a, b) = _
  simp only [kroneckerMap_apply, piKronecker_apply, gather_apply, toKrausFamily_op,
    prod_mul_distrib]

omit [DecidableEq I] in
private theorem gather_adjoint (A : ∀ i, Pair (D i)) :
    (gather D A)ᴴ = gather D fun i ↦ (A i)ᴴ := by
  ext i j
  simp only [conjTranspose_apply, gather_apply, star_prod]

private theorem gather_sum {J : I → Type} [∀ i, Fintype (J i)]
    (A : ∀ i, J i → Pair (D i)) :
    (∑ j : (i : I) → J i, gather D (fun i ↦ A i (j i))) =
    gather D (fun i ↦ ∑ k, A i k) := by
  ext i j
  simp only [Matrix.sum_apply, gather_apply]
  exact (Fintype.prod_sum fun k a ↦ A k a (i.1 k, i.2 k) (j.1 k, j.2 k)).symm

theorem independent_map (A : ∀ i, Pair (D i)) :
    (independent D S).map (gather D A) = gather D fun i ↦ (S i).map (A i) := by
  classical
  change (∑ j : (i : I) → (S i).Index, (independent D S).toKrausFamily.op j * gather D A *
    ((independent D S).toKrausFamily.op j)ᴴ) = _
  simp_rw [independent_op, gather_adjoint, gather_mul]
  exact gather_sum D (fun i j ↦ (S i).toKrausFamily.op j * A i * ((S i).toKrausFamily.op j)ᴴ)

theorem independent_tp (h : ∀ i, (S i).IsTP) : (independent D S).IsTP := by
  classical
  have he (i : I) :
      ∑ j, ((S i).toKrausFamily.op j)ᴴ * (S i).toKrausFamily.op j = 1 := h i
  change (∑ j : (i : I) → (S i).Index, ((independent D S).toKrausFamily.op j)ᴴ *
    (independent D S).toKrausFamily.op j) = 1
  simp_rw [independent_op, gather_adjoint, gather_mul]
  refine Eq.trans (gather_sum D (fun i j ↦ ((S i).toKrausFamily.op j)ᴴ *
    (S i).toKrausFamily.op j)) ?_
  simp only [he, gather, piKronecker_one, submatrix_one_equiv]

end Product

end QuantumInfo.SeparableOperation
