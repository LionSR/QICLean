/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.SchmidtNumber
public import QICLean.Algebra.Combinatorics.DephasingProduct

/-!
# Coherence number and maximally correlated states

Use arbitrary finite alphabets for coherence and pass to the
library's finite ordinal registers by any bijection. The number
of nonzero coefficients of a vector is the Schmidt rank of its
maximally correlated embedding. Compare Yue and Chitambar,
arXiv:1808.10516.
-/

@[expose] public section

noncomputable section

namespace Matrix

open Finset
open scoped Matrix ComplexOrder

variable {X : Type} {k m : ℕ}

/-- A finite ensemble of vectors with support size at most k.
Positive weights have been absorbed into the vectors. -/
def HasCoherenceNumberLE (k : ℕ) (A : Matrix X X ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (z : I → X → ℂ),
    (∀ i, Nat.card {x // z i x ≠ 0} ≤ k) ∧ A = ∑ i, vecMulVec (z i) (star (z i))

theorem HasCoherenceNumberLE.posSemidef {A : Matrix X X ℂ} (h : HasCoherenceNumberLE k A) :
    A.PosSemidef := by
  obtain ⟨I, _, z, _, rfl⟩ := h
  exact posSemidef_sum _ fun _ _ ↦ posSemidef_vecMulVec_self_star _

private theorem support_bound [Fintype X] (z : X → ℂ) (hz : Nat.card {x // z x ≠ 0} ≤ k) :
    (∑ x, ∑ y, vecMulVec z (star z) x y).re ≤ k * (vecMulVec z (star z)).trace.re := by
  classical
  have h : (diagonal z).rank ≤ k := by
    rw [rank_diagonal, ← Nat.card_eq_fintype_card]
    exact hz
  have ht : ((diagonal z)ᴴ * diagonal z).trace = (vecMulVec z (star z)).trace := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, trace_diagonal, trace_vecMulVec,
      dotProduct_comm]
    rfl
  have hh := norm_trace_sq_le_rank_mul (diagonal z)
  rw [ht, trace_diagonal] at hh
  simp only [vecMulVec_apply, Pi.star_apply, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← star_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  refine hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) ?_)
  simp only [trace_vecMulVec, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re]
  exact sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- A useful dual test on any positive matrix. -/
theorem HasCoherenceNumberLE.sum_le [Fintype X] {A : Matrix X X ℂ}
    (h : HasCoherenceNumberLE k A) :
    (∑ x, ∑ y, A x y).re ≤ k * A.trace.re := by
  obtain ⟨I, _, z, hz, rfl⟩ := h
  simp only [trace_sum, Complex.re_sum, Matrix.sum_apply, Finset.mul_sum]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simpa only [Complex.re_sum] using sum_le_sum (s := univ) (fun i _ ↦ support_bound (z i) (hz i))

/-- The maximally correlated embedding in the given basis. -/
def correlated [DecidableEq X] (A : Matrix X X ℂ) : Matrix (X × X) (X × X) ℂ :=
  of fun i j ↦ if i.1 = i.2 ∧ j.1 = j.2 then A i.1 j.1 else 0

theorem trace_correlated [Fintype X] [DecidableEq X] (A : Matrix X X ℂ) :
    (correlated A).trace = A.trace := by
  rw [trace, Fintype.sum_prod_type]
  simp only [diag_apply, correlated, of_apply, and_self, sum_ite_eq, mem_univ, ite_true]
  rfl

/-- Embedding a pure vector as the diagonal of its Schmidt matrix. -/
def correlatedVector (e : Fin m ≃ X) (z : X → ℂ) (i : Fin m × Fin m) : ℂ :=
  if i.1 = i.2 then z (e i.1) else 0

theorem correlatedVector_rank (e : Fin m ≃ X) (z : X → ℂ) :
    schmidtRank (correlatedVector e z) = Nat.card {x // z x ≠ 0} := by
  classical
  change (diagonal (z ∘ e)).rank = _
  rw [rank_diagonal, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (e.subtypeEquiv (fun _ ↦ Iff.rfl))

private theorem correlated_ensemble [DecidableEq X] {I : Type} [Fintype I]
    (e : Fin m ≃ X) (z : I → X → ℂ) :
    (correlated (∑ i, vecMulVec (z i) (star (z i)))).submatrix
      (e.prodCongr e) (e.prodCongr e) =
      ∑ i, vecMulVec (correlatedVector e (z i)) (star (correlatedVector e (z i))) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [correlated, of_apply, submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
    e.injective.eq_iff, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, correlatedVector]
  by_cases h : a = b <;> by_cases g : c = d <;> simp [h, g]

/-- Coherence number and Schmidt number coincide under the
maximally correlated embedding, in any ordering of the alphabet. -/
theorem correlated_iff [DecidableEq X] (e : Fin m ≃ X) (A : Matrix X X ℂ) (k : ℕ) :
    HasSchmidtNumberLE k ((correlated A).submatrix (e.prodCongr e) (e.prodCongr e)) ↔
      HasCoherenceNumberLE k A := by
  constructor
  · rintro ⟨I, _, w, hw, he⟩
    let z (i : I) (x : X) := w i (e.symm x, e.symm x)
    have ho (a b : Fin m) (h : a ≠ b) (i : I) : w i (a, b) = 0 := by
      have hh := congrArg (fun M ↦ (M (a, b) (a, b)).re) he.symm
      simp only [submatrix_apply, correlated, of_apply, Equiv.prodCongr_apply, Prod.map_apply,
        e.injective.eq_iff, h, and_self, ite_false, Complex.zero_re, Matrix.sum_apply,
        vecMulVec_apply, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.mul_conj,
        Complex.ofReal_re] at hh
      exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ Complex.normSq_nonneg _)).mp hh _ (mem_univ i))
    have hdiag (i : I) : w i = correlatedVector e (z i) := by
      funext ⟨a, b⟩
      by_cases h : a = b
      · subst b; simp [correlatedVector, z]
      simp [correlatedVector, h, ho a b h]
    refine ⟨I, inferInstance, z, fun i ↦ ?_, ?_⟩
    · rw [← correlatedVector_rank e, ← hdiag]
      exact hw i
    ext a b
    have hh := congrArg (fun M ↦ M (e.symm a, e.symm a) (e.symm b, e.symm b)) he
    simpa only [submatrix_apply, correlated, of_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.apply_symm_apply, and_self, ite_true, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
      using! hh
  rintro ⟨I, _, z, hz, rfl⟩
  exact ⟨I, inferInstance, fun i ↦ correlatedVector e (z i),
    fun i ↦ (correlatedVector_rank e (z i)).trans_le (hz i), correlated_ensemble e z⟩


/-- A nonnegative weighted clique decomposition gives a
coherence-number bound after any nonnegative rescaling. -/
theorem Dephasing.Cliques.coherence [DecidableEq X] {A : Matrix X X ℝ}
    (h : Dephasing.Cliques k A) {c : ℝ} (hc : 0 ≤ c) :
    HasCoherenceNumberLE k (of fun x y ↦ ((c * A x y : ℝ) : ℂ)) := by
  classical
  obtain ⟨I, _, w, S, hw, hk, he⟩ := h
  let z (i : I) (x : X) : ℂ := if x ∈ S i then Real.sqrt (c * w i) else 0
  refine ⟨I, inferInstance, z, fun i ↦ ?_, ?_⟩
  · by_cases hi : w i = 0
    · have h0 : IsEmpty {x // z i x ≠ 0} :=
        ⟨fun x ↦ x.property (by simp [z, hi])⟩
      rw [Nat.card_eq_zero.mpr (.inl h0)]
      exact Nat.zero_le _
    let f : {x // z i x ≠ 0} → S i := fun x ↦
      ⟨x.val, Classical.byContradiction fun hx ↦ x.property (by simp [z, hx])⟩
    have hf : Function.Injective f := by
      intro a b h
      have hh := congrArg Subtype.val h
      exact Subtype.ext hh
    refine (Nat.card_le_card_of_injective f hf).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact hk i hi
  ext x y
  simp only [of_apply, he, Finset.mul_sum, Complex.ofReal_sum, Matrix.sum_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x ∈ S i <;> by_cases hy : y ∈ S i <;>
    simp [hx, hy, z, vecMulVec_apply, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (mul_nonneg hc (hw i))]

end Matrix
