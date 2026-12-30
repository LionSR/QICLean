/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.QuantumWielandt
import QICLean.Algebra.Matrix.MatrixRankBaseChange
import QICLean.Algebra.Matrix.RankOneFactorization
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The sharp quantum Wielandt bound in dimension two

A singular plane of two-by-two matrices has a common kernel or a common
cokernel. We prove the obstruction directly by polarizing the adjugate identity.
Normality thus implies the invertible branch of Wolf, Theorem 6.9, without any
assumption on the alphabet or on trace preservation. The worst length is three.
-/

@[expose] public section

namespace Kraus

open Matrix
open scoped Matrix

variable {ι : Type*} {D : ℕ}

/-- For any nonzero matrix one letter combination can be chosen to give
nonzero products on both sides. A full positive word span suffices. -/
theorem IsNormal.exists_mul_ne_zero_and_mul_ne_zero
    {K : ι → Matrix (Fin D) (Fin D) ℂ} (hK : IsNormal K)
    {M : Matrix (Fin D) (Fin D) ℂ} (hM : M ≠ 0) :
    ∃ A ∈ wordSpan K 1, A * M ≠ 0 ∧ M * A ≠ 0 := by
  obtain ⟨n, hn, hfull⟩ := hK
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 : (1 : Matrix (Fin D) (Fin D) ℂ) ∈ wordSpan K (m + 1) := by
    rw [show wordSpan K (m + 1) = ⊤ from hfull]
    exact Submodule.mem_top
  have hL : ∃ A ∈ wordSpan K 1, A * M ≠ 0 := by
    by_contra! h
    rw [wordSpan_add] at h1
    apply hM
    rw [← one_mul M]
    refine Submodule.mul_induction_on h1 ?_ ?_
    · intro x _ y hy
      rw [mul_assoc, h y hy, mul_zero]
    · intro x y hx hy
      rw [add_mul, hx, hy, add_zero]
  have hR : ∃ B ∈ wordSpan K 1, M * B ≠ 0 := by
    by_contra! h
    rw [Nat.add_comm, wordSpan_add] at h1
    apply hM
    rw [← mul_one M]
    refine Submodule.mul_induction_on h1 ?_ ?_
    · intro x hx y _
      rw [← mul_assoc, h x hx, zero_mul]
    · intro x y hx hy
      rw [mul_add, hx, hy, add_zero]
  obtain ⟨A, hA, ha⟩ := hL
  obtain ⟨B, hB, hb⟩ := hR
  by_cases ha' : M * A = 0
  · by_cases hb' : B * M = 0
    · exact ⟨A + B, Submodule.add_mem _ hA hB, by simpa [add_mul, hb'] using ha,
        by simpa [mul_add, ha'] using hb⟩
    · exact ⟨B, hB, hb', hb⟩
  · exact ⟨A, hA, ha, ha'⟩

private theorem mul_adjugate_mul_eq_zero {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.det = 0) (hB : B.det = 0) (hAB : (A + B).det = 0) :
    B * adjugate A * B = 0 := by
  have hadd : adjugate (A + B) = adjugate A + adjugate B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]
  have h := mul_adjugate (A + B)
  rw [hadd, add_mul, mul_add, mul_add, mul_adjugate, mul_adjugate,
    hA, hB, hAB, zero_smul, zero_add, add_zero] at h
  rw [eq_neg_of_add_eq_zero_right h, neg_mul, mul_assoc,
    adjugate_mul, hB, zero_smul, mul_zero, neg_zero]

/-- Every normal family of two-by-two matrices has an invertible linear combination. -/
theorem IsNormal.exists_isUnit_mem_wordSpan_one_fin_two
    {K : ι → Matrix (Fin 2) (Fin 2) ℂ} (hK : IsNormal K) :
    ∃ A ∈ wordSpan K 1, IsUnit A := by
  by_contra! hs
  have hdet : ∀ A ∈ wordSpan K 1, A.det = 0 := fun A hA ↦
    not_ne_iff.mp fun h ↦ hs A hA (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h))
  obtain ⟨A, hA, ha, _⟩ := hK.exists_mul_ne_zero_and_mul_ne_zero one_ne_zero
  have hAdj : adjugate A ≠ 0 := by
    intro h
    have he : 0 = A := by simpa [h] using adjugate_adjugate A (by simp)
    exact ha (by rw [← he, zero_mul])
  have hrank : (adjugate A).rank = 1 := by
    have h₁ := one_le_rank_of_ne_zero hAdj
    have h₂ := rank_le_card_width (adjugate A)
    have hne : ¬ IsUnit (adjugate A) := by
      simp [isUnit_iff_isUnit_det, det_adjugate, hdet A hA]
    rw [isUnit_iff_rank_eq_card] at hne
    simp only [Fintype.card_fin] at h₂ hne
    omega
  obtain ⟨u, v, _, _, hfac⟩ := exists_eq_vecMulVec_of_rank_eq_one _ hrank
  obtain ⟨B, hB, hb, hb'⟩ := hK.exists_mul_ne_zero_and_mul_ne_zero hAdj
  have hz := mul_adjugate_mul_eq_zero (hdet A hA) (hdet B hB)
    (hdet _ (Submodule.add_mem _ hA hB))
  rw [hfac, mul_vecMulVec, vecMulVec_mul, vecMulVec_eq_zero] at hz
  rcases hz with hu | hv
  · exact hb (by rw [hfac, mul_vecMulVec, hu, zero_vecMulVec])
  · exact hb' (by rw [hfac, vecMulVec_mul, hv, vecMulVec_zero])

/-- Rank-sensitive qubit bound. The lengths for ranks two, three and four
are at most three, two and one respectively. -/
theorem wielandtIndex_add_krausRank_le_five_fin_two
    (K : ι → Matrix (Fin 2) (Fin 2) ℂ) (hK : IsNormal K) :
    wielandtIndex K + krausRank K ≤ 5 := by
  obtain ⟨A, hA, ha⟩ := hK.exists_isUnit_mem_wordSpan_one_fin_two
  have h := wordSpan_eq_top_of_mem_wordSpan_one_of_isUnit K hK hA ha
  have hle : krausRank K ≤ 4 := by
    simpa [krausRank, Module.finrank_matrix] using (wordSpan K 1).finrank_le
  have hq : wielandtIndex K ≤ 2 ^ 2 - krausRank K + 1 :=
    wielandtIndex_minimal K fun _ hn ↦ isNBlkInjective_of_le (Nat.succ_pos _) h hn
  omega

/-- The quantum Wielandt index of a normal qubit family is at most three. -/
theorem wielandtIndex_le_three_fin_two
    (K : ι → Matrix (Fin 2) (Fin 2) ℂ) (hK : IsNormal K) : wielandtIndex K ≤ 3 := by
  have := hK.two_le_krausRank le_rfl
  have := wielandtIndex_add_krausRank_le_five_fin_two K hK
  omega

end Kraus
