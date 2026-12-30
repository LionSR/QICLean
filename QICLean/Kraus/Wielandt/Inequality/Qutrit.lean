/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.Inequality.BinaryGrowth
public import QICLean.Kraus.Wielandt.ZeroErrorCapacity
import QICLean.Kraus.Wielandt.Inequality.ShiftReset
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadToPrimitive
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadPositivity
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Algebra.Nilpotent.SubspaceThreeGrading
import QICLean.Algebra.Matrix.MatrixRankBaseChange

/-!
# The optimal qutrit Wielandt and positivity-improving indices

The singular-space and rank-one bounds leave only a two-dimensional
span containing a unit and no rank-one matrix. Then nonzero elements
have nonzero product, forcing four dimensions at step two. The upper
bound seven is attained by a channel with two Kraus operators.

Separately, the grading of nilpotent spaces in dimension three excludes
an entirely nilpotent normal span even for an infinite alphabet.
-/

@[expose] public section

open Matrix Module
open scoped Matrix

namespace Kraus

variable {ι : Type*} {D : ℕ}
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
variable {K : ι → Matrix (Fin D) (Fin D) ℂ} {P : Matrix (Fin D) (Fin D) ℂ}

/-- A normal family has trivial common kernel, with no normalization
condition on the matrices. -/
theorem IsNormal.eq_zero_of_forall_mulVec_eq_zero (hK : IsNormal K)
    {v : Fin D → ℂ} (h : ∀ M ∈ wordSpan K 1, M *ᵥ v = 0) : v = 0 := by
  obtain ⟨n, hn, ht⟩ := hK
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 : (1 : Mat) ∈ wordSpan K (m + 1) := by
    rw [show wordSpan K (m + 1) = ⊤ from ht]
    exact Submodule.mem_top
  rw [wordSpan_succ] at h1
  rw [← Matrix.one_mulVec v]
  refine Submodule.mul_induction_on h1 ?_ ?_
  · intro A _ B hB
    rw [← mulVec_mulVec, h B hB, Matrix.mulVec_zero]
  · intro A B hA hB
    rw [add_mulVec, hA, hB, add_zero]

/-- A nontrivial two-periodic grading obstructs normality. -/
theorem IsNormal.eq_of_intertwines_swap (hK : IsNormal K) {Q : Mat}
    (h : ∀ M ∈ wordSpan K 1, M * P = Q * M)
    (h' : ∀ M ∈ wordSpan K 1, M * Q = P * M) : P = Q := by
  have hodd (n : ℕ) : ∀ M ∈ wordSpan K (2 * n + 1), M * P = Q * M := by
    induction n with
    | zero => simpa only [mul_zero, zero_add] using h
    | succ n ih =>
      intro M hM
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + (1 + 1) by omega,
        wordSpan_add, wordSpan_add K 1 1] at hM
      refine Submodule.mul_induction_on hM ?_ ?_
      · intro A hA B hB
        have hb : B * P = P * B := by
          refine Submodule.mul_induction_on hB ?_ ?_
          · intro U hU V hV
            rw [Matrix.mul_assoc, h V hV, ← Matrix.mul_assoc, h' U hU, Matrix.mul_assoc]
          · intro U V hu hv
            rw [Matrix.add_mul, Matrix.mul_add, hu, hv]
        rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ih A hA, Matrix.mul_assoc]
      · intro A B ha hb
        rw [Matrix.add_mul, Matrix.mul_add, ha, hb]
  obtain ⟨n, hn, ht⟩ := hK
  have hfull : wordSpan K (2 * n + 1) = ⊤ := isNBlkInjective_of_le hn ht (by omega)
  simpa only [Matrix.mul_one, Matrix.one_mul] using hodd n 1 (hfull.symm ▸ Submodule.mem_top)

section Three

variable {L : ι → Matrix (Fin 3) (Fin 3) ℂ}

/-- The nilpotent-space obstruction applies without a trace-preserving
assumption, even with an infinite set of labels. -/
theorem IsNormal.exists_not_isNilpotent_fin_three (hL : IsNormal L) :
    ∃ A ∈ wordSpan L 1, ¬IsNilpotent A := by
  by_contra! hnil
  obtain ⟨U, V, hsum, hne, h⟩ :=
    QICLean.exists_grading_of_isNilpotent_submodule_fin_three (wordSpan L 1) hnil
      (fun _ hv ↦ hL.eq_zero_of_forall_mulVec_eq_zero hv)
  apply hne
  apply sub_eq_zero.mpr
  apply hL.eq_of_intertwines_swap h
  intro M hM
  have hV : V = 1 - U := by rw [← hsum]; abel
  rw [hV, Matrix.mul_sub, Matrix.mul_one, h M hM, hV, Matrix.sub_mul, Matrix.one_mul]
  abel

/-- **Sharp universal qutrit bound.** Normality alone suffices. -/
theorem wielandtIndex_le_seven_fin_three (K : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hK : IsNormal K) : wielandtIndex K ≤ 7 := by
  by_cases hd : krausRank K = 2
  · by_cases h : ∀ B ∈ Submodule.span ℂ (Set.range K), ¬IsUnit B
    · exact wielandtIndex_le_of_singular K hK h
    push Not at h
    obtain ⟨A, hA, hu⟩ := h
    by_cases hr : ∃ P ∈ wordSpan K 1, P.rank = 1
    · obtain ⟨P, hP, hp⟩ := hr
      exact wielandtIndex_le_of_rank_one K hK (by rwa [wordSpan_one] at hP) hp
    push Not at hr
    apply wielandtIndex_le_sq_sub_two_of_no_zero_products hK (by decide) hd
      (show A ∈ wordSpan K 1 by rwa [wordSpan_one]) hu
    intro U hU V hV hu hv hz
    have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
    rw [Fintype.card_fin] at h
    have := hr U hU
    have := hr V hV
    have := Matrix.one_le_rank_of_ne_zero hu
    have := Matrix.one_le_rank_of_ne_zero hv
    omega
  · have := hK.two_le_krausRank (by decide)
    exact wielandtIndex_le_of_dim_le_krausRank K hK (by omega)

/-- **Optimal universal qutrit word length.** Sharpness holds for
two-operator trace-preserving channels. -/
theorem forall_wordSpan_eq_top_fin_three_iff (n : ℕ) :
    (∀ (ι : Type) (K : ι → Matrix (Fin 3) (Fin 3) ℂ), IsNormal K → wordSpan K n = ⊤) ↔
      7 ≤ n := by
  constructor
  · intro h
    obtain ⟨K, ht, hK, -, -, hw⟩ := exists_rank_two_indices (show 2 ≤ 3 by decide)
    exact hw.ge.trans (wielandtIndex_le_of_wordSpan_eq_top_of_isTP K ht (h _ K hK))
  · intro hn ι K hK
    exact hasFullWordSpanFrom_wielandtIndex K hK _
      ((wielandtIndex_le_seven_fin_three K hK).trans hn)

/-- **Optimal universal positivity-improving power for qutrit channels.**
Primitivity here includes irreducibility, as in Wolf. -/
theorem forall_isPositivityImproving_pow_fin_three_iff (n : ℕ) :
    (∀ E : Module.End ℂ (Matrix (Fin 3) (Fin 3) ℂ),
      IsChannel E → IsIrreducibleMap E → IsPrimitive E → IsPositivityImproving (E ^ n)) ↔
      7 ≤ n := by
  constructor
  · intro h
    obtain ⟨K, ht, hK, -, hp, -⟩ := exists_rank_two_indices (show 2 ≤ 3 by decide)
    obtain ⟨N, -, hN⟩ := hK
    have hv := vectorSpreadSpan_eq_top_of_wordSpan_eq_top K hN
    have hpi := h _ (isChannel_mapLM _ ht) (isIrreducibleMap_mapLM_of_vectorSpreadSpan_eq_top _ hv)
      (isPrimitive_mapLM_of_isTP_of_vectorSpreadSpan_eq_top _ ht hv)
    exact hp.ge.trans (positivityImprovingIndex_le _ hpi)
  · intro hn E hE hi hp
    obtain ⟨r, K, rfl, ht⟩ := hE.exists_kraus_map_eq_and_normalized
    have hK := isNormal_of_isIrreducibleMap_of_isPrimitive K ht hi hp
    exact (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan _ _).mpr
      (vectorSpreadSpan_eq_top_of_wordSpan_eq_top _ ((forall_wordSpan_eq_top_fin_three_iff n).mpr
        hn _ K hK))

end Three
end Kraus
