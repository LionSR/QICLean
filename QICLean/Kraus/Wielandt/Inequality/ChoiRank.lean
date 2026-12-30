/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausRank
public import QICLean.Kraus.Wielandt.Inequality.HighRank
public import QICLean.Kraus.Wielandt.Stochastic
import QICLean.Kraus.Blocking
import QICLean.Kraus.Wielandt.KrausIterateChoi

/-!
# Growth and saturation of the Choi rank

For powers of a completely positive map, the Choi rank is the dimension of
the exact word span. Thus the word-counting bound and the high-rank
two-step criterion can be used without choosing a Kraus representation.
For a classical embedding the dimension at every positive length is exactly
the number of positive entries of the corresponding stochastic matrix power.
-/

@[expose] public section

open Matrix Module
open scoped Matrix ComplexOrder

variable {D : ℕ} {ι : Type*}
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

namespace Kraus

/-- Choi ranks of all powers, including the zeroth, are exact word dimensions. -/
theorem choiRank_mapLM_pow [Fintype ι] (K : ι → Mat) (n : ℕ) :
    Channel.choiRank (mapLM K ^ n) = finrank ℂ (wordSpan K n) := by
  rw [← transferMap_block, Channel.choiRank_mapLM_eq_finrank_span, ← wordSpan_one,
    wordSpan_block_one]

/-- In a classical embedding the dimension of the span is the number of
ordered pairs connected by a walk of precisely the prescribed length. -/
theorem finrank_wordSpan_stochasticFamily [NeZero D] (a : Matrix (Fin D) (Fin D) ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (n : ℕ) :
    finrank ℂ (wordSpan (stochasticFamily a) (n + 1)) =
      ∑ j, (Finset.univ.filter fun i ↦ (a ^ (n + 1)) i j ≠ 0).card := by
  classical
  have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  rw [← choiRank_mapLM_pow, Channel.choiRank, stochasticFamily_choiMatrix_pow_succ a ha,
    rank_diagonal, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp [div_eq_zero_iff, hD]

end Kraus

namespace Channel

variable {E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}

/-- The Choi rank of an iterate grows at most exponentially in the number
of steps, with base the Choi rank of the original map. -/
theorem choiRank_pow_le (h : IsCPMap E) (n : ℕ) :
    choiRank (E ^ n) ≤ choiRank E ^ n := by
  obtain ⟨r, K, hK⟩ := h
  have he : E = Kraus.mapLM K := LinearMap.ext hK
  rw [he, Kraus.choiRank_mapLM_pow, choiRank_mapLM_eq_finrank_span, ← Kraus.wordSpan_one]
  exact Kraus.wordSpan_finrank_le_krausRank_pow K n

/-- A CP map of Choi corank less than `D-1` has a positive definite Choi
matrix at the second power and at every subsequent power. -/
theorem choiMatrix_pow_posDef_of_high_rank [NeZero D] (h : IsCPMap E)
    (hr : D ^ 2 - choiRank E < D - 1) {n : ℕ} (hn : 2 ≤ n) :
    (ChoiRectangular.choiMatrix (E ^ n)).PosDef := by
  obtain ⟨r, K, hK⟩ := h
  have he : E = Kraus.mapLM K := LinearMap.ext hK
  rw [he, choiRank_mapLM_eq_finrank_span, ← Kraus.wordSpan_one] at hr
  rw [he, Kraus.choiMatrix_mapLM_pow_posDef_iff_wordSpan_eq_top]
  exact Kraus.isNBlkInjective_of_le (by decide : 0 < 2)
    (Kraus.wordSpan_two_eq_top_of_high_rank K hr) hn

end Channel
