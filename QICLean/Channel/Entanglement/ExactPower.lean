/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.ResetIndex
public import QICLean.Channel.Entanglement.TimeSelection
import Mathlib.Topology.Order.IntermediateValue

/-!
# Selecting the first entanglement-breaking power

Let the reset state be a faithful stationary state. If the clean map
survives at step k and its step-k threshold is u, it suffices to choose
a transmission probability with p^(k+1) ≤ u < p^k. This gives an interval
of admissible probabilities even when the clean map never breaks
entanglement. The argument includes k = 0.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {d k : ℕ} {T : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)}
  {ρ : Matrix (Fin d) (Fin d) ℂ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- A stationary reset converts the threshold at a single clean power
into the exact breaking time of the noisy channel. -/
theorem withReset_index_of_threshold (hT : IsChannel T)
    (hρ : ρ ∈ densityMatrices d) (hs : T ρ = ρ) {u p : ℝ}
    (hu : ∀ q : ℝ, q ∈ Set.Icc (0 : ℝ) 1 →
      (IsEntanglementBreaking (withReset (T ^ k) ρ q) ↔ q ≤ u))
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hl : p ^ (k + 1) ≤ u) (hh : u < p ^ k) (n : ℕ) :
    IsEntanglementBreaking ((withReset T ρ p) ^ n) ↔ k < n := by
  have hq (m : ℕ) : p ^ m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg hp.1 _, pow_le_one₀ hp.1 hp.2⟩
  apply isEntanglementBreaking_pow_iff_of_succ
    (withReset_isChannel hT hρ.1 hρ.2 hp).cp (k := k)
  · rw [withReset_pow_of_fixed hT.tp hs hρ.2, hu _ (hq k)]
    exact hh.not_ge
  · rw [withReset_pow_of_fixed hT.tp hs hρ.2, pow_succ' T, Module.End.mul_eq_comp,
      ← comp_withReset_of_fixed hs]
    exact hT.cp.isPositiveMap.comp_isEntanglementBreaking ((hu _ (hq _)).mpr hl)

/-- The upper endpoint of the interval is admissible. -/
private theorem exists_root {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1, p ^ (k + 1) = u ∧ u < p ^ k := by
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (f := fun x => x ^ (k + 1)) (continuous_id.pow _).continuousOn
    (show u ∈ Set.Icc ((0 : ℝ) ^ (k + 1)) ((1 : ℝ) ^ (k + 1)) by
      simpa using Set.Ioo_subset_Icc_self hu)
  change p ^ (k + 1) = u at he
  have hl : 0 < p := hp.1.lt_of_ne fun h => by
    rw [← h, zero_pow (by omega)] at he
    exact hu.1.ne he
  have hr : p < 1 := hp.2.lt_of_ne fun h => by
    rw [h, one_pow] at he
    exact hu.2.ne' he
  exact ⟨p, ⟨hl, hr⟩, he, he ▸ pow_lt_pow_right_of_lt_one₀ hl hr (Nat.lt_succ_self k)⟩

/-- As soon as the clean channel survives through step k, there is a
single stationary reset probability for which the first breaking power
is exactly k+1. The resulting Choi matrix is positive definite. -/
theorem exists_withReset_exact_index (hT : IsChannel T)
    (hρ : ρ.PosDef) (ht : ρ.trace = 1) (hs : T ρ = ρ)
    (hn : ¬ IsEntanglementBreaking (T ^ k)) :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1, IsChannel (withReset T ρ p) ∧
      (choiMatrix (withReset T ρ p)).PosDef ∧
      ∀ n : ℕ, IsEntanglementBreaking ((withReset T ρ p) ^ n) ↔ k < n := by
  have hd := two_le_input_of_not_entanglementBreaking (hT.pow k).cp hn
  have : NeZero d := ⟨by omega⟩
  obtain ⟨u, hu, -, he⟩ := exists_withReset_threshold (hT.pow k) hn hρ hd
  obtain ⟨p, hp, hl, hh⟩ := exists_root hu k
  have hp' := Set.Ioo_subset_Icc_self hp
  exact ⟨p, hp, withReset_isChannel hT hρ.posSemidef ht hp',
    posDef_choiMatrix_withReset hT.cp hρ ⟨hp.1.le, hp.2⟩,
    withReset_index_of_threshold hT ⟨hρ.posSemidef, ht⟩ hs he hp' hl.le hh⟩

end Matrix
