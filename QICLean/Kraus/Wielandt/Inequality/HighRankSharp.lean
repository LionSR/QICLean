/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.Inequality.ChoiRank
public import QICLean.Kraus.Wielandt.ZeroErrorCapacity
import QICLean.Channel.KrausMap.KrausMap

/-!
# Sharpness of the high-rank criterion for primitive channels

Distinguish four vertices `x,y,z,w`. From `x` the only choices are `x,y`.
From `y` all vertices except `w` are possible, and all other columns have
full support. Thus `x` cannot reach `w` in two steps, while any starting
vertex can reach any target in three steps via `y,z`. Exactly `D-1` entries
of the transition matrix vanish. The associated channel is trace-preserving
and has both indices equal to three.
-/

@[expose] public section

open Matrix Module
open scoped Matrix

namespace Kraus

variable {D : ℕ}

/-- Uniform transition from each vertex to its specified set of successors. -/
noncomputable def uniformTransition (F : Fin D → Finset (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦ if i ∈ F j then ((F j).card : ℝ)⁻¹ else 0

theorem uniformTransition_mem_colStochastic {F : Fin D → Finset (Fin D)}
    (h : ∀ j, (F j).Nonempty) : uniformTransition F ∈ colStochastic ℝ (Fin D) := by
  refine mem_colStochastic_iff_sum.mpr ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · simp only [uniformTransition, of_apply]
    split <;> positivity
  · have hn : ((F j).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr (h j)).ne'
    simp only [uniformTransition, of_apply, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn]

theorem uniformTransition_pos_iff {F : Fin D → Finset (Fin D)} {i j : Fin D} :
    0 < uniformTransition F i j ↔ i ∈ F j := by
  by_cases hi : i ∈ F j
  · have hp := Finset.card_pos.mpr (show (F j).Nonempty from ⟨i, hi⟩)
    simp [uniformTransition, hi, hp]
  · simp [uniformTransition, hi]

/-- The rank of the channel with uniform transition probabilities is the total
number of directed edges, counting loops. -/
theorem krausRank_uniformTransition [NeZero D] {F : Fin D → Finset (Fin D)}
    (h : ∀ j, (F j).Nonempty) :
    krausRank (stochasticFamily (uniformTransition F)) = ∑ j, (F j).card := by
  have h0 : ∀ i j, 0 ≤ uniformTransition F i j :=
    fun _ _ ↦ nonneg_of_mem_colStochastic (uniformTransition_mem_colStochastic h)
  rw [krausRank, finrank_wordSpan_stochasticFamily _ h0 0, pow_one]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg Finset.card ?_
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (h0 i j).lt_iff_ne'.symm.trans uniformTransition_pos_iff

section Example

variable (e : Fin 4 ↪ Fin D)

private def targets (j : Fin D) : Finset (Fin D) :=
  if j = e 0 then {e 0, e 1}
  else if j = e 1 then Finset.univ.erase (e 3)
  else Finset.univ

private theorem second_mem (j : Fin D) : e 1 ∈ targets e j := by
  unfold targets
  split_ifs <;> simp

private theorem card_targets [NeZero D] (hD : 4 ≤ D) :
    krausRank (stochasticFamily (uniformTransition (targets e))) + (D - 1) = D ^ 2 := by
  have h := krausRank_uniformTransition (F := targets e) (fun j ↦ ⟨e 1, second_mem e j⟩)
  rw [h]
  have hv (j : Fin D) :
      (targets e j).card + (if j = e 0 then D - 2 else 0) + (if j = e 1 then 1 else 0) = D := by
    unfold targets
    split_ifs with hx hy
    all_goals simp_all [Finset.card_erase_of_mem]
    all_goals omega
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦ hv j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul] at hs
  rw [sq]
  omega

private theorem cube_pos (i j : Fin D) :
    0 < (uniformTransition (targets e) ^ 3) i j := by
  let a := uniformTransition (targets e)
  have ha : a ∈ colStochastic ℝ (Fin D) :=
    uniformTransition_mem_colStochastic (fun j ↦ ⟨e 1, second_mem e j⟩)
  have h0 : ∀ i j, 0 ≤ a i j := fun _ _ ↦ nonneg_of_mem_colStochastic ha
  have h1 : 0 < a (e 1) j := uniformTransition_pos_iff.mpr (second_mem e j)
  have h2 : 0 < a (e 2) (e 1) := uniformTransition_pos_iff.mpr (by simp [targets])
  have h3 : 0 < a i (e 2) := uniformTransition_pos_iff.mpr (by simp [targets])
  change 0 < (a ^ 3) i j
  rw [pow_succ, Matrix.mul_apply]
  refine Finset.sum_pos' (fun k _ ↦ mul_nonneg
    (nonneg_of_mem_colStochastic (pow_mem ha 2)) (h0 k j))
    ⟨e 1, Finset.mem_univ _, mul_pos ?_ h1⟩
  rw [sq, Matrix.mul_apply]
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (h0 i k) (h0 k _))
    ⟨e 2, Finset.mem_univ _, mul_pos h3 h2⟩

private theorem square_zero : (uniformTransition (targets e) ^ 2) (e 3) (e 0) = 0 := by
  rw [sq, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k = e 0
  · simp [uniformTransition, targets, hk]
  by_cases hk' : k = e 1
  · simp [uniformTransition, targets, hk']
  simp [uniformTransition, targets, hk, hk']

end Example

/-- **Sharp threshold.** In every dimension `D ≥ 4` there is a normal
trace-preserving family of rank `D²-D+1` needing three steps both for
positivity improvement and for full word span. -/
theorem exists_high_rank_indices_three (hD : 4 ≤ D) :
    ∃ K : Fin (D * D) → Matrix (Fin D) (Fin D) ℂ, IsTP K ∧ IsNormal K ∧
      krausRank K + (D - 1) = D ^ 2 ∧
      positivityImprovingIndex (mapLM K) = 3 ∧ wielandtIndex K = 3 := by
  let : NeZero D := ⟨by omega⟩
  let e := Fin.castLEEmb hD
  let a := uniformTransition (targets e)
  have ha : a ∈ colStochastic ℝ (Fin D) :=
    uniformTransition_mem_colStochastic (fun j ↦ ⟨e 1, second_mem e j⟩)
  have h0 : ∀ i j, 0 ≤ a i j := fun _ _ ↦ nonneg_of_mem_colStochastic ha
  have ht := stochasticFamily_isTP a ha
  have h3 := (stochasticFamily_wordSpan_succ_eq_top_iff a h0 2).mpr (cube_pos e)
  refine ⟨_, ht, ⟨3, by decide, h3⟩, card_targets e hD,
    indices_eq_succ_of_wordSpan_eq_top_of_not_isPositivityImproving _ ht h3 ?_⟩
  intro h
  have hs := (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan _ _).mp h
  have hp := (stochasticFamily_vectorSpreadSpan_succ_iff a h0 1).mp hs (e 3) (e 0)
  exact hp.ne' (square_zero e)

end Kraus
