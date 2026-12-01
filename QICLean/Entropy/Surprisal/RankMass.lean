/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.Schmidt.SurprisalMoment
import QICLean.Spectral.Eigenvalue.KyFanNorm

/-!
# Spectral mass of bounded rank from a surprisal tail

An eigenvalue in a surprisal window of center `S` and width `w` is at most
`exp (w - S)`. The leading `D` eigenvalues can therefore carry at most the
atypical mass plus `D * exp (w - S)`. The estimate applies to any finite
nonnegative spectrum, including zero eigenvalues and ranks above the dimension.

This is a counting consequence of the definition of the surprisal tail in
OpenAI, *A two-dimensional area law from a global spectral gap*, Lemma 3.1.
-/

open scoped BigOperators ComplexOrder
namespace Entropy

/-- The mass of any finite set is at most the surprisal tail plus its cardinality
times the largest weight permitted in the typical interval. -/
theorem sum_le_surprisalTail_add_card_mul_exp {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (s : Finset ι) (S w : ℝ) :
    ∑ i ∈ s, p i ≤ surprisalTail p S w + s.card * Real.exp (w - S) := by
  classical
  let t (i : ι) := if w < |-Real.log (p i) - S| then p i else 0
  have ht (i : ι) : 0 ≤ t i := by
    dsimp [t]
    split
    · exact hp i
    · exact le_rfl
  have hpt (i : ι) : p i ≤ t i + Real.exp (w - S) := by
    dsimp [t]
    split
    · linarith [Real.exp_pos (w - S)]
    · rename_i hi
      simp only [zero_add]
      rcases (hp i).eq_or_lt with hi0 | hi0
      · rw [← hi0]; exact (Real.exp_pos _).le
      · rw [← Real.exp_log hi0]
        apply Real.exp_le_exp.mpr
        have hh := (abs_le.mp (le_of_not_gt hi)).1
        linarith
  calc
    ∑ i ∈ s, p i ≤ ∑ i ∈ s, (t i + Real.exp (w - S)) :=
      Finset.sum_le_sum fun i _ ↦ hpt i
    _ = (∑ i ∈ s, t i) + s.card * Real.exp (w - S) := by simp [Finset.sum_add_distrib]
    _ ≤ (∑ i, t i) + s.card * Real.exp (w - S) := by
      exact add_le_add (Finset.sum_le_univ_sum_of_nonneg ht) le_rfl
    _ = _ := rfl

end Entropy

namespace Matrix.PosSemidef

open Entropy

/-- The mass in the largest eigenvalues is bounded by the atypical mass and
the number of retained eigenvalues times the typical upper bound. -/
theorem kyFanNorm_le_surprisalTail_add_mul_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (D : ℕ) (S w : ℝ) :
    hρ.isHermitian.kyFanNorm D ≤
      surprisalTail hρ.isHermitian.eigenvalues S w + D * Real.exp (w - S) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let s := Finset.univ.filter fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < D
  have hcard : s.card ≤ D := by
    calc s.card = (s.image Fin.val).card :=
           (Finset.card_image_of_injective _ Fin.val_injective).symm
         _ ≤ (Finset.range D).card := by
           apply Finset.card_le_card
           intro j hj
           obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
           exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
         _ = D := Finset.card_range D
  have hval (i : Fin (Fintype.card ι)) :
      hρ.isHermitian.eigenvalues (e i) = hρ.isHermitian.eigenvalues₀ i := by
    simp [IsHermitian.eigenvalues, e]
  rw [IsHermitian.kyFanNorm_eq_sum_fin, ← Finset.sum_filter]
  calc
    ∑ i ∈ s, hρ.isHermitian.eigenvalues₀ i =
        ∑ i ∈ s.map e.toEmbedding, hρ.isHermitian.eigenvalues i := by simp [hval]
    _ ≤ _ := by
      apply (sum_le_surprisalTail_add_card_mul_exp hρ.eigenvalues_nonneg _ S w).trans
      simp only [Finset.card_map]
      gcongr
end Matrix.PosSemidef
