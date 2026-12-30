/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.CutMoment
public import QICLean.Analysis.Real.MedianCost

/-!
# Exact deviation of a cut

The minority count is the median cost of the indicator. All positive
cut moments can therefore be handled as moments of real profiles.
-/

@[expose] public section

open Finset

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] {S Γ : Finset V}

/-- The real-valued profile of a sharp cut. -/
noncomputable def cutProfile (Γ : Finset V) (x : V) : ℝ := if x ∈ Γ then 1 else 0

theorem sum_abs_cutProfile (S Γ : Finset V) (a : ℝ) :
    ∑ x ∈ S, |cutProfile Γ x - a| =
      (S ∩ Γ).card * |1 - a| + (S \ Γ).card * |a| := by
  rw [← sum_inter_add_sum_sdiff S Γ, ← nsmul_eq_mul, ← nsmul_eq_mul,
    ← sum_const, ← sum_const]
  refine congrArg₂ (· + ·) (sum_congr rfl fun x hx ↦ ?_) (sum_congr rfl fun x hx ↦ ?_)
  · simp [cutProfile, (mem_inter.mp hx).2]
  simp [cutProfile, (mem_sdiff.mp hx).2]

theorem medianCost_cutProfile (S Γ : Finset V) :
    S.medianCost (cutProfile Γ) = cutMultiplicity Γ S := by
  apply le_antisymm
  · rw [cutMultiplicity, Nat.cast_min]
    exact le_min ((medianCost_le S (cutProfile Γ) 0).trans_eq (by rw [sum_abs_cutProfile]; simp))
      ((medianCost_le S (cutProfile Γ) 1).trans_eq (by rw [sum_abs_cutProfile]; simp))
  obtain ⟨a, _, h⟩ := S.exists_medianReversal (cutProfile Γ)
  rw [h.medianCost_eq, sum_abs_cutProfile]
  calc
    _ ≤ (cutMultiplicity Γ S : ℝ) * (|1 - a| + |a|) := by
      refine le_mul_of_one_le_right (Nat.cast_nonneg _) ?_
      simpa using abs_add_le (1 - a) a
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _))
        (abs_nonneg _)) (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (min_le_right _ _)) (abs_nonneg _))

/-- Cut moments are exactly the corresponding profile costs. -/
theorem sum_medianCost_cutProfile [Fintype ι] (T : ι → Finset V) (Γ : Finset V)
    (w : ι → ℝ) {k : ℕ} (hk : 0 < k) :
    ∑ i, w i * (T i).medianCost (cutProfile Γ) ^ k = cutMoment T Γ w k := by
  simp only [medianCost_cutProfile, cutMoment_eq_sum _ _ _ hk]

end ManyBody
