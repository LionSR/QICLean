/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.Incidence
public import QICLean.Analysis.Real.MedianPairs
import Mathlib.Data.Fintype.EquivFin

/-!
# A single price system for profiles on all subregions

Choosing a common median controls every weighted support cost.
Higher derivatives require only the largest individual cost to
one lower power.
-/

@[expose] public section

open Finset

namespace Incidence

variable {V ι : Type*} [Finite V] [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {S : Finset V} {w : ι → ℝ} {B R : ℝ} {f : V → ℝ} {k : ℕ}

/-- One global median suffices as a dual certificate for order one. -/
theorem Packing.sum_medianCost_le (hw : Packing T (fun _ ↦ B) w) (hs : ∀ i, T i ⊆ S)
    (f : V → ℝ) : ∑ i, w i * (T i).medianCost f ≤ B * S.medianCost f := by
  let := Fintype.ofFinite V
  obtain ⟨m, _, hm⟩ := S.exists_medianReversal f
  let c (x : V) := if x ∈ S then |f x - m| else 0
  have hc : Cover T (fun i ↦ (T i).medianCost f) c := by
    refine ⟨fun x ↦ by unfold c; split <;> simp, fun i ↦ ?_⟩
    exact (medianCost_le (T i) f m).trans_eq (sum_congr rfl fun x hx ↦ by simp [c, hs i hx])
  refine (hw.le hc).trans_eq ?_
  rw [hm.medianCost_eq, ← Finset.mul_sum]
  simp [c]

/-- First-order global cost times the largest local cost to one
lower power. No counting of terms or sites appears. -/
theorem Packing.sum_medianCost_pow_le (hw : Packing T (fun _ ↦ B) w)
    (hs : ∀ i, T i ⊆ S) (hR : 0 ≤ R) (hl : ∀ i, (T i).medianCost f ≤ R) (hk : 0 < k) :
    ∑ i, w i * (T i).medianCost f ^ k ≤ B * S.medianCost f * R ^ (k - 1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw.sum_medianCost_le hs f) (pow_nonneg hR _))
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  have hn := medianCost_nonneg (T i) f
  rw [← pow_sub_one_mul hk.ne', mul_comm (_ ^ (k - 1)), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (hl i) _) hn) (hw.1 i)

theorem Packing.sum_medianCost_pow_le_region (hw : Packing T (fun _ ↦ B) w)
    (hs : ∀ i, T i ⊆ S) (f : V → ℝ) (hk : 0 < k) :
    ∑ i, w i * (T i).medianCost f ^ k ≤ B * S.medianCost f ^ k := by
  refine (hw.sum_medianCost_pow_le hs (medianCost_nonneg S f)
    (fun i ↦ medianCost_mono (hs i) f) hk).trans_eq ?_
  rw [mul_assoc, mul_comm (S.medianCost f), pow_sub_one_mul hk.ne']

end Incidence
