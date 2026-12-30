/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.MedianPairs
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Median cost as a continuous seminorm

The kernel consists of fields constant on the support. Moving the
field by a constant on the support costs nothing. The reverse triangle
inequality therefore works modulo any choice of reference level.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Finset

variable {V : Type*} {S : Finset V} {f g : V → ℝ}

/-- Median cost in the standard seminorm interface. -/
noncomputable def medianSeminorm (S : Finset V) : Seminorm ℝ (V → ℝ) :=
  Seminorm.ofSMulLE (medianCost S)
    ((medianCost_eq_zero_iff _ _).mpr ⟨0, fun _ _ ↦ rfl⟩)
    (medianCost_add_le S) (by
      intro a f
      obtain ⟨m, _, hm⟩ := S.exists_medianReversal f
      rw [hm.medianCost_eq, Real.norm_eq_abs, Finset.mul_sum]
      refine (medianCost_le S _ (a * m)).trans_eq (sum_congr rfl fun i _ ↦ ?_)
      rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul])

theorem medianSeminorm_apply (S : Finset V) (f : V → ℝ) : S.medianSeminorm f = S.medianCost f :=
  rfl

theorem medianCost_smul (S : Finset V) (a : ℝ) (f : V → ℝ) :
    S.medianCost (a • f) = |a| * S.medianCost f := map_smul_eq_mul (S.medianSeminorm) a f

theorem abs_sub_medianCost (S : Finset V) (f g : V → ℝ) :
    |S.medianCost f - S.medianCost g| ≤ S.medianCost (f - g) :=
  abs_sub_map_le_sub S.medianSeminorm f g

theorem medianCost_congr_of_sub_const (h : ∃ a, ∀ x ∈ S, f x - g x = a) :
    S.medianCost f = S.medianCost g := by
  have hh := S.abs_sub_medianCost f g
  rw [(medianCost_eq_zero_iff S (f - g)).mpr h] at hh
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)

/-- Continuity for pointwise convergence, also on infinite ambient site sets. -/
theorem continuous_medianCost (S : Finset V) : Continuous (medianCost S) := by
  have hs : Continuous (fun f : V → ℝ ↦ ∑ x ∈ S, |f x|) :=
    continuous_finsetSum S fun x _ ↦ (continuous_apply x).abs
  change Continuous (⇑S.medianSeminorm)
  apply Seminorm.continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  have h₀ := hs.tendsto 0
  simp only [Pi.zero_apply, abs_zero, sum_const_zero] at h₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀
    (fun f ↦ medianCost_nonneg S f) ?_
  exact fun f ↦ by simpa only [sub_zero] using! medianCost_le S f 0

end Finset
