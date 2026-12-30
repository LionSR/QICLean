/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.ProfileValue
public import QICLean.Analysis.Real.WeightedMinkowski

/-!
# Root seminorms of optimized median profiles

A supporting packing can depend on the field. For the triangle
inequality choose it only at the sum of the fields, then compare
both summands to their separate optima.
-/

@[expose] public section

open Finset

namespace Incidence

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {b : V → ℝ} {k : ℕ} {F : (V → ℝ) → ℝ} {f g : V → ℝ}

theorem Packing.powerSum_nonneg {w : ι → ℝ} (hw : Packing T b w) (k : ℕ) (f : V → ℝ) :
    0 ≤ powerSum T w k f :=
  sum_nonneg fun i _ ↦ mul_nonneg (hw.1 i) (pow_nonneg (medianCost_nonneg _ _) _)

namespace IsPowerProfile

theorem nonneg (h : IsPowerProfile T b k F) (f : V → ℝ) : 0 ≤ F f := by
  obtain ⟨_, hw, he, _⟩ := h.2 f
  exact he.symm ▸ hw.powerSum_nonneg k f

theorem zero (h : IsPowerProfile T b k F) : F 0 = 0 := by
  obtain ⟨_, _, he, _⟩ := h.2 0
  have hz (i) : (T i).medianCost 0 = 0 := map_zero (T i).medianSeminorm
  simp [he, powerSum, hz, zero_pow h.1.ne']

theorem root_add_le (h : IsPowerProfile T b k F) (f g : V → ℝ) :
    F (f + g) ^ (k : ℝ)⁻¹ ≤ F f ^ (k : ℝ)⁻¹ + F g ^ (k : ℝ)⁻¹ := by
  obtain ⟨w, hw, he, hmax⟩ := h.2 (f + g)
  have hm (u) := Real.rpow_le_rpow (hw.powerSum_nonneg k u) (hmax u)
    (show 0 ≤ (k : ℝ)⁻¹ by positivity)
  rw [he]
  refine le_trans ?_ ((Real.weighted_minkowski univ hw.1 h.1
    (fun i ↦ medianCost_nonneg (T i) f) (fun i ↦ medianCost_nonneg (T i) g)).trans
    (add_le_add (hm f) (hm g)))
  exact Real.rpow_le_rpow (hw.powerSum_nonneg _ _) (sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (medianCost_nonneg _ _) (medianCost_add_le (T i) f g) k)
      (hw.1 i)) (by positivity)

theorem root_smul_le (h : IsPowerProfile T b k F) (a : ℝ) (f : V → ℝ) :
    F (a • f) ^ (k : ℝ)⁻¹ ≤ ‖a‖ * F f ^ (k : ℝ)⁻¹ := by
  obtain ⟨w, _, he, hmax⟩ := h.2 (a • f)
  have hs : F (a • f) = |a| ^ k * powerSum T w k f := by
    rw [he, powerSum, powerSum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [medianCost_smul, mul_pow, mul_left_comm]
  have hu := hs.trans_le (mul_le_mul_of_nonneg_left (hmax f) (pow_nonneg (abs_nonneg _) _))
  refine (Real.rpow_le_rpow (h.nonneg _) hu (show 0 ≤ (k : ℝ)⁻¹ by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (h.nonneg _),
    Real.pow_rpow_inv_natCast (abs_nonneg _) h.1.ne', Real.norm_eq_abs]

/-- Taking the exact root removes the homogeneity degree, even for
overlapping supports and optimized weights. -/
noncomputable def root (h : IsPowerProfile T b k F) : Seminorm ℝ (V → ℝ) :=
  Seminorm.ofSMulLE (fun f ↦ F f ^ (k : ℝ)⁻¹)
    (by rw [h.zero, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr h.1.ne'))])
    h.root_add_le h.root_smul_le

theorem root_pow (h : IsPowerProfile T b k F) (f : V → ℝ) :
    h.root f ^ k = F f := Real.rpow_inv_natCast_pow (h.nonneg f) h.1.ne'

theorem smul (h : IsPowerProfile T b k F) (a : ℝ) (f : V → ℝ) :
    F (a • f) = |a| ^ k * F f := by
  rw [← h.root_pow, map_smul_eq_mul, mul_pow, h.root_pow, Real.norm_eq_abs]

end IsPowerProfile

end Incidence
