/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.ProfileSeminorm
public import QICLean.Analysis.Optimization.LocalPrices
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Sharp perturbation bounds independent of incidence degree

The support covering the displacement may be chosen after seeing
the perturbation. Pointwise convergence of fields suffices for
continuity, even if the ambient site set is infinite.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Incidence.IsPowerProfile

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {b : V → ℝ} {k : ℕ} {F : (V → ℝ) → ℝ} {f g : V → ℝ}
variable {S : Finset V} {p : V → ℝ} {r : V → ℕ}

theorem le_on (h : IsPowerProfile T b k F) (hs : ∀ i, T i ⊆ S)
    (hp : Cover T (fun i ↦ (T i).medianCost f ^ k) p) :
    F f ≤ ∑ x ∈ S, b x * p x := by
  obtain ⟨_, hw, he, _⟩ := h.2 f
  exact he.trans_le (hw.le_on hp hs)

/-- A cover for the difference of fields controls how much their
optimized roots differ, in either direction. -/
theorem stability (h : IsPowerProfile T b k F) (hs : ∀ i, T i ⊆ S)
    (hp : Cover T (fun i ↦ (T i).medianCost (f - g) ^ k) p) :
    |h.root f - h.root g| ^ k ≤ ∑ x ∈ S, b x * p x := by
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_map_le_sub h.root _ _) k).trans ?_
  rw [h.root_pow]
  exact h.le_on hs hp

theorem stability_of_arity (h : IsPowerProfile T b k F) (hs : ∀ i, T i ⊆ S)
    (hr : ∀ i, ∀ x ∈ T i, 2 * ((T i).card / 2) ≤ r x) (f g : V → ℝ) (c : ℝ) :
    |h.root f - h.root g| ^ k ≤
      ∑ x ∈ S, b x * ((r x : ℝ) ^ (k - 1) * |f x - g x - c| ^ k) :=
  h.stability hs (cover_of_arity hr h.1 (f - g) c)

/-- An order-independent bound for unit capacities. The profile of
the perturbation is measured modulo constant shifts. -/
theorem abs_sub_le_medianCost (h : IsPowerProfile T 1 k F) (hs : ∀ i, T i ⊆ S)
    (f g : V → ℝ) : |h.root f - h.root g| ≤ S.medianCost (f - g) := by
  let M := S.medianCost (f - g)
  have hz : 0 ≤ M := medianCost_nonneg _ _
  obtain ⟨c, _, he⟩ := S.exists_medianReversal (f - g)
  have hp : Cover T (fun i ↦ (T i).medianCost (f - g) ^ k)
      (fun x ↦ |(f - g) x - c| * M ^ (k - 1)) := by
    refine ⟨fun _ ↦ by positivity, fun i ↦ ?_⟩
    dsimp only
    rw [← sum_mul, ← pow_sub_one_mul h.1.ne', mul_comm]
    exact mul_le_mul (medianCost_le _ _ c) (pow_le_pow_left₀ (medianCost_nonneg _ _)
      (medianCost_mono (hs i) _) _) (pow_nonneg (medianCost_nonneg _ _) _)
        (sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) hz h.1.ne').mp ((h.stability hs hp).trans_eq ?_)
  simp only [Pi.one_apply, one_mul, ← sum_mul, ← he.medianCost_eq, M]
  rw [mul_comm, pow_sub_one_mul h.1.ne']

theorem continuous_root (h : IsPowerProfile T b k F) : Continuous h.root := by
  let S := univ.biUnion T
  have hs (i) : T i ⊆ S := subset_biUnion_of_mem T (mem_univ i)
  have hr (i) (x : V) (_ : x ∈ T i) : 2 * ((T i).card / 2) ≤ S.card := by
    have := card_le_card (hs i)
    omega
  let u (f : V → ℝ) := ∑ x ∈ S, b x * ((S.card : ℝ) ^ (k - 1) * |f x - 0| ^ k)
  have hu : Continuous u := continuous_finsetSum S fun x _ ↦ continuous_const.mul
    (continuous_const.mul (((continuous_apply x).sub continuous_const).abs.pow k))
  have hz : u 0 = 0 := by simp [u, zero_pow h.1.ne']
  have ht : Tendsto F (𝓝 0) (𝓝 0) := by
    have ht := hu.tendsto 0
    rw [hz] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht h.nonneg
      (fun f ↦ h.le_on hs (cover_of_arity (r := fun _ ↦ S.card) hr h.1 f 0))
  apply Seminorm.continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  have ht' := ht.rpow_const (Or.inr (show 0 ≤ (k : ℝ)⁻¹ by positivity))
  rw [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr h.1.ne'))] at ht'
  exact ht'

theorem continuous (h : IsPowerProfile T b k F) : Continuous F :=
  (h.continuous_root.pow k).congr h.root_pow

end Incidence.IsPowerProfile
