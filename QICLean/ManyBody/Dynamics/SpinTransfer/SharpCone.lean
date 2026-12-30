/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.Locality
public import QICLean.ManyBody.Dynamics.SpinTransfer.Necessity
import QICLean.Analysis.Spin.Profile
import Mathlib.Tactic.Ring

/-!
# Uniform velocities for the rotation chains

We normalize by the maximum incident interaction strength. At a fixed
exponential rate the exact speed is attained. Passing to stretched
exponentials gives every strictly larger speed than two.
-/

@[expose] public section

open SpinRotation SimpleGraph Real.LinearCone

namespace ManyBody.SpinTransfer

variable {a α v : ℝ}

/-- Uniform cone over every length and every static set of angular
speeds with site budget at most one. -/
def IsRotationSpeed (a α v : ℝ) : Prop :=
  0 ≤ v ∧ ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (w : Fin n → ℝ), HasBudget w 1 → ∀ t : ℝ,
    HasLinearCone (pathGraph (n + 1)) (fun _ ↦ Bool)
      (heisenbergEvolution (chain w).hamiltonian t) a α v C |t|

theorem IsRotationSpeed.speed_le (h : IsRotationSpeed a α v) (ha : 0 < a)
    (hα : 0 < α) (hα' : α ≤ 1) : speed (limitTilt a α) ≤ v := by
  obtain ⟨hv, C, hC, h⟩ := h
  refine speed_le_of_stringBound ha hα hα' hv (le_max_left _ C) (p := 0) fun n ↦ ?_
  simpa only [mul_one] using
    (stringBound_of_cone (n := n) (b := 1) (v := v) (a := a) (α := α) hC.le
      (fun t ↦ by rw [mul_one]; exact h n (weights n) (hasBudget_weights n) t))

/-- Exact classification at a prescribed exponential rate. -/
theorem isRotationSpeed_exponential_iff (ha : 0 < a) :
    IsRotationSpeed a 1 v ↔ speed a ≤ v := by
  refine ⟨fun h ↦ ?_, fun hv ↦ ?_⟩
  · simpa [limitTilt] using h.speed_le ha zero_lt_one le_rfl
  have hC := zero_lt_one.trans_le (one_le_coneConstant ha)
  refine ⟨zero_le_two.trans ((two_le_speed ha).trans hv), 2 * coneConstant a, by positivity,
    fun n w hw t ↦ ?_⟩
  have h := hw.linear_cone one_pos ha t
  rw [one_mul] at h
  exact h.of_profile (abs_nonneg _) fun l ↦ mul_le_mul_of_nonneg_left
    (profile_mono ha.le le_rfl zero_le_one (mul_le_mul_of_nonneg_right hv (abs_nonneg _)) _)
    (by positivity)

/-- A fixed exponential tilt works uniformly as long as the velocity
is strictly above the limiting value. -/
theorem isRotationSpeed_stretched (ha : 0 < a) (hα : 0 < α) (hα' : α < 1) (hv : 2 < v) :
    IsRotationSpeed a α v := by
  obtain ⟨s, C, hs, hC, h⟩ := exists_exponential_profile ha hα hα' hv
  obtain ⟨_, K, hK, hk⟩ := (isRotationSpeed_exponential_iff hs (v := speed s)).mpr le_rfl
  refine ⟨zero_le_two.trans hv.le, K * C, by positivity, fun n w hw t ↦
    (hk n w hw t).of_profile (abs_nonneg _) fun l ↦ ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _ (abs_nonneg t) l) hK.le

end ManyBody.SpinTransfer
