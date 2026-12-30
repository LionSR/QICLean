/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.SharpCone
public import QICLean.ManyBody.Dynamics.SpinTransfer.Stretched
public import QICLean.ManyBody.Dynamics.SpinTransfer.Homogeneous
import Mathlib.Tactic.Linarith

/-!
# Sublinear corrections to speed two

We allow the velocity to depend on the accumulated strength. The
optimal leading coefficient of the sublinear correction can thus be
tested with the same two estimates as a constant velocity.
-/

@[expose] public section

open SpinRotation SimpleGraph Real.LinearCone Filter Topology

namespace ManyBody.SpinTransfer

variable {a α C K v : ℝ}

/-- Uniform propagation with radius `V(L)L`, including the regional
localization error and arbitrary spin commutators. -/
def AdmitsFront (a α : ℝ) (V : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (w : Fin n → ℝ), HasBudget w 1 → ∀ t : ℝ,
    HasLinearCone (pathGraph (n + 1)) (fun _ ↦ Bool)
      (heisenbergEvolution (chain w).hamiltonian t) a α (V |t|) K |t|

/-- The estimate is uniform also over the choice of positive budget. -/
theorem exists_critical_cone (ha : 0 < a) (hα : 0 < α) (hα' : α < 1)
    (hC : criticalWidth a α < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (w : Fin n → ℝ) (J : ℝ), 0 < J → HasBudget w J → ∀ t : ℝ,
      HasLinearCone (pathGraph (n + 1)) (fun _ ↦ Bool)
        (heisenbergEvolution (chain w).hamiltonian t)
        a α (frontSpeed α C (J * |t|)) K (J * |t|) := by
  obtain ⟨K, hK, h⟩ := exists_stretched_amplification ha hα hα' hC
  refine ⟨2 * K, by positivity, fun n w J hJ hw t ↦
    hw.linear_cone_of_amplification hJ hK.le t fun l ↦ ?_⟩
  rw [frontSpeed_mul hα'.le]
  exact h _ (by positivity) _ (Nat.cast_nonneg l)

theorem admitsFront_of_lt (ha : 0 < a) (hα : 0 < α) (hα' : α < 1)
    (hC : criticalWidth a α < C) :
    AdmitsFront a α (frontSpeed α C) := by
  obtain ⟨K, hK, h⟩ := exists_critical_cone ha hα hα' hC
  exact ⟨K, hK, fun n w hw t ↦ by simpa only [one_mul] using h n w 1 one_pos hw t⟩

open Ising Finset

variable {n : ℕ} {t : ℝ} {w : Fin n → ℝ}

/-- Test a cone on the two single-site observables measuring the signal. -/
theorem signal_le_of_cone (ht : 1 ≤ t) (j : Fin (n + 1)) (hj : 0 < j.val)
    (h : HasLinearCone (pathGraph (n + 1)) (fun _ ↦ Bool)
      (heisenbergEvolution (chain w).hamiltonian t) a α v K |t|) :
    signal w j t ≤ K * profile a α (v * t) j.val := by
  have hd : Disjoint ({0} : Finset (Fin (n + 1))) {j} := by
    rw [disjoint_singleton]
    exact ne_of_lt (Fin.lt_def.mpr hj)
  have he := h.commutator hd _ (spinFlip_mem _) _ (detector_mem j) j.val (by
    simp [pathGraph_edist, Nat.dist])
  rw [edge_commutator, norm_spinFlip, norm_detector, card_singleton, card_singleton,
    min_self, Nat.cast_one, abs_of_nonneg (zero_le_one.trans ht), min_eq_left ht,
    mul_one, mul_one, mul_one, mul_one, mul_assoc] at he
  exact (mul_le_mul_iff_right₀ zero_lt_two).mp he

end ManyBody.SpinTransfer
