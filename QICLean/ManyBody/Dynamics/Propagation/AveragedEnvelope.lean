/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.DiameterLocality
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choosing a cutoff from the finite-size profiles

The choice can depend on size, radius and observable. Taking
the infimum before any asymptotic estimate gives one profile
valid for all rates at once.
-/

@[expose] public section

open Real Set

namespace ManyBody

variable {f g : ℕ → ℝ} {d j L R K q : ℕ} {t b p κ z α : ℝ}

/-- The cost is at most linear in time on the unit interval. -/
theorem cutoffPropagation_le_mul (K : ℕ) (b : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (R : ℕ) :
    cutoffPropagation K b t R ≤ t * cutoffPropagation K b 1 R := by
  unfold cutoffPropagation
  rw [← mul_div_assoc, mul_one]
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 * (exp 1 * b)))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm _ t]
  exact div_le_div_of_nonneg_right (by linarith) (exp_pos _).le

theorem cutoffPropagation_antitone (K : ℕ) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    Antitone (cutoffPropagation K b t) := by
  intro i j hij
  unfold cutoffPropagation
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (one_le_exp (by positivity)))
    (exp_pos _) (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (by positivity)))

/-- Cost at a fixed positive cutoff. For a tail density `f` and
strength `g` use `j = 0` for transport and `j = 1` for currents. -/
noncomputable def averagedCost (d j : ℕ) (f g : ℕ → ℝ) (L R K : ℕ) : ℝ :=
  (1 + 2 * exp 1 * |g K|) ^ j *
    (cutoffPropagation K |g K| 1 R + 2 * (L : ℝ) ^ d * |f K|)

/-- Optimize over all positive integer diameter cutoffs. -/
noncomputable def averagedEnvelope (d j : ℕ) (f g : ℕ → ℝ) (L R : ℕ) : ℝ :=
  ⨅ k : ℕ, averagedCost d j f g L R (k + 1)

theorem averagedCost_nonneg (d j : ℕ) (f g : ℕ → ℝ) (L R K : ℕ) :
    0 ≤ averagedCost d j f g L R K := by
  have := cutoffPropagation_nonneg K (abs_nonneg (g K)) zero_le_one R
  unfold averagedCost
  positivity

theorem averagedEnvelope_nonneg (d j : ℕ) (f g : ℕ → ℝ) (L R : ℕ) :
    0 ≤ averagedEnvelope d j f g L R :=
  Real.iInf_nonneg fun _ ↦ averagedCost_nonneg _ _ _ _ _ _ _

theorem averagedEnvelope_le (hK : 0 < K) :
    averagedEnvelope d j f g L R ≤ averagedCost d j f g L R K := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  refine ciInf_le ⟨0, ?_⟩ k
  rintro _ ⟨i, rfl⟩
  exact averagedCost_nonneg _ _ _ _ _ _ _

theorem le_mul_averagedEnvelope {a c : ℝ} (hc : 0 ≤ c)
    (h : ∀ K, 0 < K → a ≤ c * averagedCost d j f g L R K) :
    a ≤ c * averagedEnvelope d j f g L R := by
  rw [averagedEnvelope, Real.mul_iInf_of_nonneg hc]
  exact le_ciInf fun k ↦ h (k + 1) (Nat.succ_pos _)

theorem averagedEnvelope_antitone (d j : ℕ) (f g : ℕ → ℝ) (L : ℕ) :
    Antitone (averagedEnvelope d j f g L) := by
  intro i r hir
  unfold averagedEnvelope
  refine le_ciInf fun k ↦ (averagedEnvelope_le (Nat.succ_pos k)).trans ?_
  unfold averagedCost
  exact mul_le_mul_of_nonneg_left (add_le_add
    (cutoffPropagation_antitone _ (abs_nonneg _) zero_le_one hir) le_rfl) (by positivity)

end ManyBody
