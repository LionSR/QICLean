/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.QuinticWidth
import QICLean.Analysis.Spin.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Attainment of the first coefficient for edge signals

The exact tilted energy bound on the signal has no tilt-dependent
prefactor. Consequently bounded fifth-order growth is sufficient at
the threshold, including `α=2/3`. Above it, the converse already
follows from the homogeneous chain.
-/

@[expose] public section

open SpinRotation SimpleGraph Real.LinearCone Filter Topology

namespace ManyBody.SpinTransfer

variable {a α C K v : ℝ}

open Real

/-- All edge spins, with no restriction on chain length, coupling
signs or time. -/
def AdmitsEdgeFront (a α : ℝ) (V : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (w : Fin n → ℝ), HasBudget w 1 →
    ∀ (t : ℝ) (j : Fin (n + 1)), signal w j t ≤ K * profile a α (V |t| * |t|) j.val

theorem AdmitsFront.edge {V : ℝ → ℝ} (h : AdmitsFront a α V) (hV : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hα : 0 < α) : AdmitsEdgeFront a α V := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨max 1 K, by positivity, fun n w hw t j ↦ ?_⟩
  by_cases hj : 0 < j.val
  · have hd : Disjoint ({0} : Finset (Fin (n + 1))) {j} :=
      Finset.disjoint_singleton.mpr (ne_of_lt (Fin.lt_def.mpr hj))
    have he := (h n w hw t).commutator hd _ (Ising.spinFlip_mem _) _ (detector_mem j) j.val (by
      simp [pathGraph_edist, Nat.dist])
    simp only [edge_commutator, Ising.norm_spinFlip, norm_detector, Finset.card_singleton,
      min_self, Nat.cast_one, mul_one, mul_assoc] at he
    refine ((mul_le_mul_iff_right₀ zero_lt_two).mp he).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hK.le (min_le_left _ _)).trans (le_max_right _ _))
      (profile_pos _ _ _ _).le
  have h₁ : (j.val : ℝ) ≤ V |t| * |t| := by
    rw [show j.val = 0 by omega, Nat.cast_zero]
    exact mul_nonneg (hV _ (abs_nonneg _)) (abs_nonneg _)
  rw [profile_of_le a hα h₁, mul_one]
  exact (signal_le_one _ _ _).trans (le_max_left _ _)

private theorem signal_critical_large (ha : 0 < a) (hα : 0 < α) (hα' : α ≤ 2 / 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ L in atTop, ∀ l : ℝ,
      let s := criticalTilt a α * frontTilt α L
      min 1 (exp (2 * sinh s * L - s * l)) ≤ K * profile a α
        (frontSpeed α (criticalWidth a α) L * L) l := by
  let b := criticalTilt a α
  have hb : 0 < b := criticalTilt_pos ha hα
  have hh : α < 1 := by linarith
  have h := (tendsto_frontTilt hh).const_mul b
  rw [mul_zero] at h
  refine ⟨exp (b ^ 5 / 30), exp_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop 1, h.eventually (gt_mem_nhds zero_lt_one)] with L hL hs
  have ht := zero_lt_one.trans_le hL
  have hu := frontTilt_pos α ht
  have hf : fifth (b * frontTilt α L) * L ≤ b ^ 5 / 30 := by
    have he := excess_upper (mul_pos hb hu).le hs.le
    have he' := mul_le_mul_of_nonneg_left (time_mul_frontTilt_fifth_le hα' hL) (pow_pos hb 5).le
    unfold fifth
    linarith only [mul_le_mul_of_nonneg_right he ht.le, he']
  intro l
  simpa only [one_mul, secondSpeed, zero_mul, add_zero] using
    min_le_second_profile ha hα hh.le ht (d := 0) one_pos (show 0 ≤ b ^ 5 / 30 by positivity)
      (by simpa only [log_one, zero_add, mul_zero, zero_mul, sub_zero] using hf) l

/-- Exact endpoint classification for the optimal local prediction
error of an edge spin. -/
theorem admitsEdgeFront_critical_iff (ha : 0 < a) (hα : 0 < α) (hα' : α < 1) :
    AdmitsEdgeFront a α (frontSpeed α (criticalWidth a α)) ↔ α ≤ 2 / 3 := by
  constructor
  · rintro ⟨K, hK, h⟩
    by_contra! hh
    obtain ⟨t, ht, he⟩ := ((eventually_ge_atTop 0).and
      (signal_beyond_second ha hh hα' (secondWidth_pos ha hα) hK 0)).exists
    have hs := he.2.2
    simp only [pow_zero, mul_one, secondSpeed, zero_mul, add_zero] at hs
    have hu := h _ _ (hasBudget_uniform (testSize t)) t
      (frontSite (frontTilt α) (criticalTilt a α) t)
    rw [abs_of_nonneg ht] at hu
    exact hs.not_ge hu
  intro hh
  obtain ⟨K, hK, he⟩ := signal_critical_large ha hα hh
  obtain ⟨T, ht⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and he)
  obtain ⟨C, _, hc⟩ := exists_power_le_linear ha hα hα' one_pos
  have hb := criticalTilt_pos ha hα
  have hw := criticalWidth_pos ha hα hα'.le
  refine ⟨max K (exp (2 * sinh 1 * T + C)), by positivity, fun n w h t j ↦ ?_⟩
  have hp := (profile_pos a α (frontSpeed α (criticalWidth a α) |t| * |t|) j.val).le
  rcases le_total T |t| with hT | hT
  · obtain ⟨h₁, h₂⟩ := ht _ hT
    have hu := h.signal_le (mul_pos hb (frontTilt_pos α h₁)).le j t
    rw [one_mul] at hu
    exact (le_min (signal_le_one _ _ _) hu).trans
      ((h₂ j.val).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp))
  refine le_trans (h.signal_le zero_le_one j t) (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hp))
  rw [one_mul, one_mul, frontSpeed_mul hα'.le, profile, ← exp_add, exp_le_exp]
  have hx := max_le (sub_le_self (j.val : ℝ) (show 0 ≤ 2 * |t| + criticalWidth a α *
    width α |t| by unfold width; positivity)) (Nat.cast_nonneg _)
  linarith only [hx, hc _ (le_max_right ((j.val : ℝ) - (2 * |t| +
    criticalWidth a α * width α |t|)) 0),
    mul_le_mul_of_nonneg_left hT (show 0 ≤ 2 * sinh 1 by positivity)]

end ManyBody.SpinTransfer
