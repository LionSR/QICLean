/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.ModerateTilt
import QICLean.Analysis.Spin.SecantBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moderate deviations of a one-site packet

The maximizing site at tilt `b u` has excess position `b² t u²`
and log-amplitude `-(2/3)b³ t u³` to leading order. Both conclusions
hold on finite, linearly growing paths. They do not require asymptotic
expansions of special functions.
-/

@[expose] public section

open Real Filter Topology

namespace SpinRotation

variable {u : ℝ → ℝ} {b t α : ℝ}

/-- Site selected by a time-dependent exponential tilt. -/
noncomputable def frontSite (u : ℝ → ℝ) (b t : ℝ) : Fin (testSize t + 1) :=
  peak (testSize t) (b * u t) t

/-- Excess position, rescaled by the natural displacement at tilt `u`. -/
noncomputable def displacement (u : ℝ → ℝ) (b t : ℝ) : ℝ :=
  ((frontSite u b t).val - 2 * t) / (t * u t ^ 2)

theorem ModerateTilt.position (h : ModerateTilt u) (hb : 0 < b) :
    Tendsto (displacement u b) atTop (𝓝 (b ^ 2)) := by
  refine tendsto_of_cubic_secants hb fun c hc d hd ↦ ?_
  have hl := ((tendsto_excess h.small h.pos hc.le).sub
    (tendsto_excess h.small h.pos hb.le)).add h.volume
  rw [add_zero] at hl
  filter_upwards [h.eventually b, hl.eventually (gt_mem_nhds hd)] with t ht hlt
  obtain ⟨ht, hp, hn⟩ := ht
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hsec := peak_secant (mul_pos hb hp).le ht hn (mul_pos hc hp).le
  refine lt_of_le_of_lt ?_ hlt
  unfold displacement frontSite
  field_simp
  linarith

theorem ModerateTilt.amplitude_pos (h : ModerateTilt u) (hb : 0 < b) :
    ∀ᶠ t in atTop, 0 < |edgeAmplitude t (frontSite u b t)| := by
  filter_upwards [h.eventually b] with t ht
  exact (exp_pos _).trans_le (peak_lower (mul_pos hb ht.2.1).le ht.1 ht.2.2)

/-- Exact exponential scale at the selected sites, including the
constant in the rate function. -/
theorem ModerateTilt.log_amplitude (h : ModerateTilt u) (hb : 0 < b) :
    Tendsto (fun t ↦ log |edgeAmplitude t (frontSite u b t)| / (t * u t ^ 3)) atTop
      (𝓝 (-(2 / 3) * b ^ 3)) := by
  have hl := (tendsto_excess h.small h.pos hb.le).sub ((h.position hb).const_mul b)
  rw [show b ^ 3 / 3 - b * b ^ 2 = -(2 / 3) * b ^ 3 by ring] at hl
  have hk := hl.sub h.volume
  rw [sub_zero] at hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hk hl ?_ ?_
  · filter_upwards [h.eventually b] with t ht
    obtain ⟨ht, hp, hn⟩ := ht
    have ht' : 0 < t := zero_lt_one.trans_le ht
    have h₁ := log_le_log (exp_pos _) (peak_lower (mul_pos hb hp).le ht hn)
    rw [log_exp] at h₁
    unfold displacement frontSite
    field_simp
    linarith
  filter_upwards [h.eventually b, h.amplitude_pos hb] with t ht hpos
  obtain ⟨ht, hp, _⟩ := ht
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have h₁ := log_le_log hpos (edgeAmplitude_upper (mul_pos hb hp).le ht'.le _)
  rw [log_exp] at h₁
  unfold displacement
  field_simp
  rw [mul_comm b (u t)] at h₁
  linarith

end SpinRotation
