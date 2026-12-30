/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.CriticalProfile
public import QICLean.Analysis.Spin.ModerateAmplitude
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp obstruction at the transition scale

Below the critical width coefficient, a peak of the tilted homogeneous
chain violates the proposed profile by more than any fixed polynomial.
Both the chain length and the position of the witness are explicit
functions of the physical time.
-/

@[expose] public section

open Real Filter Topology Real.LinearCone

namespace SpinRotation

variable {a α b C K t x : ℝ}

theorem frontSite_limit (hα : 0 < α) (hα' : α < 1) (hb : 0 < b) :
    Tendsto (fun t ↦ ((frontSite (frontTilt α) b t).val - 2 * t) / width α t)
      atTop (𝓝 (b ^ 2)) := by
  refine ((moderateTilt_frontTilt hα hα').position hb).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [displacement, time_mul_frontTilt_sq hα'.le ht]

theorem frontAmplitude_limit (hα : 0 < α) (hα' : α < 1) (hb : 0 < b) :
    Tendsto (fun t ↦ log |edgeAmplitude t (frontSite (frontTilt α) b t)| / width α t ^ α)
      atTop (𝓝 (-(2 / 3) * b ^ 3)) := by
  refine ((moderateTilt_frontTilt hα hα').log_amplitude hb).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [time_mul_frontTilt_cube hα'.le ht]

private theorem compare_front (hα : 0 < α) (hα' : α < 1) (hb : 0 < b)
    (hd : C < b ^ 2) (he : 2 / 3 * b ^ 3 < a * (b ^ 2 - C) ^ α) (hK : 0 < K) (p : ℕ) :
    ∀ᶠ t in atTop,
      let j := frontSite (frontTilt α) b t
      2 * t + C * width α t < j.val ∧
        K * t ^ p * profile a α (2 * t + C * width α t) j.val < |edgeAmplitude t j| := by
  have hx := frontSite_limit hα hα' hb
  have hy := (hx.sub_const C).rpow_const (Or.inl (sub_pos.mpr hd).ne' : b ^ 2 - C ≠ 0 ∨ 0 ≤ α)
  have hl := (log_polynomial_div_width hα hα'.le hK p).sub (hy.const_mul a)
  have hl' := hl.eventually_lt (frontAmplitude_limit hα hα' hb) (by linarith)
  filter_upwards [eventually_gt_atTop 0, hl', hx.eventually (lt_mem_nhds hd),
    (moderateTilt_frontTilt hα hα').amplitude_pos hb] with t ht hs h ht'
  let j := frontSite (frontTilt α) b t
  have hw := width_pos α ht
  have hr : 2 * t + C * width α t < j.val := by
    rw [lt_div_iff₀ hw] at h
    unfold j
    linarith
  refine ⟨hr, ?_⟩
  rw [profile, max_eq_left (sub_nonneg.mpr hr.le)]
  apply (log_lt_log_iff (by positivity) ht').mp
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp, ← sub_eq_add_neg]
  change log (K * t ^ p) / width α t ^ α -
    a * ((j.val - 2 * t) / width α t - C) ^ α < _ at hs
  rw [show (j.val - 2 * t) / width α t - C = (j.val - (2 * t + C * width α t)) / width α t by
    field_simp
    ring, div_rpow (sub_nonneg.mpr hr.le) hw.le, ← mul_div_assoc, ← sub_div] at hs
  exact (div_lt_div_iff_of_pos_right (rpow_pos_of_pos hw α)).mp hs

/-- Every smaller radius coefficient fails, even with arbitrary
polynomial losses. A single coefficient already witnesses failure. -/
theorem front_witness (ha : 0 < a) (hα : 0 < α) (hα' : α < 1)
    (hC : C < criticalWidth a α) (hK : 0 < K) (p : ℕ) :
    ∀ᶠ t in atTop,
      let j := frontSite (frontTilt α) (criticalTilt a α) t
      2 * t + C * width α t < j.val ∧
        K * t ^ p * profile a α (2 * t + C * width α t) j.val < |edgeAmplitude t j| := by
  refine compare_front hα hα' (criticalTilt_pos ha hα) (hC.trans ?_)
    (beyond_contact ha hα hα'.le hC) hK p
  apply sub_pos.mp
  rw [contact_distance]
  have hb := criticalTilt_pos ha hα
  positivity

end SpinRotation
