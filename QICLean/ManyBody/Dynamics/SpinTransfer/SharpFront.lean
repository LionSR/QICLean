/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.CriticalSpeed
public import QICLean.Analysis.Spin.FrontWitness
import Mathlib.Tactic.Linarith

/-!
# Optimal stretched-exponential front of the rotation chains

A one-site spin flip and a one-site detector in a homogeneous chain
force the leading coefficient of the excess width. The obstruction
holds at all sufficiently large times, even for polynomial losses.
The upper bound holds for all observables and all spatially varying
signed couplings.
-/

@[expose] public section

open SpinRotation SimpleGraph Real.LinearCone Filter Topology

namespace ManyBody.SpinTransfer

variable {a α C K v : ℝ}

/-- The single-site signal beats any smaller front, including any
polynomial prefactor in the volume. -/
theorem signal_beyond_front (ha : 0 < a) (hα : 0 < α) (hα' : α < 1)
    (hC : C < criticalWidth a α) (hK : 0 < K) (p : ℕ) :
    ∀ᶠ t in atTop,
      let j := frontSite (frontTilt α) (criticalTilt a α) t
      0 < j.val ∧ 2 * t + C * width α t < j.val ∧
        K * (testSize t + 1 : ℝ) ^ p * profile a α (2 * t + C * width α t) j.val <
          signal (uniformWeights (testSize t)) j t := by
  have hb := criticalTilt_pos ha hα
  filter_upwards [eventually_ge_atTop 1,
    (frontSite_limit hα hα' hb).eventually (lt_mem_nhds (sq_pos_of_pos hb)),
    front_witness ha hα hα' hC (show 0 < K * 16 ^ p by positivity) p] with t ht hj he
  let j := frontSite (frontTilt α) (criticalTilt a α) t
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hp : 0 < (j.val : ℝ) := by
    rw [lt_div_iff₀ (width_pos α ht')] at hj
    unfold j
    linarith
  refine ⟨by exact_mod_cast hp, he.1, lt_of_le_of_lt ?_ (he.2.trans_le
    (edgeAmplitude_le_signal t j))⟩
  rw [mul_assoc K (16 ^ p), ← mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (testSize_le ht) _) hK.le) (profile_pos _ _ _ _).le

/-- Necessary lower bound for arbitrary time-dependent velocities. -/
theorem AdmitsFront.eventually_lt {V : ℝ → ℝ} (h : AdmitsFront a α V)
    (ha : 0 < a) (hα : 0 < α) (hα' : α < 1) (hC : C < criticalWidth a α) :
    ∀ᶠ t in atTop, 2 * t + C * width α t < V t * t := by
  obtain ⟨K, hK, h⟩ := h
  filter_upwards [eventually_ge_atTop 1, signal_beyond_front ha hα hα' hC hK 0] with t ht he
  let j := frontSite (frontTilt α) (criticalTilt a α) t
  have hu := signal_le_of_cone ht j he.1 (h _ _ (hasBudget_uniform _) t)
  rw [abs_of_nonneg (zero_le_one.trans ht)] at hu
  have hs := he.2.2
  rw [pow_zero, mul_one] at hs
  by_contra! hn
  exact hs.not_ge (hu.trans (mul_le_mul_of_nonneg_left
    (profile_mono ha.le le_rfl hα.le hn _) hK.le))

/-- At a strictly stretched rate, two is the infimum speed and is not
attained by a purely linear radius. -/
theorem isRotationSpeed_stretched_iff (ha : 0 < a) (hα : 0 < α) (hα' : α < 1) :
    IsRotationSpeed a α v ↔ 2 < v := by
  refine ⟨fun h ↦ ?_, isRotationSpeed_stretched ha hα hα'⟩
  have hh : AdmitsFront a α (fun _ ↦ v) := h.2
  obtain ⟨t, ht, he⟩ := ((eventually_gt_atTop 0).and
    (hh.eventually_lt ha hα hα' (criticalWidth_pos ha hα hα'.le))).exists
  rw [zero_mul, add_zero] at he
  exact (mul_lt_mul_iff_left₀ ht).mp he

/-- Sharp leading width. The lower bound also excludes any radius
with a correction of smaller order. -/
theorem isGLB_frontWidth (ha : 0 < a) (hα : 0 < α) (hα' : α < 1) :
    IsGLB {c : ℝ | AdmitsFront a α (frontSpeed α c)} (criticalWidth a α) := by
  constructor
  · intro c hc
    change AdmitsFront a α (frontSpeed α c) at hc
    by_contra! h
    obtain ⟨t, ht⟩ := (hc.eventually_lt ha hα hα' h).exists
    rw [frontSpeed_mul hα'.le] at ht
    exact ht.false
  intro d hd
  by_contra! h
  obtain ⟨c, h₁, h₂⟩ := exists_between h
  exact h₂.not_ge (hd (show c ∈ {c : ℝ | AdmitsFront a α (frontSpeed α c)}
    from admitsFront_of_lt ha hα hα' h₁))

end ManyBody.SpinTransfer
