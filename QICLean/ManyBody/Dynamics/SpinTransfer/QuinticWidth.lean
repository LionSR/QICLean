/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.SharpFront
public import QICLean.ManyBody.Dynamics.SpinTransfer.FifthOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-order threshold for arbitrary rotation-chain observables

When `2/3 < α < 1`, the sharp first coefficient alone fails. The
next width is `R^(2α-1)` and its threshold coefficient is the fourth
power of the critical tilt multiplier divided by sixty.
-/

@[expose] public section

open SpinRotation SimpleGraph Real.LinearCone Filter Topology

namespace ManyBody.SpinTransfer

variable {a α C K v : ℝ}

open Real

variable {d : ℝ}

private theorem eventual_second_profile (ha : 0 < a) (hα : 2 / 3 < α) (hα' : α < 1)
    (hd : secondWidth a α < d) (hK : 0 < K) (p : ℕ) :
    ∀ᶠ t in atTop, ∀ l : ℝ,
      let s := criticalTilt a α * frontTilt α t
      min 1 (K * t ^ p * exp (2 * sinh s * t - s * l)) ≤
        profile a α (secondSpeed a α d t * t) l := by
  have hp : 0 < α := by linarith
  have hb := criticalTilt_pos ha hp
  have hm := moderateTilt_frontTilt hp hα'
  have h := (tendsto_polynomial_div_fifth hα hα'.le hK p).add
    (tendsto_fifth hm.small hm.pos tendsto_const_nhds hb)
  rw [zero_add] at h
  have he : criticalTilt a α ^ 5 / 60 < criticalTilt a α * d := by
    unfold secondWidth at hd
    linarith only [mul_lt_mul_of_pos_left hd hb]
  filter_upwards [eventually_gt_atTop 0, h.eventually (gt_mem_nhds he)] with t ht hs
  have hu := frontTilt_pos α ht
  intro l
  simpa only [exp_zero, one_mul] using min_le_second_profile ha hp hα'.le ht
    (d := d) (show 0 < K * t ^ p by positivity) (le_refl 0) (by
      field_simp at hs
      rw [mul_comm (frontTilt α t) (criticalTilt a α)] at hs
      linarith) l

theorem admitsFront_second (ha : 0 < a) (hα : 2 / 3 < α) (hα' : α < 1)
    (hd : secondWidth a α < d) : AdmitsFront a α (secondSpeed a α d) := by
  have hp : 0 < α := by linarith
  have hb := criticalTilt_pos ha hp
  have hd' := (secondWidth_pos ha hp).trans hd
  have hc := criticalWidth_pos ha hp hα'.le
  have hp' := eventual_second_profile ha hα hα' hd
    (show 0 < 4 / criticalTilt a α by positivity) 1
  simp only [pow_one] at hp'
  obtain ⟨K, hK, h⟩ := exists_amplification_of_eventual ha hp hα' hb
    (R := fun L ↦ secondSpeed a α d L * L) (fun L hL ↦ by
      rw [secondSpeed, frontSpeed_mul hα'.le]
      unfold width
      positivity) hp'
  refine ⟨2 * K, by positivity, fun n w hw t ↦ ?_⟩
  have hh := hw.linear_cone_of_amplification one_pos hK.le t (a := a) (α := α)
    (v := secondSpeed a α d |t|) (fun l ↦ by
      rw [one_mul]
      exact h _ (abs_nonneg _) _ (Nat.cast_nonneg l))
  rwa [one_mul] at hh

/-- Late-time lower bound on every admissible profile, including
ones whose correction varies irregularly with time. -/
theorem AdmitsFront.eventually_lt_second {V : ℝ → ℝ} (h : AdmitsFront a α V)
    (ha : 0 < a) (hα : 2 / 3 < α) (hα' : α < 1) (hd : d < secondWidth a α) :
    ∀ᶠ t in atTop, secondSpeed a α d t * t < V t * t := by
  obtain ⟨K, hK, h⟩ := h
  filter_upwards [eventually_ge_atTop 1, signal_beyond_second ha hα hα' hd hK 0] with t ht he
  have hu := signal_le_of_cone ht _ he.1 (h _ _ (hasBudget_uniform _) t)
  rw [abs_of_nonneg (zero_le_one.trans ht)] at hu
  have hs := he.2.2
  rw [pow_zero, mul_one] at hs
  by_contra! hn
  exact hs.not_ge (hu.trans (mul_le_mul_of_nonneg_left
    (profile_mono ha.le le_rfl (by linarith : 0 ≤ α) hn _) hK.le))

theorem isGLB_secondWidth (ha : 0 < a) (hα : 2 / 3 < α) (hα' : α < 1) :
    IsGLB {d : ℝ | AdmitsFront a α (secondSpeed a α d)} (secondWidth a α) := by
  constructor
  · intro d hd
    change AdmitsFront a α (secondSpeed a α d) at hd
    by_contra! h
    obtain ⟨t, ht⟩ := (hd.eventually_lt_second ha hα hα' h).exists
    exact ht.false
  intro c hc
  by_contra! h
  obtain ⟨d, h₁, h₂⟩ := exists_between h
  exact h₂.not_ge (hc (show d ∈ {d : ℝ | AdmitsFront a α (secondSpeed a α d)}
    from admitsFront_second ha hα hα' h₁))

theorem not_admitsFront_critical (ha : 0 < a) (hα : 2 / 3 < α) (hα' : α < 1) :
    ¬ AdmitsFront a α (frontSpeed α (criticalWidth a α)) := by
  intro h
  have hp := secondWidth_pos ha (by linarith : 0 < α)
  obtain ⟨t, ht⟩ := (h.eventually_lt_second ha hα hα' hp).exists
  simp [secondSpeed] at ht

end ManyBody.SpinTransfer
