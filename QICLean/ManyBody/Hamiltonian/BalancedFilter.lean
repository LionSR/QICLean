/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.ShortFilter
public import QICLean.Analysis.Calculus.AnalyticClustering
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A uniform tradeoff for filtering with a propagation bound

For any fixed fraction `κ < 1` of the spectral exponent, reserve half the
unused gap for the taper and half to absorb its cost. The resulting bound
on mean duration depends only on the gap and `κ`, even if the speed varies.
-/

@[expose] public section

open Real Matrix ManyBody Telegraph SineStrip
open scoped Matrix.Norms.L2Operator

namespace Telegraph

variable {T γ δ ε v κ w : ℝ} {n : Type*} [Fintype n] [DecidableEq n]
  {H P : Matrix n n ℂ} {μ : Window T}

/-- Keep a fraction `κ` of the analytic exponent at this cost in mean time. -/
noncomputable def durationCost (δ κ : ℝ) := π ^ 2 / (δ * (1 - κ))

theorem durationCost_pos (hδ : 0 < δ) (hκ : κ < 1) : 0 < durationCost δ κ :=
  div_pos (by positivity) (mul_pos hδ (sub_pos.mpr hκ))

theorem Window.HasFilterBounds.mono {L L' b b' r r' : ℝ} (h : μ.HasFilterBounds H P v L b r)
    (hL : L ≤ L') (hb : b ≤ b') (hr : r ≤ r') :
    μ.HasFilterBounds H P v L' b' r' :=
  ⟨h.duration.trans hL, h.growth.trans hb, fun A ↦ (h.residual A).trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _))⟩

private theorem filterLoss_le (hT : 0 ≤ T) (hε : 0 ≤ ε) :
    filterLoss ε T ≤ 2 * exp (T * ε) := by
  unfold filterLoss
  split
  · subst ε
    norm_num
  unfold taperLoss
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (add_one_le_exp _)) zero_le_two
  rw [add_comm, mul_comm T]
  exact add_le_add_left (div_le_self (by positivity) (by linarith [pi_gt_three])) _

private theorem loss_over_cosh (hT : 0 ≤ T) (hε : 0 ≤ ε) (γ : ℝ) :
    filterLoss ε T / cosh (T * γ) ≤ 4 * exp (-(T * (γ - ε))) := by
  have he : exp (T * γ) / 2 ≤ cosh (T * γ) := by
    rw [cosh_eq]
    linarith [exp_pos (-(T * γ))]
  refine (div_le_div_of_nonneg_right (filterLoss_le hT hε) (cosh_pos _).le).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) he).trans_eq ?_
  rw [show -(T * (γ - ε)) = T * ε - T * γ by ring, exp_sub]
  ring

private theorem filter_growth {b : ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hd : γ ≤ δ)
    (hε : 0 ≤ ε) (hr : filterLoss ε T / cosh (T * γ) ≤ b)
    (he : exp (T * √(δ ^ 2 + v ^ 2)) = w) :
    filterLoss ε T * exp (T * √(γ ^ 2 + v ^ 2)) / cosh (T * γ) ≤ b * w := by
  rw [mul_div_right_comm, ← he]
  have hb : 0 ≤ b := (div_nonneg (filterLoss_pos hε hT).le (cosh_pos _).le).trans hr
  gcongr

end Telegraph

namespace ManyBody.IsLowEnergyPatch

variable {T γ δ ε v κ w : ℝ} {n : Type*} [Fintype n] [DecidableEq n]
  {H P : Matrix n n ℂ} {μ : Window T}

private theorem balanced (hδ : 0 < δ) (hw : 1 ≤ w) (v : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ exp (T * √(δ ^ 2 + v ^ 2)) = w ∧
      exp (-(T * δ)) = (1 / w) ^ stripPower δ v := by
  have hp := zero_lt_one.trans_le hw
  obtain ⟨T, hT, he, hr⟩ := balance_time hδ (one_div_pos.mpr hp)
    ((one_div_le_one_div_of_le one_pos hw).trans_eq (one_div_one)) v
  rw [div_mul_eq_mul_div, one_mul, div_eq_iff hp.ne', one_mul] at he
  exact ⟨T, hT, he, hr⟩

/-- **Any fraction of the analytic exponent at bounded cost**. The bounds hold
simultaneously for every observable. A local error of the form
`(exp (v |t|) - 1) / w` incurs the same cost as a spectral error. -/
theorem exists_rateFilter (hP : IsLowEnergyPatch H P 0 δ) (hH : H.IsHermitian)
    (hδ : 0 < δ) (hv : 0 ≤ v) (hκ : 0 ≤ κ) (hκ' : κ < 1) (hw : 1 ≤ w) :
    ∃ T : ℝ, 0 ≤ T ∧ ∃ μ : Window T, μ.size ≤ 2 * Fintype.card n + 3 ∧
      μ.HasFilterBounds H P v (durationCost δ κ)
        (4 * (1 / w) ^ (κ * stripPower δ v) * w) (4 * (1 / w) ^ (κ * stripPower δ v)) := by
  obtain ⟨T, hT, he, hr⟩ := balanced hδ hw v
  let ε := δ * (1 - κ) / 2
  let γ := δ - ε
  have hε : 0 < ε := half_pos (mul_pos hδ (sub_pos.mpr hκ'))
  have hm : ε ≤ γ := by unfold γ ε; nlinarith
  have hd : γ + ε = δ := sub_add_cancel _ _
  obtain ⟨μ, hμ, hf⟩ := hP.exists_timeFilter hH hε.le hm hd.le hT hv
  have hl : timeBudget ε T ≤ durationCost δ κ := by
    refine (timeBudget_le_shortTime hε _).trans_eq ?_
    rw [shortTime, durationCost, show 2 * ε = δ * (1 - κ) by unfold ε; ring]
  have hb : filterLoss ε T / cosh (T * γ) ≤ 4 * (1 / w) ^ (κ * stripPower δ v) := by
    refine (Telegraph.loss_over_cosh hT hε.le γ).trans_eq ?_
    rw [mul_comm κ, rpow_mul (by positivity : 0 ≤ 1 / w), ← hr, ← exp_mul]
    congr 2
    unfold γ ε
    ring
  exact ⟨T, hT, μ, hμ, hf.mono hl (Telegraph.filter_growth hT
    (hε.le.trans hm) (sub_le_self _ hε.le) hε.le hb he) hb⟩

end ManyBody.IsLowEnergyPatch
