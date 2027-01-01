/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.HeatSemigroup
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Northcott
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leading term of a heat correlation

Shift the energies by the least energy in the support of a vector.
Replacing negative shifted energies by zero has no effect on that
vector. The resulting heat semigroup is contractive on the whole
space, and its limit is the desired leading coefficient.
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace HilbertBasis.IsHeatSemigroup

variable {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : HilbertBasis J ℝ E} {d : J → ℝ} {S : ℝ → E →L[ℝ] E} {x : E} {m : ℝ}

/-- Raising energies below a threshold does not affect a vector with
no coefficients below it. On this vector one can shift the remaining
energies down and keep a contractive evolution. -/
theorem exists_shift (h : v.IsHeatSemigroup d S)
    (hx : ∀ j, v.repr x j ≠ 0 → m ≤ d j) :
    ∃ T : ℝ → E →L[ℝ] E, v.IsHeatSemigroup (fun j ↦ max (d j - m) 0) T ∧
      ∀ t, 0 ≤ t → T t x = Real.exp (m * t) • S t x := by
  obtain ⟨T, hT⟩ := v.exists_heatSemigroup (d := fun j ↦ max (d j - m) 0)
    (fun j ↦ le_max_right ..)
  refine ⟨T, hT, fun t ht ↦ v.repr.injective (lp.ext (funext fun j ↦ ?_))⟩
  rw [hT.repr _ ht, v.repr_apply_apply (_ • _), real_inner_smul_right,
    ← v.repr_apply_apply (S t x), h.repr _ ht]
  by_cases hj : v.repr x j = 0
  · rw [hj, mul_zero, mul_zero, mul_zero]
  rw [max_eq_left (sub_nonneg.mpr (hx _ hj)), ← mul_assoc, ← Real.exp_add,
    show -(d j - m) * t = m * t + -d j * t by ring]

/-- At every time the heat correlation lies between the squared norms
of the limiting vector and the initial vector. -/
theorem inner_bounds (h : v.IsHeatSemigroup d S)
    {z : E} (hz : Tendsto (fun t ↦ S t x) atTop (𝓝 z)) (t : ℝ) (ht : 0 ≤ t) :
    ‖z‖ ^ 2 ≤ ⟪x, S t x⟫_ℝ ∧ ⟪x, S t x⟫_ℝ ≤ ‖x‖ ^ 2 := by
  have ha : 0 ≤ t / 2 := by positivity
  have he : ⟪x, S t x⟫_ℝ = ‖S (t / 2) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, (h.symmetric _ ha).apply_clm]
    exact congrArg (fun T : E →L[ℝ] E ↦ ⟪x, T x⟫_ℝ)
      ((congrArg S (add_halves t)).symm.trans (h.add _ _ ha ha))
  rw [he]
  refine ⟨pow_le_pow_left₀ (norm_nonneg _) ?_ 2,
    pow_le_pow_left₀ (norm_nonneg _) (h.norm_le _ ha _) 2⟩
  refine le_of_tendsto hz.norm ?_
  filter_upwards [eventually_ge_atTop (t / 2)] with s hs
  have H := h.norm_le _ (sub_nonneg.mpr hs) (S (t / 2) x)
  change ‖(S (s - t / 2) * S (t / 2)) x‖ ≤ _ at H
  rw [← h.add _ _ (sub_nonneg.mpr hs) ha, sub_add_cancel] at H
  exact H

/-- The rescaled orbit converges to the component at the threshold.
The square of its norm is the exact leading coefficient of the
autocorrelation, with a lower bound valid even at finite time. -/
theorem leading_term (h : v.IsHeatSemigroup d S)
    (hx : ∀ j, v.repr x j ≠ 0 → m ≤ d j) :
    ∃ z, (∀ j, v.repr z j = if d j = m then v.repr x j else 0) ∧
      Tendsto (fun t ↦ Real.exp (m * t) • S t x) atTop (𝓝 z) ∧
      Tendsto (fun t ↦ Real.exp (m * t) * ⟪x, S t x⟫_ℝ) atTop (𝓝 (‖z‖ ^ 2)) ∧
      ∀ t, 0 ≤ t → ‖z‖ ^ 2 ≤ Real.exp (m * t) * ⟪x, S t x⟫_ℝ ∧
        Real.exp (m * t) * ⟪x, S t x⟫_ℝ ≤ ‖x‖ ^ 2 := by
  obtain ⟨T, hT, he⟩ := h.exists_shift hx
  obtain ⟨z, hl, hf, hz⟩ := hT.exists_limit x
  have hh : ⟪x, z⟫_ℝ = ‖z‖ ^ 2 := by
    have hc : Tendsto (fun _ : ℝ ↦ z) atTop (𝓝 z) := tendsto_const_nhds
    rw [← real_inner_self_eq_norm_sq]
    refine tendsto_nhds_unique tendsto_const_nhds ((hl.inner (𝕜 := ℝ) hc).congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ((hT.symmetric t ht).apply_clm _ _).trans (congrArg (⟪x, ·⟫_ℝ) (hf t ht))
  refine ⟨z, fun j ↦ ?_, hl.congr' ?_, ?_, fun t ht ↦ ?_⟩
  · rw [hz]
    by_cases hj : v.repr x j = 0
    · simp [hj]
    simp only [max_eq_left (sub_nonneg.mpr (hx _ hj)), sub_eq_zero]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact he t ht
  · rw [← hh]
    have hc : Tendsto (fun _ : ℝ ↦ x) atTop (𝓝 x) := tendsto_const_nhds
    refine (hc.inner (𝕜 := ℝ) hl).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (congrArg (⟪x, ·⟫_ℝ) (he t ht)).trans (real_inner_smul_right ..)
  · simpa only [he t ht, real_inner_smul_right] using hT.inner_bounds hl t ht

/-- For a nonzero vector and energies with finite sublevels, the
leading rate is attained by a basis element in the support. -/
theorem exists_leading_rate (h : v.IsHeatSemigroup d S)
    (hfin : ∀ a : ℝ, {j | d j ≤ a}.Finite) (hx : x ≠ 0) :
    ∃ i, v.repr x i ≠ 0 ∧ (∀ j, v.repr x j ≠ 0 → d i ≤ d j) ∧
      ∃ c : ℝ, 0 < c ∧
        Tendsto (fun t ↦ Real.exp (d i * t) * ⟪x, S t x⟫_ℝ) atTop (𝓝 c) ∧
        ∀ t, 0 ≤ t → c * Real.exp (-d i * t) ≤ ⟪x, S t x⟫_ℝ ∧
          ⟪x, S t x⟫_ℝ ≤ ‖x‖ ^ 2 * Real.exp (-d i * t) := by
  have hn : {j | v.repr x j ≠ 0}.Nonempty := by
    by_contra hzero
    apply hx
    refine v.repr.injective (lp.ext (funext fun j ↦ ?_))
    rw [v.repr_apply_apply (0 : E), inner_zero_right]
    exact not_ne_iff.mp fun hj ↦ hzero ⟨j, hj⟩
  let : Northcott d := ⟨hfin⟩
  obtain ⟨i, hi, hm⟩ := Northcott.exists_min_image d _ hn
  obtain ⟨z, hz, _, hl, hb⟩ := h.leading_term (x := x) (m := d i) hm
  have hne : z ≠ 0 := by
    intro he
    have H := hz i
    rw [ite_eq_left rfl, he, v.repr_apply_apply, inner_zero_right] at H
    exact hi H.symm
  refine ⟨i, hi, hm, ‖z‖ ^ 2, pow_pos (norm_pos_iff.mpr hne) _, hl, fun t ht ↦ ?_⟩
  have hp := Real.exp_pos (-d i * t)
  have he : Real.exp (d i * t) * ⟪x, S t x⟫_ℝ * Real.exp (-d i * t) = ⟪x, S t x⟫_ℝ := by
    rw [mul_right_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  exact ⟨(mul_le_mul_of_nonneg_right (hb t ht).1 hp.le).trans_eq he,
    he.symm.trans_le (mul_le_mul_of_nonneg_right (hb t ht).2 hp.le)⟩

end HilbertBasis.IsHeatSemigroup

/-- A positive finite leading coefficient determines the logarithmic
decay rate. -/
theorem Real.tendsto_neg_log_div_of_exp_mul {f : ℝ → ℝ} {m c : ℝ}
    (hc : 0 < c) (h : Tendsto (fun t ↦ Real.exp (m * t) * f t) atTop (𝓝 c)) :
    Tendsto (fun t ↦ -Real.log (f t) / t) atTop (𝓝 m) := by
  have H := (h.log hc.ne').div_atTop (tendsto_id (α := ℝ))
  have hl := (tendsto_const_nhds (x := m)).sub H
  rw [sub_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually (lt_mem_nhds hc)] with t ht ht'
  have hf : 0 < f t := pos_of_mul_pos_right ht' (Real.exp_pos _).le
  change m - Real.log (Real.exp (m * t) * f t) / t = _
  rw [Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp,
    add_div, mul_div_cancel_right₀ _ ht.ne', neg_div]
  ring
