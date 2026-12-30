/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.IsingInformation
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Polarization and effective field

Under partial observation, a spin polarization `tanh t` becomes `a tanh t`.
The shift in the conjugate field is cubic. Its thermodynamic cost is the
Bregman divergence of `log ∘ cosh` and is of sixth order, with an exact coefficient.
-/

@[expose] public section

open Filter Topology Set

namespace Real

/-- Derivative of the inverse polarization on the physical interval. -/
theorem hasDerivAt_artanh {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt artanh (1 / (1 - x ^ 2)) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := sub_pos.mpr hx.2
  have h := ((((hasDerivAt_id' x).const_add 1).div
    ((hasDerivAt_id' x).const_sub 1) hm.ne').log (div_pos hp hm).ne').const_mul (1 / 2)
  have he : artanh =ᶠ[𝓝 x] fun y ↦ 1 / 2 * log ((1 + y) / (1 - y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact artanh_eq_half_log (Ioo_subset_Icc_self hy)
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert h using 1
  simp only [Pi.div_apply]
  rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
  field_simp
  ring

/-- Effective coupling after a fraction `a` of the polarization is retained. -/
noncomputable def effectiveField (a t : ℝ) := artanh (a * tanh t)

@[simp]
theorem effectiveField_zero (a : ℝ) : effectiveField a 0 = 0 := by simp [effectiveField]

variable {a : ℝ} (ha : a ^ 2 ≤ 1)

include ha

private theorem polarization_mem (t : ℝ) : a * tanh t ∈ Ioo (-1) 1 := by
  have h : (a * tanh t) ^ 2 < 1 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) ha).trans_lt (tanh_sq_lt_one _)
  constructor <;> nlinarith

/-- Polarization in the effective field. -/
theorem tanh_effectiveField (t : ℝ) : tanh (effectiveField a t) = a * tanh t :=
  tanh_artanh (polarization_mem ha t)

/-- Derivative of the discrepancy between the weighted and effective fields. -/
theorem hasDerivAt_sub_effectiveField (t : ℝ) :
    HasDerivAt (fun s ↦ a * s - effectiveField a s)
      (a * (1 - a ^ 2) * tanh t ^ 2 / (1 - (a * tanh t) ^ 2)) t := by
  have h := polarization_mem ha t
  have hp : 0 < 1 - (a * tanh t) ^ 2 := by nlinarith [h.1, h.2]
  convert ((hasDerivAt_id' t).const_mul a).fun_sub
    ((hasDerivAt_artanh h).comp t ((hasDerivAt_tanh t).const_mul a)) using 1
  · rfl
  rw [mul_pow] at hp ⊢
  field_simp
  ring

/-- The field discrepancy is cubic, with either sign of the original coupling. -/
theorem tendsto_sub_effectiveField_div_cube :
    Tendsto (fun t : ℝ ↦ (a * t - effectiveField a t) / t ^ 3) (𝓝[≠] 0)
      (𝓝 (a * (1 - a ^ 2) / 3)) := by
  have ht : Tendsto (fun t : ℝ ↦ tanh t / t) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [zero_add, tanh_zero, sub_zero, smul_eq_mul, ← div_eq_inv_mul,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (hasDerivAt_tanh 0).tendsto_slope_zero
  have hu : Tendsto tanh (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (hasDerivAt_tanh 0).continuousAt.tendsto)
  apply HasDerivAt.lhopital_zero_nhdsNE
    (f' := fun t ↦ a * (1 - a ^ 2) * tanh t ^ 2 / (1 - (a * tanh t) ^ 2))
    (g' := fun t ↦ 3 * t ^ 2)
  · exact Eventually.of_forall (hasDerivAt_sub_effectiveField ha)
  · exact Eventually.of_forall fun t ↦ by simpa using (hasDerivAt_id' t).fun_pow 3
  · filter_upwards [self_mem_nhdsWithin] with t ht'
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (show t ≠ 0 from ht'))
  · exact tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa using (hasDerivAt_sub_effectiveField ha 0).continuousAt.tendsto)
  · exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).pow 3)
  have h := (((ht.pow 2).const_mul (a * (1 - a ^ 2))).div
    (tendsto_const_nhds.sub ((hu.const_mul a).pow 2)) (show (1 : ℝ) - (a * 0) ^ 2 ≠ 0 by simp))
      |>.div_const 3
  simp only [one_pow, mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, div_one] at h
  exact h.congr fun t ↦ by simp only [Pi.div_apply, div_pow]; ring

omit ha

/-- Relative entropy of binary Gibbs states, in field coordinates.
The state has field `y` and the reference has field `x`. -/
noncomputable def binaryGibbsCost (x y : ℝ) := log (cosh x) - log (cosh y) - (x - y) * tanh y

/-- An exact mean-value form of the cost, also valid when the fields agree. -/
theorem binaryGibbsCost_mean_value (x y : ℝ) :
    ∃ c ∈ Ioo (0 : ℝ) 1, binaryGibbsCost x y =
      (x - y) ^ 2 / 2 * (1 - tanh (x + c * (y - x)) ^ 2) := by
  let u (t : ℝ) := x + t * (y - x)
  let g (t : ℝ) := binaryGibbsCost x (u t)
  let g' (t : ℝ) := (x - y) ^ 2 * t * (1 - tanh (u t) ^ 2)
  have hd (t : ℝ) : HasDerivAt g (g' t) t := by
    have hu : HasDerivAt u (y - x) t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (y - x)).const_add x
    convert ((((hasDerivAt_cosh _).comp t hu).log (cosh_pos (u t)).ne').const_sub
      (log (cosh x))).fun_sub ((hu.const_sub x).fun_mul ((hasDerivAt_tanh _).comp t hu)) using 1
    · rfl
    dsimp only [g', Function.comp_apply]
    rw [mul_div_right_comm, ← tanh_eq_sinh_div_cosh]
    unfold u
    ring
  obtain ⟨c, hc, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' zero_lt_one
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ hd t)
    (fun t ↦ t ^ 2) (fun t ↦ 2 * t) (by fun_prop)
    (fun t _ ↦ by simpa using (hasDerivAt_id' t).fun_pow 2)
  refine ⟨c, hc, ?_⟩
  have h0 : g 0 = 0 := by simp [g, binaryGibbsCost, u]
  have h1 : g 1 = binaryGibbsCost x y := by simp [g, u]
  rw [h0, h1] at he
  unfold g' at he
  apply mul_left_cancel₀ hc.1.ne'
  unfold u at he
  linarith

/-- Uniform quadratic comparison for binary relative entropy. -/
theorem binaryGibbsCost_bounds (x y : ℝ) :
    0 ≤ binaryGibbsCost x y ∧ binaryGibbsCost x y ≤ (x - y) ^ 2 / 2 := by
  obtain ⟨c, _, he⟩ := binaryGibbsCost_mean_value x y
  rw [he]
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (tanh_sq_lt_one _).le),
    mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _))⟩

include ha in
/-- Exact sixth-order cost of the field discrepancy. -/
theorem tendsto_binaryGibbsCost_effectiveField_div_sixth :
    Tendsto (fun t : ℝ ↦ binaryGibbsCost (a * t) (effectiveField a t) / t ^ 6)
      (𝓝[≠] 0) (𝓝 (a ^ 2 * (1 - a ^ 2) ^ 2 / 18)) := by
  choose c hc he using fun t ↦ binaryGibbsCost_mean_value (a * t) (effectiveField a t)
  have hm : Tendsto (fun t ↦ a * t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (x := 𝓝 (0 : ℝ))) (s := ({0} : Set ℝ)ᶜ)).const_mul a
  have hd : Tendsto (fun t ↦ effectiveField a t - a * t) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (hasDerivAt_sub_effectiveField ha 0).continuousAt.tendsto (s := ({0} : Set ℝ)ᶜ)).neg
  have hu : Tendsto (fun t ↦ c t * (effectiveField a t - a * t)) (𝓝[≠] 0) (𝓝 0) := by
    apply squeeze_zero_norm _ (by simpa using hd.norm :
      Tendsto (fun t ↦ ‖effectiveField a t - a * t‖) (𝓝[≠] 0) (𝓝 0))
    intro t
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hc t).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc t).2.le
  have hs := hm.add hu
  rw [add_zero] at hs
  have hv := (hasDerivAt_tanh 0).continuousAt.tendsto.comp hs
  have ht := (((tendsto_sub_effectiveField_div_cube ha).pow 2).div_const 2).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (hv.pow 2))
  rw [tanh_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one,
    show (a * (1 - a ^ 2) / 3) ^ 2 / 2 = a ^ 2 * (1 - a ^ 2) ^ 2 / 18 by ring] at ht
  apply ht.congr
  intro t
  rw [he]
  dsimp only [Function.comp_apply]
  ring

end Real
