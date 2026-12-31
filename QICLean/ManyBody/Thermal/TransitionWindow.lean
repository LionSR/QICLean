/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.TransitionFilter
public import QICLean.Analysis.Real.ExponentialCost
import QICLean.Analysis.TraceNorm.JordanSupport
import QICLean.Entropy.Relative.LiebTraceExponential

/-!
# Thermal weights outside an energy window

Projecting a transition onto transfers outside an open energy interval
gives two contributions, one in each direction. The cost in the Gibbs
comparison is bounded below by the smaller of the two endpoint costs for
that weight. The point of comparison may be anywhere inside the interval.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix NormedSpace ManyBody.GlobalMarkov

namespace ManyBody

variable {α δ ι : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
  {H : Matrix α α ℂ} {K : Matrix δ δ ℂ}

/-- The scalar filter that retains both endpoints and all exterior energies. -/
noncomputable def outsideEnergyWindow (l r : ℝ) (z : ℂ) : ℂ :=
  if z.re ≤ l ∨ r ≤ z.re then 1 else 0

/-- Sharp scalar estimates for the exterior filter. Both costs are evaluated
at the same two endpoints, which may have unequal distances to the center. -/
theorem outsideEnergyWindow_costs {l r t : ℝ} (hl : l ≤ t) (hr : t ≤ r) (x : ℝ) :
    let D := Real.exp x * x - (1 + t) * Real.exp x + Real.exp t
    let z := ‖outsideEnergyWindow l r x‖ ^ 2
    z * (min (Real.expForwardCost (l - t)) (Real.expForwardCost (r - t)) * Real.exp x) ≤ D ∧
    z * (min (Real.expBackwardCost (l - t)) (Real.expBackwardCost (r - t)) * Real.exp t) ≤ D := by
  obtain ⟨hf, hb⟩ := Real.expCosts_factor x t
  dsimp only [outsideEnergyWindow, Complex.ofReal_re]
  split_ifs with h
  · have hx : x - t ≤ l - t ∨ r - t ≤ x - t := by simpa only [sub_le_sub_iff_right] using h
    obtain ⟨h1, h2⟩ := Real.expCosts_outside (sub_nonpos.mpr hl) (sub_nonneg.mpr hr) hx
    rw [norm_one, one_pow, one_mul, one_mul]
    exact ⟨(mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq hf,
      (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq hb⟩
  · rw [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_mul, ← hf]
    have hn := mul_nonneg (Real.expForwardCost_nonneg (x - t)) (Real.exp_pos x).le
    exact ⟨hn, hn⟩

/-- No larger coefficients can work uniformly in the two scalar estimates.
Both endpoints are retained, so evaluation there already gives necessity. -/
theorem outsideEnergyWindow_coefficients_le {l r t p q : ℝ}
    (h : ∀ x : ℝ, let D := Real.exp x * x - (1 + t) * Real.exp x + Real.exp t
                   let z := ‖outsideEnergyWindow l r x‖ ^ 2
                   z * (p * Real.exp x) ≤ D ∧ z * (q * Real.exp t) ≤ D) :
    p ≤ min (Real.expForwardCost (l - t)) (Real.expForwardCost (r - t)) ∧
    q ≤ min (Real.expBackwardCost (l - t)) (Real.expBackwardCost (r - t)) := by
  have he (x : ℝ) (hx : x ≤ l ∨ r ≤ x) :
      p ≤ Real.expForwardCost (x - t) ∧ q ≤ Real.expBackwardCost (x - t) := by
    obtain ⟨hf, hb⟩ := Real.expCosts_factor x t
    have hh := h x
    simp only [outsideEnergyWindow, Complex.ofReal_re, ite_eq_left hx, norm_one, one_pow,
      one_mul] at hh
    exact ⟨le_of_mul_le_mul_right (hh.1.trans_eq hf.symm) (Real.exp_pos _),
      le_of_mul_le_mul_right (hh.2.trans_eq hb.symm) (Real.exp_pos _)⟩
  have hl := he l (Or.inl le_rfl)
  have hr := he r (Or.inr le_rfl)
  exact ⟨le_min hl.1 hr.1, le_min hl.2 hr.2⟩

variable [Nonempty α] [Nonempty δ]

/-- An energy interval estimate for both thermal weights. Each inequality
uses the smaller of the endpoint costs appropriate to that weight. -/
theorem gibbsTransitionDeficit_outside_bounds (β : ℝ) {l r t : ℝ} (hl : l ≤ t) (hr : t ≤ r)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (a : ι → Matrix δ α ℂ) :
    let b := filterTransition β H K (outsideEnergyWindow l r) a
    let c := Real.exp t * (gibbsPartition β K / gibbsPartition β H)
    let D := gibbsTransitionDeficit β t H K a
    min (Real.expForwardCost (l - t)) (Real.expForwardCost (r - t)) •
      forwardCorrelation (gibbsState β H) b ≤ D ∧
    min (Real.expBackwardCost (l - t)) (Real.expBackwardCost (r - t)) •
      (c • backwardCorrelation (gibbsState β K) b) ≤ D := by
  have hh := outsideEnergyWindow_costs hl hr
  constructor
  · have h := weighted_filter_le_gibbsTransitionDeficit β t hH hK a (outsideEnergyWindow l r)
      (min (Real.expForwardCost (l - t)) (Real.expForwardCost (r - t))) 0 1
      (fun x _ ↦ by simpa only [zero_mul, add_zero, one_mul] using (hh x).1)
    simpa only [one_smul, zero_smul, add_zero] using h
  · have h := weighted_filter_le_gibbsTransitionDeficit β t hH hK a (outsideEnergyWindow l r)
      0 (min (Real.expBackwardCost (l - t)) (Real.expBackwardCost (r - t))) 1
      (fun x _ ↦ by simpa only [zero_mul, zero_add, one_mul] using (hh x).2)
    simpa only [one_smul, zero_smul, zero_add] using h

/-- For a symmetric window, the forward coefficient is set by the upper
endpoint, the backward one by the lower endpoint. -/
theorem gibbsTransitionDeficit_symmetric_bounds (β t : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (a : ι → Matrix δ α ℂ) :
    let b := filterTransition β H K (outsideEnergyWindow (t - r) (t + r)) a
    let c := Real.exp t * (gibbsPartition β K / gibbsPartition β H)
    let D := gibbsTransitionDeficit β t H K a
    Real.expForwardCost r • forwardCorrelation (gibbsState β H) b ≤ D ∧
    Real.expBackwardCost (-r) • (c • backwardCorrelation (gibbsState β K) b) ≤ D := by
  obtain ⟨hf, hb⟩ := Real.expCosts_symmetric hr
  have h := gibbsTransitionDeficit_outside_bounds β
    (show t - r ≤ t by linarith) (show t ≤ t + r by linarith) hH hK a
  simpa only [show t - r - t = -r by ring, add_sub_cancel_left, min_eq_right hf, min_eq_left hb]
    using h

variable [Fintype ι] {P : Matrix ι ι ℂ}

/-- For a positive test and a bound on mean transfer, a shifted tangent
gives a linear lower bound on the backward weight in terms of the full
and exterior forward weights. The window stays fixed as the tangent moves. -/
theorem trace_mul_outsideEnergyWindow_le (β t s : ℝ) {l r : ℝ}
    (hl : l ≤ t + s) (hr : t + s ≤ r)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (a : ι → Matrix δ α ℂ) (hP : P.PosSemidef)
    (hC : β * (P * energyChange (gibbsState β H) H K a).trace.re ≤
      t * (P * forwardCorrelation (gibbsState β H) a).trace.re) :
    let b := filterTransition β H K (outsideEnergyWindow l r) a
    let c := Real.exp t * (gibbsPartition β K / gibbsPartition β H)
    let m := min (Real.expForwardCost (l - (t + s))) (Real.expForwardCost (r - (t + s)))
    (1 + s) * (P * forwardCorrelation (gibbsState β H) a).trace.re +
      m * (P * forwardCorrelation (gibbsState β H) b).trace.re ≤
        Real.exp s * c * (P * backwardCorrelation (gibbsState β K) a).trace.re := by
  have h := hP.re_trace_mul_le_re_trace_mul
    (gibbsTransitionDeficit_outside_bounds β hl hr hH hK a).1
  simp only [gibbsTransitionDeficit, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, trace_add,
    trace_sub, trace_smul, Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul,
    Real.exp_add] at h
  dsimp only
  linarith only [h, hC]


end ManyBody
