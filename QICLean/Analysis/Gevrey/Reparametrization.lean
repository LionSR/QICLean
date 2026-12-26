/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Gevrey.Jet
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A Gevrey reparametrization of the unit interval

For `α > 0` let `f_α(t) = exp(-1/((1 - t) t)^(1/α))` on `(0, 1)`, extended by zero, and
`f(s) = ∫₀ˢ f_α / ∫₀¹ f_α`. This function maps `[0, 1]` onto itself, all its derivatives vanish at
`0` and `1`, and it is in the Gevrey class `1 + α`. It is the reparametrization used by Ge, Molnár
and Cirac, arXiv:1508.00570v2 (footnote after Eq. (9)), who cite Ramis for the Gevrey estimate. The
estimate is proved here by Cauchy's inequalities on discs of radius proportional to `t(1 - t)`.

## Main results

* `Gevrey.isJet_bumpDeriv`, `Gevrey.exists_bound_bumpDeriv` — the derivatives of `f_α`.
* `Gevrey.exists_reparametrization` — the properties of `f`.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped ContDiff

namespace Gevrey

/-- The holomorphic function `exp(-(z(1 - z))^(-1/α))`. -/
noncomputable def bumpC (α : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(z * (1 - z)) ^ (((-(1 / α) : ℝ)) : ℂ))

/-- The derivatives of `f_α(t) = exp(-1/((1 - t) t)^(1/α))`, extended by zero outside `(0, 1)`. -/
noncomputable def bumpDeriv (α : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  open scoped Classical in if t ∈ Ioo (0 : ℝ) 1 then (iteratedDeriv k (bumpC α) t).re else 0

theorem bumpDeriv_zero {α t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    bumpDeriv α 0 t = Real.exp (-(1 / ((1 - t) * t) ^ (1 / α))) := by
  have hw : 0 ≤ t * (1 - t) := mul_nonneg ht.1.le (by linarith [ht.2])
  have h1 : bumpC α t = ((Real.exp (-(t * (1 - t)) ^ (-(1 / α))) : ℝ) : ℂ) := by
    unfold bumpC
    rw [Complex.ofReal_exp, Complex.ofReal_neg (_ ^ _), Complex.ofReal_cpow hw]
    push_cast; rfl
  rw [bumpDeriv, ite_eq_left ht, iteratedDeriv_zero, h1, Complex.ofReal_re,
    Real.rpow_neg hw, mul_comm t, ← one_div]

theorem bumpDeriv_of_notMem {α t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) (k : ℕ) : bumpDeriv α k t = 0 :=
  ite_eq_right ht

/-- On a disc of radius `κ t(1 - t)` around `t ∈ (0, 1)`, the function `bumpC` is holomorphic and
exponentially small. -/
private theorem exists_disc {α : ℝ} : ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
    ∀ z ∈ closedBall (t : ℂ) (κ * (t * (1 - t))), z * (1 - z) ∈ Complex.slitPlane ∧
      ‖bumpC α z‖ ≤ Real.exp (-((t * (1 - t)) ^ (-(1 / α)) / 2)) := by
  have hc : ContinuousAt (fun x : ℂ ↦ (x ^ (((-(1 / α) : ℝ)) : ℂ)).re) 1 :=
    Complex.continuous_re.continuousAt.comp
      (continuousAt_cpow_const Complex.one_mem_slitPlane)
  have h1 : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane ∧ 1 / 2 < (x ^ (((-(1 / α) : ℝ)) : ℂ)).re :=
    (Complex.isOpen_slitPlane.eventually_mem Complex.one_mem_slitPlane).and
      (hc.eventually (lt_mem_nhds (by simp; norm_num)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp h1
  refine ⟨min (ρ / 4) 1, by positivity, fun t ht z hz ↦ ?_⟩
  set κ := min (ρ / 4) 1
  have hκ1 : κ ≤ 1 := min_le_right _ _
  have hκ2 : κ ≤ ρ / 4 := min_le_left _ _
  have hκ0 : 0 < κ := by positivity
  set w := t * (1 - t) with hw
  have hw0 : 0 < w := mul_pos ht.1 (by linarith [ht.2])
  have hw1 : w ≤ 1 := by nlinarith [ht.1, ht.2]
  set x : ℂ := z * (1 - z) / w
  have hwx : z * (1 - z) = (w : ℂ) * x := by
    have : (w : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
    simp only [x]; field_simp
  have hx : dist x 1 < ρ := by
    have hz' : ‖z - t‖ ≤ κ * w := by simpa [dist_eq_norm] using hz
    have e : x - 1 = (z - t) * ((1 - 2 * t) - (z - t)) / w := by
      have : (w : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
      simp only [x]
      rw [div_sub_one this]
      congr 1
      rw [hw]; push_cast; ring
    have h2 : ‖((1 - 2 * t : ℝ) : ℂ) - (z - t)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have h3 : ‖((1 - 2 * t : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      nlinarith
    rw [dist_eq_norm, e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hw0, div_lt_iff₀ hw0]
    push_cast at h2
    calc _ ≤ κ * w * 2 := by gcongr
      _ < ρ * w := by nlinarith
  obtain ⟨hs, hr⟩ := hball hx
  refine ⟨?_, ?_⟩
  · rw [hwx]
    rw [Complex.mem_slitPlane_iff] at hs ⊢
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rcases hs with h | h
    · exact Or.inl (mul_pos hw0 h)
    · exact Or.inr (mul_ne_zero hw0.ne' h)
  · have hpow : (z * (1 - z)) ^ (((-(1 / α) : ℝ)) : ℂ) =
        ((w ^ (-(1 / α)) : ℝ) : ℂ) * x ^ (((-(1 / α) : ℝ)) : ℂ) := by
      rw [hwx, Complex.ofReal_mul_cpow hw0.le, Complex.ofReal_cpow hw0.le]
    rw [bumpC, Complex.norm_exp, hpow, Complex.neg_re, Complex.re_ofReal_mul]
    refine Real.exp_le_exp.mpr ?_
    have : 0 < w ^ (-(1 / α)) := by positivity
    nlinarith

private theorem rpow_mul_exp_le {α : ℝ} (hα : 0 < α) {w : ℝ} (hw : 0 < w) (k : ℕ) :
    (w ^ k)⁻¹ * Real.exp (-(w ^ (-(1 / α)) / 2)) ≤
      ((2 * α) ^ α) ^ k * (k.factorial : ℝ) ^ α := by
  set u := w ^ (-(1 / α)) with hu
  have hu0 : 0 < u := by positivity
  have h1 : w⁻¹ = u ^ α := by
    rw [hu, ← Real.rpow_mul hw.le, neg_mul, one_div_mul_cancel hα.ne', Real.rpow_neg_one]
  have h2 := Real.pow_div_factorial_le_exp (u / (2 * α)) (by positivity) k
  have h3 : u ^ k * Real.exp (-(u / (2 * α))) ≤ (2 * α) ^ k * k.factorial := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h2
    linarith
  have h4 := Real.rpow_le_rpow (by positivity) h3 hα.le
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul,
    ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * α), mul_comm (k : ℝ) α,
    Real.rpow_mul hu0.le, Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * α), ← h1,
    Real.rpow_natCast, Real.rpow_natCast, inv_pow] at h4
  convert h4 using 3
  field_simp

private theorem exists_estimate {α : ℝ} (hα : 0 < α) : ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k m,
    ‖iteratedDeriv k (bumpC α) t‖ ≤
      D ^ (k + m) * k.factorial * ((k + m).factorial : ℝ) ^ α * (t * (1 - t)) ^ m := by
  obtain ⟨κ, hκ, h⟩ := exists_disc (α := α)
  refine ⟨max (κ⁻¹ * (2 * α) ^ α) ((2 * α) ^ α), by positivity, fun t ht k m ↦ ?_⟩
  set D := max (κ⁻¹ * (2 * α) ^ α) ((2 * α) ^ α)
  set w := t * (1 - t)
  have hw0 : 0 < w := mul_pos ht.1 (by linarith [ht.2])
  have hd : DiffContOnCl ℂ (bumpC α) (ball t (κ * w)) := by
    refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
    rw [closure_ball _ (by positivity)] at hz
    have h1 := (h t ht z hz).1
    unfold bumpC
    exact ((((differentiableAt_id.mul (differentiableAt_id.const_sub 1)).cpow_const
      h1).neg).cexp).differentiableWithinAt
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by positivity) hd
    fun z hz ↦ (h t ht z (sphere_subset_closedBall hz)).2
  refine h1.trans ?_
  have h2 := rpow_mul_exp_le hα hw0 (k + m)
  calc _ = (κ⁻¹) ^ k * k.factorial * w ^ m *
        ((w ^ (k + m))⁻¹ * Real.exp (-(w ^ (-(1 / α)) / 2))) := by
        change k.factorial * Real.exp (-(w ^ (-(1 / α)) / 2)) / (κ * w) ^ k = _
        rw [pow_add, mul_pow, inv_pow]; field_simp
    _ ≤ (κ⁻¹) ^ k * k.factorial * w ^ m *
        (((2 * α) ^ α) ^ (k + m) * ((k + m).factorial : ℝ) ^ α) := by gcongr
    _ = (κ⁻¹ * (2 * α) ^ α) ^ k * ((2 * α) ^ α) ^ m * k.factorial * ((k + m).factorial : ℝ) ^ α *
        w ^ m := by ring
    _ ≤ D ^ k * D ^ m * k.factorial * ((k + m).factorial : ℝ) ^ α * w ^ m := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = _ := by rw [← pow_add]

/-- The functions `bumpDeriv α k` are the successive derivatives of `f_α` on the real line. -/
theorem hasDerivAt_bumpDeriv {α : ℝ} (hα : 0 < α) (k : ℕ) (t : ℝ) :
    HasDerivAt (bumpDeriv α k) (bumpDeriv α (k + 1) t) t := by
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · obtain ⟨κ, hκ, h⟩ := exists_disc (α := α)
    have hw0 : 0 < t * (1 - t) := mul_pos ht.1 (by linarith [ht.2])
    have han : AnalyticAt ℂ (bumpC α) t := by
      refine DifferentiableOn.analyticAt (s := ball (t : ℂ) (κ * (t * (1 - t)))) (fun z hz ↦ ?_)
        (ball_mem_nhds _ (by positivity))
      have h1 := (h t ht z (ball_subset_closedBall hz)).1
      unfold bumpC
      exact ((((differentiableAt_id.mul (differentiableAt_id.const_sub 1)).cpow_const
        h1).neg).cexp).differentiableWithinAt
    have h1 : HasDerivAt (iteratedDeriv k (bumpC α)) (iteratedDeriv (k + 1) (bumpC α) t) t := by
      rw [iteratedDeriv_succ]
      rw [iteratedDeriv_eq_iterate]
      exact (AnalyticAt.iterated_deriv han k).differentiableAt.hasDerivAt
    rw [bumpDeriv, ite_eq_left ht]
    refine h1.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ite_eq_left hs
  · obtain ⟨D, hD, h⟩ := exists_estimate hα
    rw [bumpDeriv_of_notMem ht]
    set M := D ^ (k + 2) * k.factorial * ((k + 2).factorial : ℝ) ^ α
    have hO : bumpDeriv α k =O[𝓝 t] fun x ↦ ‖x - t‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound M (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · rw [bumpDeriv, ite_eq_left hx]
        refine (Complex.abs_re_le_norm _).trans ((h x hx k 2).trans ?_)
        rw [norm_pow, norm_norm]
        have h0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1.le (by linarith [hx.2])
        have h1 : x * (1 - x) ≤ ‖x - t‖ := by
          rw [Real.norm_eq_abs]
          rcases le_or_gt t 0 with h2 | h2
          · refine le_trans ?_ (le_abs_self _); nlinarith [hx.1, hx.2]
          · have h3 : 1 ≤ t := by
              by_contra h4; exact ht ⟨h2, not_le.mp h4⟩
            refine le_trans ?_ (neg_le_abs _); nlinarith [hx.1, hx.2]
        gcongr
      · rw [bumpDeriv_of_notMem hx, norm_zero]; positivity
    simpa using (hO.hasFDerivAt one_lt_two).hasDerivAt

theorem isJet_bumpDeriv {α : ℝ} (hα : 0 < α) (I : Set ℝ) : IsJet I (bumpDeriv α) :=
  fun k s _ ↦ (hasDerivAt_bumpDeriv hα k s).hasDerivWithinAt

/-- `f_α` is in the Gevrey class `1 + α`, in the weighted form used by the adiabatic theorem. -/
theorem exists_bound_bumpDeriv {α : ℝ} (hα : 0 < α) (I : Set ℝ) :
    ∃ D : ℝ, 0 < D ∧ Bound α I 0 1 D (bumpDeriv α) := by
  obtain ⟨D, hD, h⟩ := exists_estimate hα
  refine ⟨4 * D, by positivity, fun k t _ ↦ ?_⟩
  have h2 : ((k : ℝ) + 1) ^ 2 ≤ 4 ^ k := by
    have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    calc ((k : ℝ) + 1) ^ 2 ≤ (2 ^ k) ^ 2 := by gcongr; exact_mod_cast this
      _ = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [bumpDeriv, ite_eq_left ht]
    refine (Complex.abs_re_le_norm _).trans ((h t ht k 0).trans ?_)
    have h3 : (0 : ℝ) < k.factorial := by positivity
    simp only [add_zero, pow_zero, mul_one, one_mul, weight]
    rw [Real.rpow_add h3, Real.rpow_one, mul_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc _ = D ^ k * (k.factorial * (k.factorial : ℝ) ^ α) * ((k : ℝ) + 1) ^ 2 := by ring
      _ ≤ D ^ k * (k.factorial * (k.factorial : ℝ) ^ α) * 4 ^ k := by gcongr
      _ = _ := by ring
  · rw [bumpDeriv_of_notMem ht, norm_zero]
    have := weight_pos α (k + 0); positivity

/-- The reparametrization `f(s) = ∫₀ˢ f_α / ∫₀¹ f_α` of arXiv:1508.00570v2 (footnote after
Eq. (9)). -/
noncomputable def reparam (α : ℝ) (s : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..s, bumpDeriv α 0 t) / ∫ t in (0 : ℝ)..1, bumpDeriv α 0 t

/-- The derivatives of the reparametrization. -/
noncomputable def reparamDeriv (α : ℝ) : ℕ → ℝ → ℝ
  | 0 => reparam α
  | k + 1 => fun s ↦ bumpDeriv α k s / ∫ t in (0 : ℝ)..1, bumpDeriv α 0 t

theorem continuous_bumpDeriv {α : ℝ} (hα : 0 < α) (k : ℕ) : Continuous (bumpDeriv α k) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_bumpDeriv hα k t).continuousAt

theorem bumpDeriv_zero_nonneg (α t : ℝ) : 0 ≤ bumpDeriv α 0 t := by
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [bumpDeriv_zero ht]; positivity
  · rw [bumpDeriv_of_notMem ht]

theorem integral_bumpDeriv_pos {α : ℝ} (hα : 0 < α) : 0 < ∫ t in (0 : ℝ)..1, bumpDeriv α 0 t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_bumpDeriv hα 0).intervalIntegrable _ _)
    (fun t ht ↦ by rw [bumpDeriv_zero ht]; positivity) one_pos

/-- **The Gevrey reparametrization.** `f = reparam α` maps `[0, 1]` into itself, fixes the end
points, has vanishing derivatives there, and is in the Gevrey class `1 + α`. -/
theorem exists_reparametrization {α : ℝ} (hα : 0 < α) :
    IsJet (Icc 0 1) (reparamDeriv α) ∧ reparam α 0 = 0 ∧ reparam α 1 = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, reparam α s ∈ Icc (0 : ℝ) 1) ∧
      (∀ k, reparamDeriv α (k + 1) 0 = 0) ∧ (∀ k, reparamDeriv α (k + 1) 1 = 0) ∧
      ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ k, ∀ s ∈ Icc (0 : ℝ) 1,
        ‖reparamDeriv α (k + 1) s‖ ≤ K * c ^ (k + 1) * weight α (k + 1) := by
  have hZ := integral_bumpDeriv_pos hα
  set Z := ∫ t in (0 : ℝ)..1, bumpDeriv α 0 t with hZdef
  have hint : ∀ a b, IntervalIntegrable (bumpDeriv α 0) MeasureTheory.volume a b :=
    fun a b ↦ (continuous_bumpDeriv hα 0).intervalIntegrable a b
  refine ⟨?_, by simp [reparam], div_self hZ.ne', ?_, ?_, ?_, ?_⟩
  · rintro (_ | k) s _
    · exact (((continuous_bumpDeriv hα 0).integral_hasStrictDerivAt 0 s).hasDerivAt.div_const
        Z).hasDerivWithinAt
    · exact ((hasDerivAt_bumpDeriv hα k s).div_const Z).hasDerivWithinAt
  · intro s hs
    refine ⟨div_nonneg (intervalIntegral.integral_nonneg hs.1 fun t _ ↦
      bumpDeriv_zero_nonneg α t) hZ.le, (div_le_one hZ).mpr ?_⟩
    rw [hZdef, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s 1)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hs.2 fun t _ ↦
      bumpDeriv_zero_nonneg α t)
  · intro k
    simp [reparamDeriv, bumpDeriv_of_notMem (show (0 : ℝ) ∉ Ioo (0 : ℝ) 1 by simp)]
  · intro k
    simp [reparamDeriv, bumpDeriv_of_notMem (show (1 : ℝ) ∉ Ioo (0 : ℝ) 1 by simp)]
  · obtain ⟨D, hD, h⟩ := exists_bound_bumpDeriv hα (Icc 0 1)
    refine ⟨4 / Z, max D 1, by positivity, by positivity, fun k s hs ↦ ?_⟩
    have h1 : weight α k ≤ 4 * weight α (k + 1) := by
      unfold weight
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : (k.factorial : ℝ) ≤ (k + 1).factorial := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ k)
      have h3 : (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 2 := by
        push_cast; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      calc _ ≤ ((k + 1).factorial : ℝ) ^ (1 + α) * (4 * ((k : ℝ) + 1) ^ 2) := by gcongr
        _ = _ := by ring
    have hw := weight_pos α k
    have hw' := weight_pos α (k + 1)
    have h4 := h k s hs
    simp only [add_zero, one_mul] at h4
    rw [reparamDeriv, norm_div, Real.norm_of_nonneg hZ.le, div_le_iff₀ hZ]
    calc _ ≤ D ^ k * weight α k := h4
      _ ≤ max D 1 ^ (k + 1) * (4 * weight α (k + 1)) := by
        gcongr
        calc D ^ k ≤ max D 1 ^ k := by gcongr; exact le_max_left _ _
          _ ≤ _ := pow_le_pow_right₀ (le_max_right _ _) (Nat.le_succ k)
      _ = _ := by field_simp

end Gevrey
