/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.ProfileRate
public import QICLean.Analysis.Real.GapRate
import Mathlib.Topology.Order.IntermediateValue

/-!
# An unweighted contribution to the propagation speed

Keep the entry-site term separate. After normalization the speed
is `exp s + p`, where `p` is the ratio of the entry-site strength to
the remaining strength. Replacing it by `(1 + p/e) exp s` loses
strictly in the optimized exponent whenever `p > 0`.
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace SineStrip

variable {x p s u : ℝ}

theorem exists_offsetTilt (x : ℝ) (hp : 0 ≤ p) :
    ∃ u : ℝ, 1 ≤ u ∧ (exp u + p) * (u * exp u - (exp u + p)) = x ^ 2 := by
  let F (u : ℝ) := (exp u + p) * (u * exp u - (exp u + p))
  let a := 1 + p + x ^ 2
  have ha : 1 ≤ a := by unfold a; linarith [sq_nonneg x]
  have hc : Continuous F := by unfold F; fun_prop
  have h₁ : F 1 ≤ x ^ 2 := by unfold F; nlinarith [exp_pos 1]
  have he : 1 ≤ exp a := one_le_exp (by linarith)
  have h₂ : x ^ 2 ≤ F a := by
    have ht : x ^ 2 ≤ a * exp a - (exp a + p) := by
      have hb : p + x ^ 2 ≤ (p + x ^ 2) * exp a :=
        le_mul_of_one_le_right (by positivity) he
      unfold a at *
      linarith
    exact ht.trans (le_mul_of_one_le_left ((sq_nonneg _).trans ht) (by linarith))
  obtain ⟨u, h, hu⟩ := intermediate_value_Icc ha hc.continuousOn (show x ^ 2 ∈ Icc _ _ from
    ⟨h₁, h₂⟩)
  exact ⟨u, h.1, hu⟩

/-- Optimizing tilt for the speed `exp s + p` at normalized gap `x`. -/
noncomputable def offsetTilt (x p : ℝ) :=
  (exists_offsetTilt x (abs_nonneg p)).choose

theorem one_le_offsetTilt (x p : ℝ) : 1 ≤ offsetTilt x p :=
  (exists_offsetTilt x (abs_nonneg p)).choose_spec.1

theorem offsetTilt_pos (x p : ℝ) : 0 < offsetTilt x p :=
  zero_lt_one.trans_le (one_le_offsetTilt _ _)

theorem offsetTilt_eq (x : ℝ) (hp : 0 ≤ p) :
    let u := offsetTilt x p
    (exp u + p) * (u * exp u - (exp u + p)) = x ^ 2 := by
  have h := (exists_offsetTilt x (abs_nonneg p)).choose_spec.2
  change (exp (offsetTilt x p) + |p|) * (offsetTilt x p * exp (offsetTilt x p) -
    (exp (offsetTilt x p) + |p|)) = x ^ 2 at h
  rwa [abs_of_nonneg hp] at h

/-- Supporting line for the offset problem. -/
theorem offsetTilt_optimal (x : ℝ) (hp : 0 ≤ p) :
    IsOptimalTilt x (fun s ↦ exp s + p) (offsetTilt x p) := by
  refine isOptimalTilt_of_line (offsetTilt_pos _ _) (by positivity)
    (d := exp (offsetTilt x p)) (offsetTilt_eq x hp) fun s _ ↦ ?_
  simpa only [one_mul, add_right_comm _ p] using
    add_le_add_left (exp_tangent 1 s (offsetTilt x p)) p

/-- Best spatial exponent per interaction range. -/
noncomputable def offsetRate (x p : ℝ) :=
  offsetTilt x p * stripPower x (exp (offsetTilt x p) + p)

theorem offsetRate_pos (hx : 0 < x) (p : ℝ) : 0 < offsetRate x p :=
  mul_pos (offsetTilt_pos _ _) (stripPower_pos hx _)

theorem offsetRate_max (hx : 0 < x) (hp : 0 ≤ p) (hs : 0 ≤ s) :
    s * stripPower x (exp s + p) ≤ offsetRate x p ∧
      (s * stripPower x (exp s + p) = offsetRate x p ↔ s = offsetTilt x p) :=
  (offsetTilt_optimal x hp).optimal hx hs

theorem offsetRate_zero (hx : 0 < x) : offsetRate x 0 = optimalRate x := by
  refine le_antisymm ?_ ?_
  · rw [offsetRate, add_zero]
    exact (spatialRate_optimal hx (offsetTilt_pos x 0).le).1
  rw [← spatialRate_max hx]
  simpa only [spatialRate, add_zero] using (offsetRate_max hx (le_refl 0)
    (add_nonneg zero_le_one (gapParameter_nonneg x))).1

theorem stripPower_strictAnti (hx : 0 < x) : StrictAntiOn (stripPower x) (Ici 0) := by
  intro a ha b _ h
  have ha' : 0 ≤ a := ha
  exact div_lt_div_of_pos_left hx (by positivity)
    (sqrt_lt_sqrt (by positivity) (add_lt_add_right (pow_lt_pow_left₀ h ha' (by decide : 2 ≠ 0))
      _))

/-- **Strict improvement** over charging the entire offset at `1/e`.
The other end is the rate one would get for zero offset. -/
theorem offsetRate_strict (hx : 0 < x) (hp : 0 < p) :
    optimalRate (x / (1 + p / exp 1)) < offsetRate x p ∧ offsetRate x p < optimalRate x := by
  let b := 1 + p / exp 1
  have hb : 0 < b := by unfold b; positivity
  let u := 1 + gapParameter (x / b)
  have hu : 1 < u := lt_add_of_pos_right _ (gapParameter_pos (div_pos hx hb))
  have hu' := zero_lt_one.trans hu
  constructor
  · have he : exp u + p < b * exp u := by
      unfold b
      rw [add_mul, one_mul, add_lt_add_iff_left, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr hu) hp
    rw [← spatialRate_max (div_pos hx hb), spatialRate, ← stripPower_scale hb]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left
      (stripPower_strictAnti hx (by positivity : 0 ≤ exp u + p) (by positivity : 0 ≤ b * exp u)
        he) hu') (offsetRate_max hx hp.le hu'.le).1
  have hu := offsetTilt_pos x p
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (stripPower_strictAnti hx
    (exp_pos (offsetTilt x p)).le (add_pos (exp_pos _) hp).le (lt_add_of_pos_right _ hp)) hu)
    (spatialRate_optimal hx hu.le).1

/-- The zero-gap tilt minimizes the propagation speed per unit distance. -/
theorem offsetTilt_zero_eq (hp : 0 ≤ p) :
    offsetTilt 0 p * exp (offsetTilt 0 p) = exp (offsetTilt 0 p) + p := by
  have he := offsetTilt_eq 0 hp
  dsimp only at he
  rw [zero_pow (by decide : 2 ≠ 0), mul_eq_zero_iff_left
    (by positivity : exp (offsetTilt 0 p) + p ≠ 0), sub_eq_zero] at he
  exact he

theorem offsetRate_le (hx : 0 < x) (hp : 0 ≤ p) :
    offsetRate x p ≤ x / exp (offsetTilt 0 p) := by
  let u := offsetTilt 0 p
  let s := offsetTilt x p
  have ht := exp_tangent 1 s u
  simp only [one_mul] at ht
  have hb : s * exp u ≤ exp s + p := by
    have he : u * exp u = exp u + p := offsetTilt_zero_eq hp
    linarith
  have hd : s * exp u ≤ √(x ^ 2 + (exp s + p) ^ 2) :=
    hb.trans (le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
  change s * (x / √(x ^ 2 + (exp s + p) ^ 2)) ≤ x / exp u
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_comm s x, mul_assoc]
  exact mul_le_mul_of_nonneg_left hd hx.le

/-- **Sharp slope at small gap.** For `p=0` this specializes to `1/e`. -/
theorem tendsto_offsetRate_div (hp : 0 ≤ p) :
    Tendsto (fun x ↦ offsetRate x p / x) (𝓝[>] (0 : ℝ)) (𝓝 (1 / exp (offsetTilt 0 p))) := by
  let u := offsetTilt 0 p
  have hu : 0 < u := offsetTilt_pos _ _
  let f (x : ℝ) := u / √(x ^ 2 + (exp u + p) ^ 2)
  have hf : Continuous f := by
    unfold f
    apply Continuous.div continuous_const (by fun_prop)
    intro x
    positivity
  have he : f 0 = 1 / exp u := by
    unfold f
    rw [zero_pow (by decide : 2 ≠ 0), zero_add, sqrt_sq (by positivity)]
    exact (div_eq_div_iff (by positivity) (by positivity)).mpr
      (by rw [one_mul]; exact offsetTilt_zero_eq hp)
  have hl : Tendsto f (𝓝[>] 0) (𝓝 (1 / exp u)) :=
    he ▸ (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [le_div_iff₀ hx]
    exact le_trans (le_of_eq (by unfold f stripPower; ring)) (offsetRate_max hx hp hu.le).1
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact (div_le_div_of_nonneg_right (offsetRate_le hx hp) hx.le).trans_eq (by field_simp)

/-- Unnormalized speed `a exp(s) + b`. -/
theorem stripPower_offset {a b : ℝ} (ha : 0 < a) (x s : ℝ) :
    stripPower x (a * exp s + b) = stripPower (x / a) (exp s + b / a) := by
  have he : x ^ 2 + (a * exp s + b) ^ 2 = a ^ 2 * ((x / a) ^ 2 + (exp s + b / a) ^ 2) := by
    field_simp
  rw [stripPower, stripPower, he, sqrt_mul (sq_nonneg _), sqrt_sq ha.le, div_div]

section Finite

variable {a b r q : ℝ}

/-- Finite distance optimum including an amplitude `exp(q r)`. A charge
`q` against the spatial exponent rescales only the moving part of the
propagation speed. -/
theorem shifted_offsetRate (hx : 0 < x) (ha : 0 < a) (hb : 0 ≤ b)
    (hq : 0 ≤ q) (hr : 0 ≤ r) :
    let A := a * exp q
    let y := x / A
    let p := b / A
    let f := fun s ↦ (exp (q * r) * exp (-(s * r))) ^ stripPower x (a * exp s + b)
    IsLeast (f '' Ici 0) (exp (-(offsetRate y p * r))) := by
  intro A y p f
  have hA : 0 < A := by unfold A; positivity
  have hy : 0 < y := div_pos hx hA
  have hp : 0 ≤ p := div_nonneg hb hA.le
  have he (s : ℝ) :
      f (q + s) = exp (-(s * stripPower y (exp s + p) * r)) := by
    unfold f
    rw [← exp_add, ← exp_mul, exp_add, ← mul_assoc, stripPower_offset hA]
    unfold y p
    congr 1
    ring
  refine ⟨⟨q + offsetTilt y p, add_nonneg hq (offsetTilt_pos _ _).le, he _⟩, ?_⟩
  rintro _ ⟨s, _, rfl⟩
  rw [show f s = f (q + (s - q)) by rw [add_sub_cancel], he, exp_le_exp, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_right ?_ hr
  rcases le_total q s with h | h
  · exact (offsetRate_max hy hp (sub_nonneg.mpr h)).1
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (stripPower_pos hy _).le).trans
    (offsetRate_pos hy _).le

/-- Apply the finite-distance optimum directly to a family of estimates.
The amplitude may be zero, for instance at an empty boundary. -/
theorem le_shifted_offsetRate {z D C : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 ≤ b)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hD : 0 ≤ D) (hC : 0 ≤ C) (hamp : C ≤ exp (q * r))
    (h : ∀ s : ℝ, 0 ≤ s → z ≤ D * (C * exp (-(s * r))) ^ stripPower x (a * exp s + b)) :
    z ≤ D * exp (-(offsetRate (x / (a * exp q)) (b / (a * exp q)) * r)) := by
  obtain ⟨s, hs, he⟩ := (shifted_offsetRate hx ha hb hq hr).1
  rw [← he]
  exact (h s hs).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_right hamp (exp_pos _).le) (stripPower_pos hx _).le) hD)

end Finite

end SineStrip
