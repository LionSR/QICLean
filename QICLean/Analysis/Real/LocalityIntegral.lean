/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.SinhMoment
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Optimizing a locality estimate against the strip kernel

A linear bound at all times and a one-parameter exponential estimate
give a power law in time of order exactly the number of steps. We
optimize the parameter separately at each time. The strip integral
then admits both a factorial bound and a uniform decay bound. No split
of the integral at a temperature-dependent time is needed.
-/

@[expose] public section

open MeasureTheory
open scoped Real

namespace Real

/-- A scalar form of ordered locality. The variable `x` is inverse
temperature times a site budget, `b` is a normalized boundary cost
and `m` counts the required interaction steps. -/
structure LocalityEnvelope (g : ℝ → ℝ) (x b : ℝ) (m : ℕ) : Prop where
  rate_nonneg : 0 ≤ x
  boundary_nonneg : 0 ≤ b
  linear : ∀ t, g t ≤ b / 2 * x * |t|
  weighted : ∀ E : ℝ, 1 ≤ E → ∀ t,
    g t ≤ b / 2 * (E ^ m)⁻¹ * (exp (2 * x * E * |t|) - 1 - 2 * x * E * |t|)

/-- Decay per interaction step for a tilt parameter `d`. It is linear
in `x` at high temperature and exponential in `-1/x` at low temperature. -/
noncomputable def pathDecay (d x : ℝ) : ℝ :=
  if exp 1 * x ≤ d then x / d else exp (-(d / (exp 1 * x)))

variable {d x b : ℝ} {g : ℝ → ℝ} {m : ℕ}

theorem pathDecay_nonneg (hd : 0 < d) (hx : 0 ≤ x) : 0 ≤ pathDecay d x := by
  unfold pathDecay
  split <;> positivity

theorem pathDecay_lt_one (hd : 0 < d) (hx : 0 ≤ x) : pathDecay d x < 1 := by
  unfold pathDecay
  split
  · rename_i h
    rw [div_lt_one hd]
    nlinarith [add_one_le_exp 1]
  · rename_i h
    have hpos := hd.trans (lt_of_not_ge h)
    exact exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hd hpos))

/-- A simpler rational upper bound useful for uniform statements. -/
theorem pathDecay_le_div (hd : 0 < d) (hx : 0 ≤ x) :
    pathDecay d x ≤ x / (x + d / exp 1) := by
  have he := exp_pos 1
  have hden : 0 < x + d / exp 1 := by positivity
  unfold pathDecay
  split
  · rename_i h
    refine div_le_div_of_nonneg_left hx hden ?_
    rw [← le_sub_iff_add_le', div_le_iff₀ he]
    nlinarith [add_one_le_exp 1]
  · rename_i h
    have hx0 : 0 < x := pos_of_mul_pos_right (hd.trans (lt_of_not_ge h)) he.le
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), div_mul_eq_mul_div,
      mul_comm x (exp _), le_div_iff₀ hden]
    have he' := mul_le_mul_of_nonneg_right (add_one_le_exp (d / (exp 1 * x))) hx
    refine le_trans (le_of_eq ?_) he'
    field_simp
    ring

private theorem step_weight_le (hd : 0 < d) (hx : 0 ≤ x) {z s : ℝ}
    (hrel : d * s = exp 1 * x * z) : min s 1 ≤ pathDecay d x * exp z := by
  unfold pathDecay
  split
  · refine (min_le_left _ _).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm s, hrel]
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (z - 1)) (exp_pos 1).le
    rw [sub_add_cancel, ← exp_add, show 1 + (z - 1) = z by ring] at h
    exact le_trans (by rw [mul_comm (exp 1) x, mul_assoc]) (mul_le_mul_of_nonneg_left h hx)
  · rename_i h
    have hp := hd.trans (lt_of_not_ge h)
    have hu := div_le_one_of_le₀ (le_of_not_ge h) hp.le
    have he : z = d / (exp 1 * x) * s := by
      rw [div_mul_eq_mul_div, eq_div_iff hp.ne', hrel, mul_comm]
    rw [← exp_add, he, show -(d / (exp 1 * x)) + d / (exp 1 * x) * s =
      d / (exp 1 * x) * (s - 1) by ring]
    rcases le_total s 1 with hs | hs
    · refine (min_le_left _ _).trans ((le_trans ?_
        (add_one_le_exp (d / (exp 1 * x) * (s - 1)))))
      nlinarith
    · exact (min_le_right _ _).trans (one_le_exp
        (mul_nonneg (div_nonneg hd.le hp.le) (sub_nonneg.mpr hs)))

namespace LocalityEnvelope

variable (h : LocalityEnvelope g x b m)

include h

/-- **Full power of time.** Optimize `E` when `2x|t| ≤ m` and use the
linear bound outside that regime. -/
theorem pow_le (hm : 1 ≤ m) (t : ℝ) :
    g t ≤ b / 2 * (2 * exp 1 * x * |t| / m) ^ m := by
  have hb := h.boundary_nonneg
  have hx := h.rate_nonneg
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let u := 2 * x * |t|
  have hu : 0 ≤ u := by unfold u; positivity
  by_cases hu0 : u = 0
  · have he : b / 2 * x * |t| = 0 := by
      rw [show b / 2 * x * |t| = b / 4 * u by unfold u; ring, hu0, mul_zero]
    exact (h.linear t).trans (he.le.trans (by positivity))
  have hpos := lt_of_le_of_ne hu (Ne.symm hu0)
  have hs : 2 * exp 1 * x * |t| / m = exp 1 * (u / m) := by unfold u; ring
  rw [hs]
  rcases le_total u (m : ℝ) with hl | hl
  · have heq : 2 * x * ((m : ℝ) / u) * |t| = m := by
      rw [show 2 * x * ((m : ℝ) / u) * |t| = (m : ℝ) / u * u by unfold u; ring,
        div_mul_cancel₀ _ hpos.ne']
    refine (h.weighted (m / u) ((one_le_div hpos).mpr hl) t).trans ?_
    rw [heq, mul_pow, ← inv_pow, inv_div, ← exp_natCast_mul, mul_one]
    refine (mul_le_mul_of_nonneg_left (show exp m - 1 - m ≤ exp m by linarith)
      (by positivity : 0 ≤ b / 2 * (u / m) ^ m)).trans_eq ?_
    ring
  · refine (h.linear t).trans ?_
    rw [mul_assoc, show x * |t| = u / 2 by unfold u; ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hv := (one_le_div hm').mpr hl
    have he : (m : ℝ) ≤ exp m := by linarith [add_one_le_exp (m : ℝ)]
    calc u / 2 ≤ (m : ℝ) * (u / m) := by
            rw [mul_div_cancel₀ _ hm'.ne']
            linarith
      _ ≤ exp m * (u / m) ^ m := mul_le_mul he (le_self_pow₀ hv (by omega))
          (by positivity) (exp_pos _).le
      _ = _ := by rw [mul_pow, ← exp_natCast_mul, mul_one]

private theorem min_pow_le (hm : 2 ≤ m) (t : ℝ) :
    let s := 2 * exp 1 * x * |t| / m
    g t ≤ b * m / 4 * s ^ 2 * min s 1 ^ (m - 2) := by
  intro s
  have hb := h.boundary_nonneg
  have hx := h.rate_nonneg
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := by linarith
  have hs : 0 ≤ s := by unfold s; positivity
  rcases le_total s 1 with hl | hl
  · rw [min_eq_left hl, mul_assoc, ← pow_add, Nat.add_sub_of_le hm]
    exact (h.pow_le (by omega) t).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hs _))
  rw [min_eq_right hl, one_pow, mul_one]
  refine (h.linear t).trans ?_
  calc _ ≤ b / 2 * x * |t| * exp 1 :=
          le_mul_of_one_le_right (by positivity) (one_le_exp zero_le_one)
    _ = b * m / 4 * s := by unfold s; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide)) (by positivity)

/-- A pointwise estimate in which two powers of time are reserved for
the singularity of the strip kernel. All remaining powers yield decay. -/
theorem weighted_sq_le (hm : 2 ≤ m) (hd : 0 < d) (t : ℝ) :
    g t ≤ (b * (exp 1 * x) ^ 2 / m * pathDecay d x ^ (m - 2)) *
      (t ^ 2 * exp (2 * d * |t|)) := by
  let s := 2 * exp 1 * x * |t| / m
  let z := 2 * d * |t| / m
  have hb := h.boundary_nonneg
  have hx := h.rate_nonneg
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hs : 0 ≤ s := by unfold s; positivity
  have hz : 0 ≤ z := by unfold z; positivity
  have hq := pathDecay_nonneg hd hx
  have hi : min s 1 ≤ pathDecay d x * exp z :=
    step_weight_le hd hx (by unfold s z; ring)
  have he : ((m - 2 : ℕ) : ℝ) * z ≤ 2 * d * |t| := by
    refine (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le m 2) : ((m - 2 : ℕ) : ℝ) ≤ m) hz).trans_eq ?_
    exact mul_div_cancel₀ _ hp.ne'
  refine (h.min_pow_le hm t).trans ?_
  have hi' := pow_le_pow_left₀ (le_min hs zero_le_one) hi (m - 2)
  rw [mul_pow, ← exp_natCast_mul] at hi'
  have hi'' := hi'.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (pow_nonneg hq _))
  refine (mul_le_mul_of_nonneg_left hi'' (by positivity : 0 ≤ b * m / 4 * s ^ 2)).trans_eq ?_
  unfold s
  rw [div_pow, mul_pow _ |t|, sq_abs]
  field_simp
  ring

/-- **All-temperature bound** with a tunable rate `0 < d < π`. The
prefactor decays as the reciprocal of the separation. -/
theorem integral_le (hm : 2 ≤ m) (hd : 0 < d) (hlt : d < π) (hg : ∀ t, 0 ≤ g t) :
    ∫ t : ℝ, π / sinh (π * t) ^ 2 * g t ≤
      (b * (exp 1 * x) ^ 2 / m * pathDecay d x ^ (m - 2)) * ((π / (π - d)) ^ 3 / 3) := by
  let K := b * (exp 1 * x) ^ 2 / m * pathDecay d x ^ (m - 2)
  have hb := h.boundary_nonneg
  have hq := pathDecay_nonneg hd h.rate_nonneg
  have hK : 0 ≤ K := by unfold K; positivity
  have hδ := sub_pos.mpr hlt
  refine le_trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun t ↦ mul_nonneg (by positivity) (hg t))
    ((integrable_pi_mul_sq_div_sinh_sq hδ).const_mul K)
    (Filter.Eventually.of_forall fun t ↦ ?_)) ?_
  · exact (mul_le_mul_of_nonneg_left (h.weighted_sq_le hm hd t)
      (by positivity : 0 ≤ π / sinh (π * t) ^ 2)).trans
      ((le_of_eq (by unfold K; ring)).trans
        (mul_le_mul_of_nonneg_left (sinh_moment_weight_le hd.le hlt t) hK))
  · rw [integral_const_mul, integral_pi_mul_sq_div_sinh_sq_eq hδ]

/-- **Factorial bound** for the full power of inverse temperature.
The p-series is `ζ(m)`. -/
theorem integral_le_factorial (hm : 2 ≤ m) (hg : ∀ t, 0 ≤ g t) :
    ∫ t : ℝ, π / sinh (π * t) ^ 2 * g t ≤
      2 * b * m.factorial * (exp 1 * x / (π * m)) ^ m *
        ∑' n : ℕ, 1 / (n : ℝ) ^ m := by
  let K := b / 2 * (2 * exp 1 * x / m) ^ m
  refine le_trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun t ↦ mul_nonneg (by positivity) (hg t))
    ((integrable_abs_pow_div_sinh_sq pi_pos hm).const_mul K)
    (Filter.Eventually.of_forall fun t ↦ ?_)) (le_of_eq ?_)
  · refine (mul_le_mul_of_nonneg_left (h.pow_le (by omega) t)
      (by positivity : 0 ≤ π / sinh (π * t) ^ 2)).trans_eq ?_
    unfold K
    rw [div_pow, mul_pow _ |t|, div_pow]
    ring
  · rw [integral_const_mul, integral_abs_pow_div_sinh_sq pi_pos hm]
    unfold K
    rw [mul_assoc 2 (exp 1) x, div_pow, mul_pow 2, div_pow, mul_pow π, mul_pow 2]
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    field_simp
    ring

end LocalityEnvelope

/-- Absorbing the polynomial prefactor by the area bound at small
separations. This keeps a full power of temperature per interaction step. -/
theorem pathDecay_of_area_and_moment {y : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hd : 0 < d) (hlt : d < π) (harea : y ≤ b * x)
    (hmoment : 2 ≤ m → y ≤ b * (exp 1 * x) ^ 2 / m * pathDecay d x ^ (m - 2) *
      ((π / (π - d)) ^ 3 / 3)) :
    y ≤ max (exp 2) (exp 1 ^ 2 * d / 6 * (π / (π - d)) ^ 3) *
      (b * x) * pathDecay d x ^ (m - 1) := by
  have he := exp_pos 1
  have hq := pathDecay_nonneg hd hx
  have ht : 0 < π - d := sub_pos.mpr hlt
  let q := pathDecay d x
  have hsmall (hs : 1 ≤ exp 2 * q ^ (m - 1)) :
      y ≤ max (exp 2) (exp 1 ^ 2 * d / 6 * (π / (π - d)) ^ 3) *
        (b * x) * q ^ (m - 1) := by
    refine harea.trans ?_
    rw [mul_comm _ (b * x), mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (hs.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq _)))
  rcases le_or_gt 2 m with hm | hm
  swap
  · exact hsmall (by rw [show m - 1 = 0 by omega, pow_zero, mul_one]; exact one_le_exp zero_le_two)
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  rcases le_or_gt (2 * exp 1 * x) (m * d) with hfar | hnear
  · have hxq : 2 * x ≤ m * d * q := by
      unfold q pathDecay
      split
      · field_simp
        nlinarith
      · rename_i h
        have hpos := hd.trans (lt_of_not_ge h)
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (neg_le_neg (div_le_one_of_le₀ (le_of_not_ge h) hpos.le)))
          (by positivity : 0 ≤ m * d))
        rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ he]
        linarith
    have hmain : b * (exp 1 * x) ^ 2 / m ≤ (exp 1 ^ 2 * d / 2) * (b * x) * q := by
      rw [div_le_iff₀ hm0]
      have h' := mul_le_mul_of_nonneg_left hxq (show 0 ≤ b * x * exp 1 ^ 2 by positivity)
      linarith
    refine (hmoment hm).trans ?_
    calc _ ≤ (exp 1 ^ 2 * d / 2) * (b * x) * q * q ^ (m - 2) * ((π / (π - d)) ^ 3 / 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hmain (pow_nonneg hq _)) (by positivity)
      _ = (exp 1 ^ 2 * d / 6 * (π / (π - d)) ^ 3) * (b * x) * q ^ (m - 1) := by
        rw [show m - 1 = m - 2 + 1 by omega, pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (pow_nonneg hq _)
  · have hne : ¬ exp 1 * x ≤ d := by nlinarith
    have hp := hd.trans (lt_of_not_ge hne)
    apply hsmall
    unfold q pathDecay
    rw [ite_eq_right hne, ← exp_natCast_mul, ← exp_add]
    apply one_le_exp
    have hle : ((m - 1 : ℕ) : ℝ) * d ≤ 2 * (exp 1 * x) :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le m 1)) hd.le).trans
        (by linarith)
    rw [mul_neg, ← mul_div_assoc]
    linarith [(div_le_iff₀ hp).mpr hle]

/-- A numerical choice with no dependence of the prefactor on the
temperature, separation, site dimension or spatial geometry. -/
theorem pathDecay_half_pi_of_area_and_moment {y : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (harea : y ≤ b * x)
    (hmoment : 2 ≤ m → y ≤ b * (exp 1 * x) ^ 2 / m * pathDecay (π / 2) x ^ (m - 2) *
      ((π / (π - π / 2)) ^ 3 / 3)) :
    y ≤ 16 * (b * x) * pathDecay (π / 2) x ^ (m - 1) := by
  have hp := half_pos pi_pos
  refine (pathDecay_of_area_and_moment hx hb hp (half_lt_self pi_pos) harea hmoment).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (pow_nonneg (pathDecay_nonneg hp hx) _))
  have he : exp 1 ≤ 11 / 4 := exp_one_lt_d9.le.trans (by norm_num)
  have hes := pow_le_pow_left₀ (exp_pos _).le he 2
  have hπ : π / (π - π / 2) = 2 := by field_simp; ring
  rw [show exp 2 = exp 1 ^ 2 by rw [sq, ← exp_add]; norm_num, hπ]
  exact max_le (by linarith)
    (by nlinarith [mul_le_mul hes pi_lt_d2.le pi_pos.le (by norm_num)])

end Real
