/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.SpechtDual
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Differential comparison for the optimal Pinsker curve

Let `p` be a proposed lower bound, with derivative `t` and second
derivative `b`. A single algebraic inequality in `x, t, b` suffices.
It implies that the derivative of `logSpecht (2 * ·)` evaluated at
`t x` is at most `x`. This avoids inverting a transcendental function.
-/

@[expose] public section

open Set

namespace Real

variable {d : ℝ}

private theorem nonneg_of_deriv_on_negative {f : ℝ → ℝ}
    (hd : 0 ≤ d) (hf : ContinuousOn f (Icc 0 d)) (h0 : f 0 = 0)
    (h : ∀ x ∈ Ioo 0 d, f x < 0 → ∃ a ≥ (0 : ℝ), HasDerivAt f a x) : 0 ≤ f d := by
  let Z := {x : Icc (0 : ℝ) d | 0 ≤ f x.val}
  have hZ : IsCompact Z := (isClosed_le continuous_const
    (continuousOn_iff_continuous_domRestrict.mp hf)).isCompact
  obtain ⟨z, hz, hmax⟩ := hZ.exists_isGreatest ⟨⟨0, le_rfl, hd⟩, h0.ge⟩
  have hh (x : ℝ) (hx : x ∈ interior (Icc z.val d)) :
      ∃ a ≥ (0 : ℝ), HasDerivAt f a x := by
    rw [interior_Icc] at hx
    have hx' : x ∈ Ioo 0 d := ⟨z.property.1.trans_lt hx.1, hx.2⟩
    refine h x hx' (lt_of_not_ge fun hfx ↦ ?_)
    exact hx.1.not_ge (hmax (show (⟨x, Ioo_subset_Icc_self hx'⟩ : Icc (0 : ℝ) d) ∈ Z from hfx))
  have hm : MonotoneOn f (Icc z.val d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hf.mono (Icc_subset_Icc z.property.1 le_rfl)) ?_ ?_
    · intro x hx
      obtain ⟨_, _, ha⟩ := hh x hx
      exact ha.differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨_, ha, h'⟩ := hh x hx
    rwa [h'.deriv]
  exact le_trans (show 0 ≤ f z.val from hz)
    (hm (left_mem_Icc.mpr z.property.2) (right_mem_Icc.mpr z.property.2) z.property.2)

private theorem derivative_comparison {x t b c : ℝ} (hx : 0 < x) (ht : x < t) (hb : 0 ≤ b)
    (hq : 0 ≤ c * (2 * x * b * √(t * (t - x)) - ((4 * t - 3 * x) * b - t)))
    (hneg : c * (t * cosh t - (1 + √(t * (t - x))) * sinh t) < 0) :
    0 ≤ c * (b * cosh t + t * (sinh t * b) -
      ((b * (t - x) + t * (b - 1)) / (2 * √(t * (t - x))) * sinh t +
      (1 + √(t * (t - x))) * (cosh t * b))) := by
  let u := √(t * (t - x))
  have ht0 := hx.trans ht
  have hp := mul_pos ht0 (sub_pos.mpr ht)
  have hu : 0 < u := sqrt_pos.mpr hp
  have he : u ^ 2 = t * (t - x) := sq_sqrt hp.le
  have hn := mul_nonneg hq (mul_nonneg ht0.le (sinh_pos_iff.mpr ht0).le)
  have hf := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2 * u ^ 2 * b by positivity) hneg.le
  have he' := congrArg (fun a ↦ 2 * a * b * (1 + u) * sinh t * c) he
  change 0 ≤ c * (b * cosh t + t * (sinh t * b) -
    ((b * (t - x) + t * (b - 1)) / (2 * u) * sinh t + (1 + u) * (cosh t * b)))
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2 * u * t by positivity)
  field_simp
  dsimp only [u] at *
  linarith only [hn, hf, he']

private theorem langevin_comparison {t b : ℝ → ℝ} {c : ℝ} (hd : 0 < d)
    (hc : ContinuousOn t (Icc 0 d)) (h0 : t 0 = 0) (ht : ∀ x ∈ Ioc 0 d, x < t x)
    (hb : ∀ x ∈ Ioo 0 d, HasDerivAt t (b x) x ∧ 0 ≤ b x)
    (hq : ∀ x ∈ Ioo 0 d, 0 ≤ c * (2 * x * b x * √(t x * (t x - x)) -
      ((4 * t x - 3 * x) * b x - t x))) :
    0 ≤ c * (d - t d * (1 - (cosh (t d) / sinh (t d) - 1 / t d) ^ 2)) := by
  let u (x : ℝ) := √(t x * (t x - x))
  let f (x : ℝ) := t x * cosh (t x) - (1 + u x) * sinh (t x)
  have h : 0 ≤ c * f d := by
    have hc' : ContinuousOn f (Icc 0 d) :=
      (hc.mul (continuous_cosh.comp_continuousOn hc)).sub
        ((continuousOn_const.add (hc.mul (hc.sub continuousOn_id)).sqrt).mul
          (continuous_sinh.comp_continuousOn hc))
    refine nonneg_of_deriv_on_negative hd.le
      (f := fun x ↦ c * f x) (continuousOn_const.mul hc') (by simp [f, h0]) ?_
    intro x hx hneg
    have htx := ht x (Ioo_subset_Ioc_self hx)
    obtain ⟨ht', hb'⟩ := hb x hx
    have hh := ((ht'.fun_mul ((hasDerivAt_cosh _).comp x ht')).fun_sub
      ((((ht'.fun_mul (ht'.fun_sub (hasDerivAt_id' x))).sqrt
        (mul_pos (hx.1.trans htx) (sub_pos.mpr htx)).ne').const_add 1).fun_mul
          ((hasDerivAt_sinh _).comp x ht')))
    exact ⟨_, derivative_comparison hx.1 htx hb' (hq x hx) hneg, hh.const_mul c⟩
  have htd := ht d ⟨hd, le_rfl⟩
  have ht0 := hd.trans htd
  have hs := sinh_pos_iff.mpr ht0
  let L := cosh (t d) / sinh (t d) - 1 / t d
  have hl : 0 ≤ c * (L - u d / t d) := by
    unfold L
    change 0 ≤ c * (t d * cosh (t d) - (1 + u d) * sinh (t d)) at h
    field_simp
    linarith only [h]
  have hu : 0 ≤ u d := sqrt_nonneg _
  have hn : 0 ≤ L := (max_le_iff.mp (langevin_bounds ht0).1).1
  have hh := mul_nonneg hl (add_nonneg hn (div_nonneg hu ht0.le))
  rw [mul_assoc, mul_comm (L - _), ← sq_sub_sq, div_pow, show u d ^ 2 = t d * (t d - d) from
    sq_sqrt (mul_nonneg ht0.le (sub_nonneg.mpr htd.le))] at hh
  refine (mul_nonneg hh ht0.le).trans_eq ?_
  unfold L
  field_simp
  ring

private theorem specht_comparison {p t b : ℝ → ℝ} {c : ℝ} (hd : 0 ≤ d)
    (hp : ContinuousOn p (Icc 0 d)) (hc : ContinuousOn t (Icc 0 d))
    (hp0 : p 0 = 0) (h0 : t 0 = 0) (ht : ∀ x ∈ Ioc 0 d, x < t x)
    (hp' : ∀ x ∈ Ioo 0 d, HasDerivAt p (t x) x)
    (hb : ∀ x ∈ Ioo 0 d, HasDerivAt t (b x) x ∧ 0 ≤ b x)
    (hq : ∀ x ∈ Ioo 0 d, 0 ≤ c * (2 * x * b x * √(t x * (t x - x)) -
      ((4 * t x - 3 * x) * b x - t x))) :
    0 ≤ c * (d * t d - logSpecht (2 * t d) - p d) := by
  let f (x : ℝ) := x * t x - logSpecht (2 * t x) - p x
  have he : ContinuousOn (fun x ↦ logSpecht (2 * t x)) (Icc 0 d) := by
    intro x hx
    have ht0 : 0 ≤ t x := by
      rcases hx.1.eq_or_lt with rfl | h
      · exact h0.ge
      exact (h.trans (ht x ⟨h, hx.2⟩)).le
    have hu : ContinuousOn (fun x ↦ 2 * t x) (Icc 0 d) := continuousOn_const.mul hc
    have hx' : 0 ≤ (fun x ↦ 2 * t x) x := mul_nonneg (by norm_num) ht0
    exact (continuousAt_logSpecht hx').comp_continuousWithinAt
      (f := fun y ↦ 2 * t y) (hu x hx)
  refine nonneg_of_deriv_on_negative (f := fun x ↦ c * f x) hd
    (continuousOn_const.mul (((continuousOn_id.mul hc).sub he).sub hp))
    (by simp [f, hp0, h0]) ?_
  intro x hx _
  obtain ⟨hder, hn⟩ := hb x hx
  have htx := hx.1.trans (ht x (Ioo_subset_Ioc_self hx))
  have h := langevin_comparison hx.1 (hc.mono (Icc_subset_Icc le_rfl hx.2.le)) h0
    (fun y hy ↦ ht y ⟨hy.1, hy.2.trans hx.2.le⟩)
    (fun y hy ↦ hb y ⟨hy.1, hy.2.trans hx.2⟩)
    (fun y hy ↦ hq y ⟨hy.1, hy.2.trans hx.2⟩)
  refine ⟨_, ?_, ((((hasDerivAt_id' x).fun_mul hder).fun_sub
    ((hasDerivAt_logSpecht_two_mul htx).comp x hder)).fun_sub (hp' x hx)).const_mul c⟩
  linarith only [mul_nonneg h hn]

/-- **Differential certificate for Pinsker lower bounds.** The algebraic
condition compares `t = p'` to the inverse derivative of the log Specht
ratio. Both `p` and its slope may diverge outside the given interval. -/
theorem le_mul_sub_logSpecht_of_deriv {p t b : ℝ → ℝ} (hd : 0 ≤ d)
    (hp : ContinuousOn p (Icc 0 d)) (hc : ContinuousOn t (Icc 0 d))
    (hp0 : p 0 = 0) (h0 : t 0 = 0) (ht : ∀ x ∈ Ioc 0 d, x < t x)
    (hp' : ∀ x ∈ Ioo 0 d, HasDerivAt p (t x) x)
    (hb : ∀ x ∈ Ioo 0 d, HasDerivAt t (b x) x ∧ 0 ≤ b x)
    (hq : ∀ x ∈ Ioo 0 d, ((4 * t x - 3 * x) * b x - t x) ^ 2 ≤
      4 * x ^ 2 * b x ^ 2 * t x * (t x - x)) :
    p d ≤ d * t d - logSpecht (2 * t d) := by
  rw [← sub_nonneg, ← one_mul (d * t d - logSpecht (2 * t d) - p d)]
  refine specht_comparison hd hp hc hp0 h0 ht hp' hb ?_
  intro x hx
  obtain ⟨_, hn⟩ := hb x hx
  have htx := ht x (Ioo_subset_Ioc_self hx)
  have hx0 := hx.1
  rw [one_mul, sub_nonneg]
  refine le_of_sq_le_sq ((hq x hx).trans_eq ?_) (by positivity)
  rw [mul_pow, sq_sqrt (mul_nonneg (hx0.trans htx).le (sub_nonneg.mpr htx.le))]
  ring

/-- **Upper comparison for the optimal Pinsker curve.** Reversing the
certificate bounds every slope in the dual problem, including slopes
outside the range of `t` on this interval. -/
theorem mul_sub_logSpecht_le_of_deriv {p t b : ℝ → ℝ} (hd : 0 ≤ d)
    (hp : ContinuousOn p (Icc 0 d)) (hc : ContinuousOn t (Icc 0 d))
    (hp0 : p 0 = 0) (h0 : t 0 = 0) (ht : ∀ x ∈ Ioc 0 d, x < t x)
    (hp' : ∀ x ∈ Ioo 0 d, HasDerivAt p (t x) x)
    (hb : ∀ x ∈ Ioo 0 d, HasDerivAt t (b x) x ∧ 1 ≤ b x)
    (hq : ∀ x ∈ Ioo 0 d, 4 * x ^ 2 * b x ^ 2 * t x * (t x - x) ≤
      ((4 * t x - 3 * x) * b x - t x) ^ 2)
    {s : ℝ} (hs : 0 ≤ s) : d * s - logSpecht (2 * s) ≤ p d := by
  rcases hd.eq_or_lt with rfl | hd
  · simpa [hp0] using logSpecht_nonneg (show 0 ≤ 2 * s by positivity)
  have hb' (x : ℝ) (hx : x ∈ Ioo 0 d) : HasDerivAt t (b x) x ∧ 0 ≤ b x :=
    ⟨(hb x hx).1, zero_le_one.trans (hb x hx).2⟩
  have hk (x : ℝ) (hx : x ∈ Ioo 0 d) : 0 ≤ (-1 : ℝ) * (2 * x * b x * √(t x * (t x - x)) -
      ((4 * t x - 3 * x) * b x - t x)) := by
    have htx := ht x (Ioo_subset_Ioc_self hx)
    have hx0 := hx.1
    rw [neg_one_mul, neg_nonneg, sub_nonpos]
    refine le_of_sq_le_sq (le_trans (le_of_eq ?_) (hq x hx)) ?_
    · rw [mul_pow, sq_sqrt (mul_nonneg (hx0.trans htx).le (sub_nonneg.mpr htx.le))]
      ring
    have h := le_mul_of_one_le_right
      (show 0 ≤ 4 * t x - 3 * x by linarith) (hb x hx).2
    linarith
  have hu (y : ℝ) (hy : y ∈ Icc 0 d) : y * t y - logSpecht (2 * t y) ≤ p y := by
    have hi := Icc_subset_Icc (a₁ := (0 : ℝ)) le_rfl hy.2
    have h := specht_comparison hy.1 (hp.mono hi) (hc.mono hi) hp0 h0
      (fun x hx ↦ ht x ⟨hx.1, hx.2.trans hy.2⟩)
      (fun x hx ↦ hp' x ⟨hx.1, hx.2.trans_le hy.2⟩)
      (fun x hx ↦ hb' x ⟨hx.1, hx.2.trans_le hy.2⟩)
      (fun x hx ↦ hk x ⟨hx.1, hx.2.trans_le hy.2⟩)
    linarith only [h]
  rcases le_total (t d) s with h | h
  · have hl := langevin_comparison hd hc h0 ht hb' hk
    have ht0 := hd.trans (ht d ⟨hd, le_rfl⟩)
    linarith only [mul_nonneg (sub_nonneg.mpr h) hl, hu d ⟨hd.le, le_rfl⟩,
      logSpecht_tangent ht0 hs]
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hd.le hc
    (show s ∈ Icc (t 0) (t d) from ⟨h0.trans_le hs, h⟩)
  have hm : MonotoneOn t (Icc 0 d) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc (f' := b) ?_ ?_ <;>
      rw [interior_Icc]
    · exact fun x hx ↦ (hb x hx).1.hasDerivWithinAt
    exact fun x hx ↦ (hb' x hx).2
  have hm' : MonotoneOn (fun x ↦ p x - x * s) (Icc y d) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((hp.mono (Icc_subset_Icc hy.1 le_rfl)).sub (by fun_prop))
      (f' := fun x ↦ t x - 1 * s) ?_ ?_ <;> rw [interior_Icc]
    · intro x hx
      exact ((hp' x ⟨hy.1.trans_lt hx.1, hx.2⟩).fun_sub
        ((hasDerivAt_id' x).mul_const s)).hasDerivWithinAt
    intro x hx
    rw [one_mul, ← he, sub_nonneg]
    exact hm hy ⟨hy.1.trans hx.1.le, hx.2.le⟩ hx.1.le
  have h' := hu y hy
  rw [he] at h'
  linarith only [h', hm' (left_mem_Icc.mpr hy.2) (right_mem_Icc.mpr hy.2) hy.2]

end Real
