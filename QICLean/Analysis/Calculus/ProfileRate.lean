/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.StripTangent
public import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Compact

/-!
# Optimizing a convex propagation profile

For a positive convex speed `V`, including a maximum of finitely many
site moments, a single supporting line characterizes the unique best
exponent. The corresponding affine bound solves the dual minimization
problem. No differentiability or choice of an active site is needed.
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace SineStrip

variable {x u s c d : ℝ} {V : ℝ → ℝ}

/-- Optimality certificate for the spatial tilt `u` at a spectral scale `x`.
The inequality is a supporting line written without divisions. -/
structure IsOptimalTilt (x : ℝ) (V : ℝ → ℝ) (u : ℝ) : Prop where
  /-- Positive spatial weight. -/
  pos : 0 < u
  /-- Positive speed at the selected spatial weight. -/
  speed : 0 < V u
  /-- Support inequality on the full half-line. -/
  support : ∀ s, 0 ≤ s → s * (x ^ 2 + V u ^ 2) ≤ u * (x ^ 2 + V u * V s)

/-- It suffices to exhibit a supporting line with the right slope. -/
theorem isOptimalTilt_of_line (hu : 0 < u) (hv : 0 < V u)
    (hb : V u * (u * d - V u) = x ^ 2)
    (ht : ∀ s, 0 ≤ s → V u + d * (s - u) ≤ V s) : IsOptimalTilt x V u := by
  refine ⟨hu, hv, fun s hs ↦ ?_⟩
  rw [← hb]
  linarith only [mul_le_mul_of_nonneg_left (ht s hs) (mul_pos hu hv).le]

namespace IsOptimalTilt

/-- The certified tilt is the unique maximizer. -/
theorem optimal (h : IsOptimalTilt x V u) (hx : 0 < x) (hs : 0 ≤ s) :
    s * stripPower x (V s) ≤ u * stripPower x (V u) ∧
      (s * stripPower x (V s) = u * stripPower x (V u) ↔ s = u) := by
  have hu := h.pos
  have hv := h.speed
  let d := (x ^ 2 + V u ^ 2) / (u * V u)
  refine stripPower_optimal_of_tangent hx hs hu.le hv (d := d)
    (by unfold d; positivity) ?_ ?_ (fun he ↦ congrArg V he)
  · unfold d
    field_simp
    ring
  unfold d
  field_simp
  linarith only [h.support s hs]

theorem unique (h : IsOptimalTilt x V u) (hx : 0 < x) (hs : IsOptimalTilt x V s) :
    s = u :=
  (h.optimal hx hs.pos.le).2.mp (le_antisymm (h.optimal hx hs.pos.le).1 (hs.optimal hx h.pos.le).1)

theorem isGreatest (h : IsOptimalTilt x V u) (hx : 0 < x) :
    IsGreatest ((fun s ↦ s * stripPower x (V s)) '' Ici 0) (u * stripPower x (V u)) := by
  refine ⟨⟨u, h.pos.le, rfl⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (h.optimal hx hs).1

/-- **Strong duality** between choosing a spatial weight and finding
the best affine lower bound for propagation speed. -/
theorem isLeast (h : IsOptimalTilt x V u) (hx : 0 < x) :
    IsLeast {r : ℝ | ∃ d c : ℝ, 0 < d ∧ (∀ s, 0 ≤ s → s * d ≤ V s + c) ∧
      r = √(x ^ 2 + c ^ 2) / d} (u * stripPower x (V u)) := by
  have hu := h.pos
  have hv := h.speed
  let d := (x ^ 2 + V u ^ 2) / (u * V u)
  let c := x ^ 2 / V u
  have hd : 0 < d := by unfold d; positivity
  have hl (s : ℝ) (hs : 0 ≤ s) : s * d ≤ V s + c := by
    unfold d c
    field_simp
    linarith only [h.support s hs]
  refine ⟨⟨d, c, hd, hl, (stripPower_le_of_line hx hu.le hd (hl u hu.le)).2.mpr ?_⟩, ?_⟩
  · unfold c d
    constructor <;> field_simp
    ring
  rintro _ ⟨d', c', hd', hl', rfl⟩
  exact (stripPower_le_of_line hx hu.le hd' (hl' _ hu.le)).1

end IsOptimalTilt

private theorem square_compare (hx : 0 < x) (hs : 0 ≤ s)
    (h : s * stripPower x (V s) ≤ u * stripPower x (V u)) :
    s ^ 2 * (x ^ 2 + V u ^ 2) ≤ u ^ 2 * (x ^ 2 + V s ^ 2) := by
  rw [stripPower, stripPower, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity), mul_right_comm s, mul_right_comm u] at h
  have he := pow_le_pow_left₀ (by positivity) (le_of_mul_le_mul_right h hx) 2
  rwa [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)] at he

/-- For a convex speed the supporting line is necessary even at a kink. -/
theorem isOptimalTilt_of_max (hx : 0 < x) (hu : 0 < u) (hv : ∀ s, 0 ≤ s → 0 < V s)
    (hc : ConvexOn ℝ (Ici 0) V)
    (h : ∀ s, 0 ≤ s → s * stripPower x (V s) ≤ u * stripPower x (V u)) :
    IsOptimalTilt x V u := by
  refine ⟨hu, hv _ hu.le, fun s hs ↦ ?_⟩
  let B := u ^ 2 * (V s - V u) ^ 2 - (s - u) ^ 2 * (x ^ 2 + V u ^ 2)
  let A := 2 * u * (u * (x ^ 2 + V u * V s) - s * (x ^ 2 + V u ^ 2))
  have ht : Tendsto (fun t : ℝ ↦ A + t * B) (𝓝[>] 0) (𝓝 A) := by
    have hf : Continuous (fun t : ℝ ↦ A + t * B) := by fun_prop
    simpa only [zero_mul, add_zero] using
      ((hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have ha : 0 ≤ A := by
    apply ge_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with t ht'
    have ht₀ := ht'.1
    have ht₁ := sub_nonneg.mpr ht'.2.le
    have hy : 0 ≤ (1 - t) * u + t * s := by positivity
    have hl := hc.2 (show u ∈ Ici 0 from hu.le) (show s ∈ Ici 0 from hs)
      ht₁ ht₀.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hl
    have he := (square_compare hx hy (h _ hy)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (pow_le_pow_left₀ (hv _ hy).le hl 2)) (sq_nonneg u))
    refine nonneg_of_mul_nonneg_right ?_ ht₀
    unfold A B
    linarith only [he]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ha (by positivity : 0 < 2 * u))

/-- **Existence and uniqueness for superlinear convex profiles.** A single
positive exponential contribution to the speed suffices for the growth
hypothesis, even when other contributions switch at some parameter. -/
theorem existsUnique_optimalTilt (hx : 0 < x) (hv : ∀ s, 0 ≤ s → 0 < V s)
    (hc : ConvexOn ℝ (Ici 0) V) (ht : ContinuousOn V (Ici 0))
    (hg : ∀ b : ℝ, ∃ R : ℝ, ∀ s ≥ R, b * s ≤ V s) :
    ∃! u, IsOptimalTilt x V u := by
  let R := √(x ^ 2 + V 1 ^ 2)
  let f := fun s ↦ s * stripPower x (V s)
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨a, ha⟩ := hg R
  have hf : ContinuousOn f (Icc 0 (max 1 a)) := by
    apply continuousOn_id.mul
    exact continuousOn_const.div
      ((continuousOn_const.add ((ht.mono Icc_subset_Ici_self).pow 2)).sqrt)
      (fun _ _ ↦ (by positivity : √(x ^ 2 + _ ^ 2) ≠ 0))
  have h1 : (1 : ℝ) ∈ Icc 0 (max 1 a) := ⟨zero_le_one, le_max_left _ _⟩
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_, h1⟩ hf
  have he : f 1 ≤ f u := hm h1
  have hu' : 0 < u := pos_of_mul_pos_left ((mul_pos one_pos
    (stripPower_pos hx (V 1))).trans_le he) (stripPower_pos hx _).le
  have hm' : IsOptimalTilt x V u := by
    refine isOptimalTilt_of_max hx hu' hv hc fun s hs ↦ ?_
    rcases le_total s (max 1 a) with h | h
    · exact hm ⟨hs, h⟩
    refine le_trans ?_ he
    change s * (x / √(x ^ 2 + V s ^ 2)) ≤ 1 * (x / R)
    rw [one_mul, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hR, mul_comm s, mul_assoc,
      mul_comm s R]
    exact mul_le_mul_of_nonneg_left ((ha s ((le_max_right _ _).trans h)).trans
      (le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))) hx.le
  exact ⟨u, hm', fun _ hp ↦ hm'.unique hx hp⟩

/-- A convenient test of superlinear growth. -/
theorem superlinear_of_exponential {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ s, 0 ≤ s → b * exp (a * s) ≤ V s) :
    ∀ m : ℝ, ∃ R : ℝ, ∀ s ≥ R, m * s ≤ V s := by
  intro m
  refine ⟨max 0 (2 * m / (b * a ^ 2)), fun s hs ↦ ?_⟩
  obtain ⟨hs₀, hs⟩ := max_le_iff.mp hs
  refine le_trans ?_ (h s hs₀)
  have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < b * a ^ 2)).mp hs) hs₀
  have he : (a * s) ^ 2 / 2 ≤ exp (a * s) := by
    linarith [quadratic_le_exp_of_nonneg (mul_nonneg ha.le hs₀), mul_nonneg ha.le hs₀]
  exact le_trans (by linarith only [ht]) (mul_le_mul_of_nonneg_left he hb.le)

end SineStrip
