/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.ChordTangent
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Exact response with both a strength and a range moment

For a nonnegative budget of total mass at most one and moment of order
`ν` at most `y^ν`, the maximum mean squared half-chord is a power up to the
tangency point, the lattice sine from there to the half turn, then one.
A single atom of possibly reduced mass attains the bound.
-/

@[expose] public section

open Set

namespace Real

variable {ν x y : ℝ}

/-- Joint moment envelope in the half-angle variable. -/
noncomputable def chordEnvelope (ν y : ℝ) : ℝ :=
  if y ≤ chordAngle ν then chordConstant ν * y ^ ν else arcRadius (2 * y) ^ 2

theorem chordEnvelope_two (hy : 0 ≤ y) : chordEnvelope 2 y = arcRadius (2 * y) ^ 2 := by
  rcases hy.eq_or_lt with e | e
  · simp [← e, chordEnvelope, arcRadius, min_eq_left (by positivity : (0 : ℝ) ≤ π / 2)]
  simp [chordEnvelope, e.not_ge]

theorem chordEnvelope_at_angle (hν : ν ∈ Icc 0 2) :
    chordEnvelope ν (chordAngle ν) = sin (chordAngle ν) ^ 2 := by
  rw [chordEnvelope, ite_eq_left le_rfl, chordConstant_mul_eq hν]

private theorem supporting_power (hx : 0 ≤ x) (hy : 0 < y) {a : ℝ} (ha : 0 ≤ a)
    (haν : a ≤ ν) (hν : 0 < ν) :
    x ^ a ≤ y ^ a * (1 - a / ν + a / ν / y ^ ν * x ^ ν) := by
  have ht := rpow_one_add_le_one_add_mul_self
    (s := (x / y) ^ ν - 1) (by linarith [rpow_nonneg (div_nonneg hx hy.le) ν])
    (div_nonneg ha hν.le) ((div_le_one hν).mpr haν)
  rw [add_sub_cancel, ← Real.rpow_mul (by positivity), mul_div_cancel₀ a hν.ne',
    Real.div_rpow hx hy.le, Real.div_rpow hx hy.le, div_le_iff₀ (by positivity)] at ht
  exact ht.trans_eq (by ring)

/-- A supporting line in the moment variable with nonnegative
intercept and slope, including tangency at the transition points. -/
theorem exists_chord_support (hν : ν ∈ Ioc 0 2) (hy : 0 ≤ y) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A + B * y ^ ν = chordEnvelope ν y ∧
      ∀ x : ℝ, 0 ≤ x → arcRadius (2 * x) ^ 2 ≤ A + B * x ^ ν := by
  have hν' := Ioc_subset_Icc_self hν
  unfold chordEnvelope
  split
  · refine ⟨0, chordConstant ν, le_rfl, (chordConstant_pos hν').le,
      zero_add _, fun x hx ↦ ?_⟩
    simpa using arcRadius_sq_le_chordConstant (mul_nonneg zero_le_two hx) hν'
  next ht =>
    by_cases hπ : π / 2 ≤ y
    · refine ⟨1, 0, zero_le_one, le_rfl, ?_, fun x hx ↦ ?_⟩
      · simp [arcRadius, min_eq_right hπ]
      · rw [zero_mul, add_zero]
        exact pow_le_one₀ (arcRadius_nonneg (by positivity)) (arcRadius_le_one _)
    have hy' : y ∈ Icc 0 (π / 2) := ⟨hy, le_of_not_ge hπ⟩
    have ha := chordSlope_mem hy'
    have haν : chordSlope y ≤ ν := by
      obtain ⟨hs, he⟩ := chordAngle_spec hν'
      exact (chordSlope_strictAntiOn.antitoneOn hs hy' (le_of_not_ge ht)).trans_eq he
    have he : chordAngle (chordSlope y) = y := chordAngle_eq hy' rfl
    have h₀ := (chordAngle_spec hν').1.1.trans_lt (lt_of_not_ge ht)
    let a := chordSlope y
    have h₁ : chordConstant a * y ^ a = sin y ^ 2 := by
      simpa only [he] using chordConstant_mul_eq ha
    have h₂ : a / ν ≤ 1 := (div_le_one hν.1).mpr haν
    have h₃ : 0 ≤ a / ν := div_nonneg ha.1 hν.1.le
    refine ⟨sin y ^ 2 * (1 - a / ν), sin y ^ 2 * (a / ν / y ^ ν),
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h₂), by positivity, ?_, fun x hx ↦ ?_⟩
    · rw [arcRadius, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), min_eq_left hy'.2,
        mul_assoc (sin y ^ 2) (a / ν / y ^ ν), div_mul_cancel₀ _ (by positivity)]
      ring
    have hb := arcRadius_sq_le_chordConstant (mul_nonneg zero_le_two hx) ha
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at hb
    refine hb.trans ((mul_le_mul_of_nonneg_left (supporting_power hx h₀ ha.1 haν hν.1)
      (chordConstant_pos ha).le).trans_eq ?_)
    rw [← mul_assoc, h₁]
    ring

/-- **Two-moment inequality**, for any finite list of half angles.
The mass and the higher moment are only required to be upper bounds. -/
theorem sum_chord_le_envelope {ι : Type*} {s : Finset ι} {w u : ι → ℝ} {J : ℝ}
    (hν : ν ∈ Ioc 0 2) (hy : 0 ≤ y)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, 0 ≤ u i)
    (h₀ : ∑ i ∈ s, w i ≤ J) (h₁ : ∑ i ∈ s, w i * u i ^ ν ≤ J * y ^ ν) :
    ∑ i ∈ s, w i * arcRadius (2 * u i) ^ 2 ≤ J * chordEnvelope ν y := by
  obtain ⟨A, B, ha, hb, he, hf⟩ := exists_chord_support hν hy
  refine (Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (hf _ (hu i hi)) (hw i hi)).trans ?_
  simp only [mul_add, mul_left_comm (w _) B, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_right h₀ ha)
    (mul_le_mul_of_nonneg_left h₁ hb)).trans_eq ?_
  rw [← he]; ring

/-- **Exact extremizer.** One angle and one positive weight are enough
to saturate both-budget optimization. -/
theorem exists_chord_extremizer (hν : ν ∈ Ioc 0 2) (hy : 0 ≤ y) :
    ∃ x w : ℝ, x ∈ Icc 0 (π / 2) ∧ w ∈ Ioc 0 1 ∧ w * x ^ ν ≤ y ^ ν ∧
      w * sin x ^ 2 = chordEnvelope ν y := by
  have hν' := Ioc_subset_Icc_self hν
  have hn := hν.1
  rcases hy.eq_or_lt with h | h
  · refine ⟨0, 1, ⟨le_rfl, by positivity⟩, ⟨one_pos, le_rfl⟩, ?_, ?_⟩ <;>
      simp [← h, chordEnvelope, (chordAngle_spec hν').1.1, Real.zero_rpow hn.ne']
  unfold chordEnvelope
  split
  next hs =>
    have hp := h.trans_le hs
    obtain ⟨ht, -⟩ := chordAngle_spec hν'
    refine ⟨chordAngle ν, y ^ ν / chordAngle ν ^ ν, ht, ⟨by positivity,
      (div_le_one (by positivity)).mpr (rpow_le_rpow hy hs hn.le)⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (by positivity)]
    rw [← chordConstant_mul_eq hν']
    field_simp
  refine ⟨min y (π / 2), 1, ⟨le_min hy (by positivity), min_le_right _ _⟩, ⟨one_pos, le_rfl⟩,
    ?_, by simp [arcRadius]⟩
  rw [one_mul]
  exact rpow_le_rpow (by positivity) (min_le_left _ _) hn.le

/-- The joint envelope improves the separate power and unit caps. -/
theorem chordEnvelope_le (hν : ν ∈ Ioc 0 2) (hy : 0 ≤ y) :
    chordEnvelope ν y ≤ min (chordConstant ν * y ^ ν) 1 := by
  obtain ⟨x, w, hx, hw, hm, he⟩ := exists_chord_extremizer hν hy
  have hν' := Ioc_subset_Icc_self hν
  have hs := arcRadius_sq_le_chordConstant (mul_nonneg zero_le_two hx.1) hν'
  rw [arcRadius, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), min_eq_left hx.2] at hs
  rw [← he]
  refine le_min ((mul_le_mul_of_nonneg_left hs hw.1.le).trans ?_)
    ((mul_le_of_le_one_left (sq_nonneg _) hw.2).trans (pow_le_one₀
      (sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans (by linarith [pi_pos]))) (sin_le_one _)))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hm (chordConstant_pos hν').le

end Real
