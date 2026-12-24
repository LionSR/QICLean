/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite piecewise-linear representations of convex and concave functions on `[0, ∞)`

This module provides four elementary real-analysis results on `[0, ∞)` used in the proof of
Wolf Theorem 8.2(4) (Bourin--Uchiyama and Kosem inequalities for unitarily invariant norms):

* `ConvexOn.monotoneOn_of_nonneg_zero`: a nonnegative convex function on `[0, ∞)` vanishing at `0`
  is monotone on `[0, ∞)`.
* `ConcaveOn.monotoneOn_of_nonneg`: a nonnegative concave function on `[0, ∞)` is monotone on
  `[0, ∞)`.
* `ConvexOn.exists_hinge_representation`: on any finite subset `S ⊆ [0, ∞)`, a nonnegative convex
  function `f` with `f 0 = 0` coincides with a finite nonnegative linear combination of hinges
  `x ↦ max (x - t) 0` (`t ≥ 0`).
* `ConcaveOn.exists_cap_representation`: on any finite subset `S ⊆ [0, ∞)`, a nonnegative concave
  function `f` coincides with `f 0` plus a finite nonnegative linear combination of caps
  `x ↦ min x t` (`t ≥ 0`).
-/

@[expose] public section

open Finset
open scoped BigOperators

/-- A nonnegative convex function on `[0, ∞)` vanishing at `0` is monotone on `[0, ∞)`. -/
theorem ConvexOn.monotoneOn_of_nonneg_zero {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) f) (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf0 : f 0 = 0) :
    MonotoneOn f (Set.Ici 0) := by
  intro x hx y hy hxy
  by_cases hy0 : y = 0
  · subst hy0
    have hx0 : x = 0 := le_antisymm hxy hx
    rw [hx0]
  · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    have h1 := hf_conv.2 (Set.mem_Ici.mpr le_rfl) hy
      (sub_nonneg.mpr ((div_le_one hy_pos).mpr hxy)) (div_nonneg hx hy_pos.le) (by ring)
    have hcomb : (1 - x / y) • (0 : ℝ) + (x / y) • y = x := by
      simp only [smul_eq_mul, mul_zero, zero_add]; field_simp
    rw [hcomb, smul_eq_mul, smul_eq_mul, hf0, mul_zero, zero_add] at h1
    exact h1.trans (mul_le_of_le_one_left (hf_nn y hy) ((div_le_one hy_pos).mpr hxy))

/-- A nonnegative concave function on `[0, ∞)` is monotone on `[0, ∞)`. -/
theorem ConcaveOn.monotoneOn_of_nonneg {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf_nn : ∀ x ≥ 0, 0 ≤ f x) :
    MonotoneOn f (Set.Ici 0) := by
  intro x hx y hy hxy
  by_contra hlt
  push Not at hlt
  have hxy_lt : x < y := lt_of_le_of_ne hxy fun h ↦ by subst h; exact lt_irrefl _ hlt
  have hdiff_pos : 0 < f x - f y := sub_pos.mpr hlt
  -- Choose `z > y` large enough that concavity forces `f z < 0`.
  set t : ℝ := (f x + 1) / (f x - f y)
  have ht_pos : 0 < t := div_pos (by linarith [hf_nn x hx]) hdiff_pos
  set z : ℝ := x + (1 + t) * (y - x)
  have hz_gt : y < z := by nlinarith only [hxy_lt, ht_pos]
  have hz_nn : 0 ≤ z := le_trans hy hz_gt.le
  set a : ℝ := (z - y) / (z - x)
  set b : ℝ := (y - x) / (z - x)
  have hzx_pos : 0 < z - x := by linarith
  have ha_nn : 0 ≤ a := div_nonneg (by linarith) hzx_pos.le
  have hb_nn : 0 ≤ b := div_nonneg (by linarith) hzx_pos.le
  have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
  have hcomb : a • x + b • z = y := by
    simp only [smul_eq_mul, a, b]; field_simp; ring
  have hconc := hf_conc.2 hx hz_nn ha_nn hb_nn hab
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
  have hneg : b * f z < 0 := by
    have h3 : (z - y) * (f x - f y) = (y - x) * (f x + 1) := by
      have : z - y = t * (y - x) := by simp only [z]; ring
      rw [this, mul_right_comm]
      have ht' : t * (f x - f y) = f x + 1 := div_mul_cancel₀ _ hdiff_pos.ne'
      rw [ht']
      ring
    have h4 : f y - a * f x < 0 := by
      rw [show f y - a * f x = ((z - x) * f y - (z - y) * f x) / (z - x) by
        simp only [a]; field_simp]
      apply div_neg_of_neg_of_pos _ hzx_pos
      have : (z - x) * f y - (z - y) * f x = (y - x) * f y - (z - y) * (f x - f y) := by ring
      rw [this, h3]
      nlinarith only [hlt, hxy_lt]
    linarith
  have hnn : 0 ≤ b * f z := mul_nonneg hb_nn (hf_nn z hz_nn)
  linarith

/-- On finitely many points of `[0, ∞)` with least element `a`, a convex function is an affine
function plus a nonnegative combination of hinges placed at the other points. Its first slope is
nonnegative when `f` is monotone, and its last slope is nonpositive when `f` is antitone. -/
private theorem ConvexOn.exists_affine_add_hinges {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (S : Finset ℝ) : ∀ a : ℝ, 0 ≤ a → (∀ x ∈ S, a < x) →
    ∃ (α : ℝ) (c : ℝ → ℝ), (∀ t, 0 ≤ c t) ∧
      (∀ y, 0 ≤ y → y < a → (f a - f y) / (a - y) ≤ α) ∧
      (MonotoneOn f (Set.Ici 0) → 0 ≤ α) ∧
      (AntitoneOn f (Set.Ici 0) → α + ∑ t ∈ S, c t ≤ 0) ∧
      ∀ x ∈ insert a S, f x = f a + α * (x - a) + ∑ t ∈ S, c t * max (x - t) 0 := by
  induction S using Finset.induction_on_min with
  | empty =>
    intro a ha _
    have ha1 : (0 : ℝ) ≤ a + 1 := by positivity
    refine ⟨f (a + 1) - f a, 0, fun _ ↦ le_rfl, fun y hy hya ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_, ?_⟩
    · simpa using hf.slope_mono_adjacent hy ha1 hya (lt_add_one a)
    · exact sub_nonneg.mpr (hm ha ha1 (lt_add_one a).le)
    · simpa using hm ha ha1 (lt_add_one a).le
    · simp
  | insert b S hb ih =>
    intro a ha hlt
    have hab : a < b := hlt b (Finset.mem_insert_self b S)
    have hbS : b ∉ S := fun h ↦ (hb b h).false
    obtain ⟨α, c, hc, hslope, -, hanti, hrep⟩ := ih b (ha.trans hab.le) hb
    set α' := (f b - f a) / (b - a)
    have hα' : α' * (b - a) = f b - f a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
    have hsum (g : ℝ → ℝ) : ∑ t ∈ insert b S, Function.update c b (α - α') t * g t =
        (α - α') * g b + ∑ t ∈ S, c t * g t := by
      rw [Finset.sum_insert hbS, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun t ht ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem ht hbS)]
    refine ⟨α', Function.update c b (α - α'), fun t ↦ ?_, fun y hy hya ↦ ?_, fun hm ↦ ?_,
      fun hm ↦ ?_, fun x hx ↦ ?_⟩
    · obtain rfl | ht := eq_or_ne t b
      · simpa using hslope a ha hab
      · simpa [ht] using hc t
    · exact hf.slope_mono_adjacent hy (ha.trans hab.le) hya hab
    · exact div_nonneg (sub_nonneg.mpr (hm ha (ha.trans hab.le) hab.le)) (sub_pos.mpr hab).le
    · have := hsum 1
      simp only [Pi.one_apply, mul_one] at this
      linarith [hanti hm]
    · rw [hsum fun t ↦ max (x - t) 0]
      obtain rfl | hxS := Finset.mem_insert.mp hx
      · rw [max_eq_right (by linarith), Finset.sum_eq_zero fun t ht ↦ by
          rw [max_eq_right (by linarith [hb t ht]), mul_zero]]
        ring
      · have hbx : b ≤ x := (Finset.mem_insert.mp hxS).elim (fun h ↦ h.ge) fun h ↦ (hb x h).le
        rw [hrep x hxS, max_eq_left (sub_nonneg.mpr hbx)]
        linear_combination -hα'

/-- On any finite subset `S ⊆ [0, ∞)`, a nonnegative convex function `f` with `f 0 = 0` equals a
finite nonnegative linear combination of hinge functions `x ↦ max (x - t) 0` (`t ≥ 0`). -/
theorem ConvexOn.exists_hinge_representation {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) f) (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf0 : f 0 = 0)
    (S : Finset ℝ) (hS : ∀ x ∈ S, 0 ≤ x) :
    ∃ (m : ℕ) (c t : Fin m → ℝ),
      (∀ r, 0 ≤ c r) ∧ (∀ r, 0 ≤ t r) ∧
      ∀ x ∈ S, f x = ∑ r : Fin m, c r * max (x - t r) 0 := by
  have hpos (x) (hx : x ∈ S.erase 0) : 0 < x :=
    (hS x (Finset.mem_of_mem_erase hx)).lt_of_ne (Finset.ne_of_mem_erase hx).symm
  obtain ⟨α, c, hc, -, hα, -, hrep⟩ :=
    hf_conv.exists_affine_add_hinges (S.erase 0) 0 le_rfl hpos
  let e := (S.erase 0).equivFin.symm
  refine ⟨_, Fin.cons α fun r ↦ c (e r), Fin.cons 0 fun r ↦ e r,
    Fin.cases (hα (hf_conv.monotoneOn_of_nonneg_zero hf_nn hf0)) fun _ ↦ hc _,
    Fin.cases le_rfl fun r ↦ (hpos _ (e r).property).le, fun x hx ↦ ?_⟩
  rw [hrep x (by by_cases h : x = 0 <;> simp [h, hx]), Fin.sum_univ_succ, hf0]
  simp only [Fin.cons_zero, Fin.cons_succ, sub_zero, zero_add, max_eq_left (hS x hx)]
  rw [e.sum_comp fun t : S.erase 0 ↦ c t * max (x - t) 0,
    Finset.sum_coe_sort (S.erase 0) fun t ↦ c t * max (x - t) 0]

/-- On any finite subset `S ⊆ [0, ∞)`, a nonnegative concave function `f` equals `f 0` plus a
finite nonnegative linear combination of cap functions `x ↦ min x t` (`t ≥ 0`). -/
theorem ConcaveOn.exists_cap_representation {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf_nn : ∀ x ≥ 0, 0 ≤ f x)
    (S : Finset ℝ) (hS : ∀ x ∈ S, 0 ≤ x) :
    ∃ (m : ℕ) (c t : Fin m → ℝ),
      (∀ r, 0 ≤ c r) ∧ (∀ r, 0 ≤ t r) ∧
      ∀ x ∈ S, f x = f 0 + ∑ r : Fin m, c r * min x (t r) := by
  have hpos (x) (hx : x ∈ S.erase 0) : 0 < x :=
    (hS x (Finset.mem_of_mem_erase hx)).lt_of_ne (Finset.ne_of_mem_erase hx).symm
  obtain ⟨α, c, hc, -, -, hα, hrep⟩ :=
    hf_conc.neg.exists_affine_add_hinges (S.erase 0) 0 le_rfl hpos
  let e := (S.erase 0).equivFin.symm
  refine ⟨_, Fin.cons (-(α + ∑ t ∈ S.erase 0, c t)) fun r ↦ c (e r),
    Fin.cons (∑ s ∈ S, s) fun r ↦ e r,
    Fin.cases (neg_nonneg.mpr (hα (hf_conc.monotoneOn_of_nonneg hf_nn).neg)) fun _ ↦ hc _,
    Fin.cases (Finset.sum_nonneg hS) fun r ↦ (hpos _ (e r).property).le, fun x hx ↦ ?_⟩
  have h := hrep x (by by_cases h : x = 0 <;> simp [h, hx])
  have hsplit : ∑ t ∈ S.erase 0, c t * max (x - t) 0 =
      (∑ t ∈ S.erase 0, c t) * x - ∑ t ∈ S.erase 0, c t * min x t := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rcases le_total x t with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]; ring
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [min_eq_left (show x ≤ ∑ s ∈ S, s from Finset.single_le_sum (f := id) hS hx),
    e.sum_comp fun t : S.erase 0 ↦ c t * min x t,
    Finset.sum_coe_sort (S.erase 0) fun t ↦ c t * min x t]
  rw [hsplit] at h
  simp only [Pi.neg_apply] at h
  linarith
