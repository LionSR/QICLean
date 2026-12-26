/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.MTP2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Threshold observations of a log-supermodular mass

A binary lattice homomorphism cuts a lattice into two sublattices. Conditional
on either value, the original inequalities still hold. Holley's inequality
orders the two conditional laws. The law of total covariance therefore
bounds the mean conditional covariance by its unconditional value.
-/

@[expose] public section

open Finset

noncomputable section

namespace ProbabilityTheory

variable {α : Type*} [Fintype α] [DistribLattice α]

/-- The probability of a binary observation. -/
def bitMass (p : α → ℝ) (t : LatticeHom α Bool) (b : Bool) : ℝ :=
  ∑ x, if t x = b then p x else 0

/-- The normalized restriction to a bit value. A zero denominator gives
the zero function and will never be used as a probability. -/
def bitLaw (p : α → ℝ) (t : LatticeHom α Bool) (b : Bool) (x : α) : ℝ :=
  (if t x = b then p x else 0) / bitMass p t b

/-- Covariance of a binary observation and a real statistic. -/
def bitCov (p : α → ℝ) (t : LatticeHom α Bool) (r : α → ℝ) : ℝ :=
  (∑ x, if t x then p x * r x else 0) - bitMass p t true * ∑ x, p x * r x

variable {p : α → ℝ} {t : LatticeHom α Bool} {b : Bool}

theorem bitMass_nonneg (hp : 0 ≤ p) (t : LatticeHom α Bool) (b : Bool) :
    0 ≤ bitMass p t b :=
  sum_nonneg fun x _ ↦ by split <;> [exact hp x; exact le_rfl]

theorem bitMass_add (hp : ∑ x, p x = 1) (t : LatticeHom α Bool) :
    bitMass p t false + bitMass p t true = 1 := by
  rw [bitMass, bitMass, ← sum_add_distrib, ← hp]
  exact sum_congr rfl fun x _ ↦ by cases t x <;> simp

theorem bitMass_pos_of_pos (hp : 0 ≤ p) (t : LatticeHom α Bool) {x : α} (hx : 0 < p x) :
    0 < bitMass p t (t x) := by
  refine lt_of_lt_of_le hx ?_
  simpa only [ite_true, bitMass] using single_le_sum (f := fun z ↦ if t z = t x then p z else 0)
    (fun z _ ↦ by split <;> [exact hp z; exact le_rfl]) (mem_univ x)

theorem bitLaw_sum (hb : 0 < bitMass p t b) : ∑ x, bitLaw p t b x = 1 := by
  simp only [bitLaw, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hb.ne'

theorem bitLaw_pos_imp (hp : 0 ≤ p) {x : α} (hx : 0 < bitLaw p t b x) :
    0 < p x ∧ t x = b := by
  rw [bitLaw, div_eq_mul_inv] at hx
  have H := pos_of_mul_pos_left hx (inv_nonneg.mpr (bitMass_nonneg hp t b))
  split at H
  · exact ⟨H, by assumption⟩
  · exact (lt_irrefl _ H).elim

/-- The cross inequality holds for either equal or increasing observations. -/
theorem IsMTP2.bitLaw_holley (hp : IsMTP2 p) (t : LatticeHom α Bool) {b c : Bool}
    (hbc : b ≤ c) (x y : α) :
    bitLaw p t b x * bitLaw p t c y ≤ bitLaw p t b (x ⊓ y) * bitLaw p t c (x ⊔ y) := by
  unfold bitLaw
  rw [div_mul_div_comm, div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (bitMass_nonneg hp.1 _ _)
    (bitMass_nonneg hp.1 _ _))
  have aux (z : α) (d : Bool) : 0 ≤ if t z = d then p z else 0 := by
    split <;> [exact hp.1 z; exact le_rfl]
  by_cases hx : t x = b
  · by_cases hy : t y = c
    · simp only [map_inf, map_sup, hx, hy, inf_eq_left.mpr hbc, sup_eq_right.mpr hbc,
        ite_true]
      exact hp.2 x y
    · rw [ite_eq_right hy, mul_zero]
      exact mul_nonneg (aux _ _) (aux _ _)
  · rw [ite_eq_right hx, zero_mul]
    exact mul_nonneg (aux _ _) (aux _ _)

theorem IsMTP2.bitLaw (hp : IsMTP2 p) (t : LatticeHom α Bool) (b : Bool) :
    IsMTP2 (ProbabilityTheory.bitLaw p t b) := by
  refine ⟨fun x ↦ div_nonneg ?_ (bitMass_nonneg hp.1 t b), hp.bitLaw_holley t le_rfl⟩
  split <;> [exact hp.1 x; exact le_rfl]

theorem bitMass_mul_bitLaw (hb : 0 < bitMass p t b) (x : α) :
    bitMass p t b * bitLaw p t b x = if t x = b then p x else 0 :=
  mul_div_cancel₀ _ hb.ne'

theorem bitLaw_mix (ha : 0 < bitMass p t false) (hb : 0 < bitMass p t true) (x : α) :
    bitMass p t false * bitLaw p t false x + bitMass p t true * bitLaw p t true x = p x := by
  rw [bitMass_mul_bitLaw ha, bitMass_mul_bitLaw hb]
  cases t x <;> simp

theorem bitLaw_mean (ha : 0 < bitMass p t false) (hb : 0 < bitMass p t true) (r : α → ℝ) :
    bitMass p t false * (∑ x, bitLaw p t false x * r x) +
      bitMass p t true * (∑ x, bitLaw p t true x * r x) = ∑ x, p x * r x := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ ↦ by rw [← mul_assoc, ← mul_assoc, ← add_mul, bitLaw_mix ha hb]

theorem bitCov_eq (hp₁ : ∑ x, p x = 1) (ha : 0 < bitMass p t false)
    (hb : 0 < bitMass p t true) (r : α → ℝ) :
    bitCov p t r = bitMass p t false * bitMass p t true *
      ((∑ x, bitLaw p t true x * r x) - ∑ x, bitLaw p t false x * r x) := by
  have he : bitMass p t true * (∑ x, bitLaw p t true x * r x) =
      ∑ x, if t x then p x * r x else 0 := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ ↦ by rw [← mul_assoc, bitMass_mul_bitLaw hb, ite_mul, zero_mul]
  rw [bitCov, ← he, ← bitLaw_mean ha hb, show bitMass p t false =
    1 - bitMass p t true from eq_sub_of_add_eq (bitMass_add hp₁ t)]
  ring

theorem bitCov_nonneg (hp : IsMTP2 p) (hp₁ : ∑ x, p x = 1)
    (t : LatticeHom α Bool) (r : α → ℝ)
    (hr : ∀ x y, 0 < p x → 0 < p y → x ≤ y → r x ≤ r y) :
    0 ≤ bitCov p t r := by
  rcases (bitMass_nonneg hp.1 t false).eq_or_lt with ha | ha
  · have hb : bitMass p t true = 1 := by linarith [bitMass_add hp₁ t]
    rw [bitCov, hb, one_mul, sub_nonneg]
    refine sum_le_sum fun x _ ↦ ?_
    split
    · exact le_rfl
    · next hx =>
      rcases (hp.1 x).eq_or_lt with he | he
      · simp [← he]
      · have H := bitMass_pos_of_pos hp.1 t he
        rw [Bool.eq_false_iff.mpr hx, ← ha] at H
        exact (lt_irrefl _ H).elim
  rcases (bitMass_nonneg hp.1 t true).eq_or_lt with hb | hb
  · rw [bitCov, ← hb, zero_mul, sub_zero]
    refine sum_nonneg fun x _ ↦ ?_
    split
    · next hx =>
      rcases (hp.1 x).eq_or_lt with he | he
      · simp [← he]
      · have H := bitMass_pos_of_pos hp.1 t he
        rw [hx, ← hb] at H
        exact (lt_irrefl _ H).elim
    · exact le_rfl
  rw [bitCov_eq hp₁ ha hb]
  exact mul_nonneg (mul_nonneg ha.le hb.le) (sub_nonneg.mpr
    (sum_mul_le_sum_mul_of_holley (hp.bitLaw t false).1 (hp.bitLaw t true).1
      (bitLaw_sum ha) (bitLaw_sum hb) (hp.bitLaw_holley t (by decide : false ≤ true)) r r
      fun x y hx hy ↦ hr _ _ (bitLaw_pos_imp hp.1 hx).1 (bitLaw_pos_imp hp.1 hy).1))


private theorem mean_mono_of_bitLaw (hp : IsMTP2 p) (ha : 0 < bitMass p t false)
    (hb : 0 < bitMass p t true) (r : α → ℝ)
    (hr : ∀ x y, 0 < p x → 0 < p y → x ≤ y → r x ≤ r y) :
    (∑ x, bitLaw p t false x * r x) ≤ ∑ x, bitLaw p t true x * r x :=
  sum_mul_le_sum_mul_of_holley (hp.bitLaw t false).1 (hp.bitLaw t true).1
    (bitLaw_sum ha) (bitLaw_sum hb) (hp.bitLaw_holley t (by decide : false ≤ true)) r r
    fun x y hx hy ↦ hr _ _ (bitLaw_pos_imp hp.1 hx).1 (bitLaw_pos_imp hp.1 hy).1

private theorem bitMass_mix (ha : 0 < bitMass p t false) (hb : 0 < bitMass p t true)
    (s : LatticeHom α Bool) :
    bitMass p t false * bitMass (bitLaw p t false) s true +
      bitMass p t true * bitMass (bitLaw p t true) s true = bitMass p s true := by
  simpa [bitMass] using bitLaw_mean ha hb (fun x ↦ if s x then 1 else 0)

private theorem bitCov_mix_aux {a b x y u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1)
    (hxy : x ≤ y) (huv : u ≤ v) :
    (a * x + b * y) * (a * u + b * v) ≤ a * (x * u) + b * (y * v) := by
  have H := mul_nonneg (mul_nonneg ha hb) (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr huv))
  linear_combination H + (a * x * u + b * y * v) * h

/-- For an increasing statistic, splitting on another binary observation
can only decrease the covariance on average. -/
theorem bitCov_mix_le (hp : IsMTP2 p) (hp₁ : ∑ x, p x = 1) (ha : 0 < bitMass p t false)
    (hb : 0 < bitMass p t true) (s : LatticeHom α Bool) (r : α → ℝ)
    (hr : ∀ x y, 0 < p x → 0 < p y → x ≤ y → r x ≤ r y) :
    bitMass p t false * bitCov (bitLaw p t false) s r +
      bitMass p t true * bitCov (bitLaw p t true) s r ≤ bitCov p s r := by
  have hs : bitMass (bitLaw p t false) s true ≤ bitMass (bitLaw p t true) s true := by
    have H := mean_mono_of_bitLaw hp ha hb (fun x ↦ if s x then 1 else 0) (by
      intro x y _ _ hxy
      have h : s x ≤ s y := by rw [← sup_eq_right, ← map_sup, sup_eq_right.mpr hxy]
      split
      · next hx =>
        rw [hx] at h
        have hy : s y = true := top_unique h
        rw [ite_eq_left hy]
      · split <;> norm_num)
    simpa [bitMass] using H
  have H := bitCov_mix_aux ha.le hb.le (bitMass_add hp₁ t) hs
    (mean_mono_of_bitLaw hp ha hb r hr)
  rw [bitMass_mix ha hb, bitLaw_mean ha hb] at H
  have he := bitLaw_mean ha hb (fun x ↦ if s x then r x else 0)
  simp only [mul_ite, mul_zero] at he
  unfold bitCov
  linarith

end ProbabilityTheory
