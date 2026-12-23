/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous one-parameter semigroups in a Banach algebra

A norm-continuous semigroup `S t`, `t ≥ 0`, in a real Banach algebra is `S t = exp (t • a)`. The
integral `P ε = ∫ t in 0..ε, S t` is invertible for small `ε > 0`, and the semigroup law gives
`S h * P ε = P (h + ε) - P h`. Hence `S` is differentiable with `S' = S * a` for
`a = (S ε - 1) * (P ε)⁻¹`, and `S t * exp (-t • a)` is constant.

## Main results

* `exists_pos_forall_lt_intervalIntegral_isUnit_of_continuous_zero_eq_one`: the integrals of a
  continuous function with value `1` at `0` over short intervals `0..ε` are invertible.
* `exists_eq_exp_smul_of_continuous_semigroup`: a norm-continuous semigroup is an exponential.

This is the argument of Wolf Proposition 7.1 (*Quantum Channels & Operations: Guided Tour*).
-/

@[expose] public section

open NormedSpace MeasureTheory Set
open scoped Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- A continuous function into a Banach algebra that equals one at zero has invertible integrals
over all short intervals `0..ε`.

Indeed, the normalized integrals `ε⁻¹ • ∫ t in 0..ε, S t` converge to `S 0 = 1` as `ε ↓ 0`, and the
group of units is open. -/
theorem exists_pos_forall_lt_intervalIntegral_isUnit_of_continuous_zero_eq_one
    (S : ℝ → A) (hS_zero : S 0 = 1) (hS_cont : Continuous S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → IsUnit (∫ t in (0 : ℝ)..ε, S t) := by
  have hderiv : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, S s) 1 0 :=
    hS_zero ▸ hS_cont.integral_hasStrictDerivAt 0 0 |>.hasDerivAt
  have hunit := hderiv.tendsto_slope_zero_right.eventually (Units.isOpen.mem_nhds isUnit_one)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hunit
  refine ⟨δ, hδ, fun ε hε hεδ ↦ ?_⟩
  have h := hball ⟨by simpa [abs_of_pos hε] using hεδ, hε⟩
  simp only [mem_ofPred_eq, zero_add, intervalIntegral.integral_same, sub_zero] at h
  exact (isUnit_smul_iff (Units.mk0 ε⁻¹ (inv_ne_zero hε.ne')) _).1 h

/-- A continuous function into a Banach algebra that equals one at zero has an invertible integral
over some interval `0..ε`, `ε > 0`. -/
theorem exists_pos_intervalIntegral_isUnit_of_continuous_zero_eq_one
    (S : ℝ → A) (hS_zero : S 0 = 1) (hS_cont : Continuous S) :
    ∃ ε : ℝ, 0 < ε ∧ IsUnit (∫ t in (0 : ℝ)..ε, S t) := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_pos_forall_lt_intervalIntegral_isUnit_of_continuous_zero_eq_one S hS_zero hS_cont
  exact ⟨δ / 2, half_pos hδ, h _ (half_pos hδ) (half_lt_self hδ)⟩

/-- Every norm-continuous one-parameter semigroup in a real Banach algebra is `t ↦ exp (t • a)`. -/
theorem exists_eq_exp_smul_of_continuous_semigroup
    (S : ℝ → A) (hS_zero : S 0 = 1)
    (hS_add : ∀ t s, 0 ≤ t → 0 ≤ s → S (t + s) = S t * S s) (hS_cont : Continuous S) :
    ∃ a : A, ∀ t, 0 ≤ t → S t = exp (t • a) := by
  obtain ⟨ε, hε, u, hu⟩ :=
    exists_pos_intervalIntegral_isUnit_of_continuous_zero_eq_one S hS_zero hS_cont
  let P : ℝ → A := fun t ↦ ∫ s in (0 : ℝ)..t, S s
  have hint (a b : ℝ) : IntervalIntegrable S volume a b := hS_cont.intervalIntegrable a b
  have hP (t : ℝ) : HasDerivAt P (S t) t := (hS_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  let a : A := (S ε - 1) * ↑u⁻¹
  -- `S h = (P (h + ε) - P h) * (P ε)⁻¹` for `h ≥ 0`.
  have hS (h : ℝ) (hh : 0 ≤ h) : S h = (P (h + ε) - P h) * ↑u⁻¹ := by
    rw [Units.eq_mul_inv_iff_mul_eq, hu, intervalIntegral.integral_interval_sub_left
      (hint _ _) (hint _ _)]
    calc S h * ∫ t in (0 : ℝ)..ε, S t = ∫ t in (0 : ℝ)..ε, S h * S t :=
          ((ContinuousLinearMap.mul ℝ A (S h)).intervalIntegral_comp_comm (hint _ _)).symm
      _ = ∫ t in (0 : ℝ)..ε, S (h + t) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le hε.le] at ht
          exact (hS_add h t hh ht.1).symm
      _ = ∫ t in h..h + ε, S t := by
          rw [intervalIntegral.integral_comp_add_left (fun t ↦ S t), add_zero]
  have hderiv (h : ℝ) (hh : 0 ≤ h) : HasDerivWithinAt S (S h * a) (Ici h) h := by
    have hQ := ((HasDerivAt.comp_add_const h ε (hP (h + ε))).sub (hP h)).mul_const (↑u⁻¹ : A)
    refine (hQ.hasDerivWithinAt.congr (fun x hx ↦ hS x (hh.trans hx)) (hS h hh)).congr_deriv ?_
    rw [hS_add h ε hh hε.le, ← mul_sub_one, mul_assoc]
  refine ⟨a, fun t ht ↦ ?_⟩
  -- `S h * exp (-h • a)` has right derivative zero.
  have hexp (h : ℝ) : HasDerivAt (fun x : ℝ ↦ exp (x • (-a))) (-a * exp (h • (-a))) h :=
    hasDerivAt_exp_smul_const' (-a) h
  have hconst := constant_of_has_deriv_right_zero (f := fun x ↦ S x * exp (x • (-a)))
    (a := 0) (b := t)
    (hS_cont.mul (continuous_iff_continuousAt.2 fun x ↦ (hexp x).continuousAt)).continuousOn
    (fun x hx ↦ ((hderiv x hx.1).mul (hexp x).hasDerivWithinAt).congr_deriv (by noncomm_ring))
    t (right_mem_Icc.2 ht)
  simp only [hS_zero, zero_smul, smul_neg, neg_zero, exp_zero, mul_one] at hconst
  have hinv : exp (-(t • a)) * exp (t • a) = 1 := by
    let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
    rw [← exp_add_of_commute (Commute.neg_left (Commute.refl _)), neg_add_cancel, exp_zero]
  calc S t = S t * exp (-(t • a)) * exp (t • a) := by rw [mul_assoc, hinv, mul_one]
    _ = exp (t • a) := by rw [hconst, one_mul]
