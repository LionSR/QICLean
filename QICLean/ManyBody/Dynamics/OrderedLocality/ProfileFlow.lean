/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.OrderedLocality.Supremum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted sums of paths from the cut

Measure the separation of two regions by an integer function which
changes by at most one within any active interaction. This is sufficient
on any finite hypergraph. Weight the recursion at `x` by `E ^ p x` and
sum over sites *before* taking the time limit. The initial cost comes
only from crossing terms. Growth of metric spheres never enters.
-/

@[expose] public section

open Finset MeasureTheory

namespace ManyBody

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {W : Finset Ω → ℝ} {A C : Finset Ω} {p : Ω → ℕ} {m : ℕ} {L b β E : ℝ}

/-- A bound on a family of support costs, together with a potential
witnessing separation. The site and boundary budgets include the
number of sites of the interaction. -/
structure ProfileBound (W : Finset Ω → ℝ) (A C : Finset Ω) (p : Ω → ℕ)
    (m : ℕ) (L b : ℝ) : Prop where
  nonneg : ∀ Z, 0 ≤ W Z
  site_nonneg : 0 ≤ L
  cut_nonneg : 0 ≤ b
  site : ∀ x, ∑ Z : Finset Ω with x ∈ Z, W Z * Z.card ≤ L
  cut : ∑ Z : Finset Ω with (∃ x ∈ Z, x ∈ A) ∧ (∃ y ∈ Z, y ∉ A), W Z * Z.card ≤ b * L
  left : ∀ x ∈ A, p x = 0
  right : ∀ x ∈ C, m ≤ p x
  step : ∀ Z, W Z ≠ 0 → ∀ x ∈ Z, ∀ y ∈ Z, p x ≤ p y + 1

/-- One step of propagation. A crossing interaction is a possible
starting point. Other contributions propagate the values on its sites. -/
noncomputable def profileStep (W : Finset Ω → ℝ) (A : Finset Ω) (h : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ Z : Finset Ω with x ∈ Z, W Z *
    ((if (∃ y ∈ Z, y ∈ A) ∧ (∃ z ∈ Z, z ∉ A) then 1 else 0) + ∑ y ∈ Z, h y)

theorem profileStep_nonneg (hw : ∀ Z, 0 ≤ W Z) (A : Finset Ω) {h : Ω → ℝ}
    (hh : ∀ x, 0 ≤ h x) (x : Ω) : 0 ≤ profileStep W A h x :=
  sum_nonneg fun Z _ ↦ mul_nonneg (hw Z) (add_nonneg
    (by split <;> norm_num) (sum_nonneg fun y _ ↦ hh y))

private theorem sum_incidence (f : Ω → Finset Ω → ℝ) :
    ∑ x, ∑ Z : Finset Ω with x ∈ Z, f x Z = ∑ Z : Finset Ω, ∑ x ∈ Z, f x Z := by
  simp_rw [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun Z _ ↦ by rw [← sum_filter]; simp

namespace ProfileBound

variable (hP : ProfileBound W A C p m L b) (hE : 1 ≤ E)
include hP

private theorem sum_site_le {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ Z : Finset Ω, W Z * Z.card * ∑ x ∈ Z, f x ≤ L * ∑ x, f x := by
  simp_rw [mul_sum]
  rw [← sum_incidence (fun x Z ↦ W Z * Z.card * f x)]
  exact sum_le_sum fun x _ ↦ by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hP.site x) (hf x)

include hE

private theorem weight_le {Z : Finset Ω} (hw : W Z ≠ 0) {x y : Ω} (hx : x ∈ Z) (hy : y ∈ Z) :
    E ^ p x ≤ E * E ^ p y :=
  (pow_le_pow_right₀ hE (hP.step Z hw x hx y hy)).trans_eq (pow_succ' E _)

/-- Total propagated weight is bounded by the site budget times the
incoming weight and the normalized boundary budget. -/
theorem sum_step_le {h : Ω → ℝ} (hh : ∀ x, 0 ≤ h x) :
    ∑ x, E ^ p x * profileStep W A h x ≤ E * L * (b + ∑ x, E ^ p x * h x) := by
  have hE0 := zero_le_one.trans hE
  let c (Z : Finset Ω) : ℝ := if (∃ x ∈ Z, x ∈ A) ∧ (∃ y ∈ Z, y ∉ A) then 1 else 0
  have hstep (Z : Finset Ω) :
      ∑ x ∈ Z, E ^ p x * (W Z * (c Z + ∑ y ∈ Z, h y)) ≤
        E * (W Z * Z.card * c Z + W Z * Z.card * ∑ y ∈ Z, E ^ p y * h y) := by
    by_cases hw : W Z = 0
    · simp [hw]
    have hi (x : Ω) (hx : x ∈ Z) :
        E ^ p x * (W Z * (c Z + ∑ y ∈ Z, h y)) ≤
          W Z * (E * c Z + E * ∑ y ∈ Z, E ^ p y * h y) := by
      rw [mul_left_comm, mul_add, mul_sum, mul_sum]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (hP.nonneg Z)
      · unfold c
        split
        · rename_i hc
          obtain ⟨y, hy, hyA⟩ := hc.1
          have he := hP.weight_le hE hw hx hy
          rw [hP.left y hyA, pow_zero, mul_one] at he
          simpa using he
        · simp
      · refine sum_le_sum fun y hy ↦ ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hP.weight_le hE hw hx hy) (hh y)
    refine (sum_le_sum hi).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
    ring
  have hc : ∑ Z, W Z * Z.card * c Z ≤ b * L := by
    simpa [c, sum_filter] using hP.cut
  have hm := hP.sum_site_le (f := fun x ↦ E ^ p x * h x)
    (fun x ↦ mul_nonneg (pow_nonneg hE0 _) (hh x))
  unfold profileStep
  simp_rw [mul_sum _ _ (E ^ p _)]
  rw [sum_incidence (fun x Z ↦ E ^ p x * (W Z * (c Z + ∑ y ∈ Z, h y)))]
  refine (sum_le_sum fun Z _ ↦ hstep Z).trans ?_
  rw [← mul_sum, sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add hc hm) hE0).trans_eq (by ring)

/-- The sum over all terms meeting the far region gains a full power
`E ^ m`, with no estimate of the number of sites at each distance. -/
theorem sum_right_le {h : Ω → ℝ} (hh : ∀ x, 0 ≤ h x)
    {F : Finset (Finset Ω)} (hF : ∀ Z ∈ F, ∃ x ∈ Z, x ∈ C) :
    E ^ m * ∑ Z ∈ F, W Z * ∑ y ∈ Z, h y ≤
      E * L * ∑ y, E ^ p y * h y := by
  have hE0 := zero_le_one.trans hE
  have hm := hP.sum_site_le (f := fun x ↦ E ^ p x * h x)
    (fun x ↦ mul_nonneg (pow_nonneg hE0 _) (hh x))
  rw [mul_assoc E L]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hE0)
  rw [mul_sum, mul_sum]
  refine (sum_le_sum (s := F) (g := fun Z ↦
    E * (W Z * Z.card * ∑ y ∈ Z, E ^ p y * h y)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ F) fun Z _ _ ↦ ?_)
  · intro Z hZ
    by_cases hw : W Z = 0
    · simp [hw]
    obtain ⟨x, hx, hxC⟩ := hF Z hZ
    rw [mul_left_comm, mul_sum, mul_assoc (W Z), mul_left_comm E (W Z)]
    refine mul_le_mul_of_nonneg_left ?_ (hP.nonneg Z)
    calc _ ≤ ∑ y ∈ Z, E * (E ^ p y * h y) := by
            refine sum_le_sum fun y hy ↦ ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              ((pow_le_pow_right₀ hE (hP.right x hxC)).trans (hP.weight_le hE hw hx hy)) (hh y)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
          (sum_nonneg fun y _ ↦ mul_nonneg (pow_nonneg hE0 _) (hh y))
          (by exact_mod_cast card_pos.mpr ⟨x, hx⟩)) hE0
  · exact mul_nonneg hE0 (mul_nonneg
      (mul_nonneg (hP.nonneg Z) (Nat.cast_nonneg _))
      (sum_nonneg fun y _ ↦ mul_nonneg (pow_nonneg hE0 _) (hh y)))

end ProfileBound

/-- Continuous site-wise upper bounds after `n` Duhamel iterations.
The initial value two bounds a difference of two unitary insertions. -/
noncomputable def profileFlow (W : Finset Ω → ℝ) (A : Finset Ω) (β : ℝ) :
    ℕ → ℝ → Ω → ℝ
  | 0, _, _ => 2
  | n + 1, t, x => 2 * β * ∫ s in (0 : ℝ)..t, profileStep W A (profileFlow W A β n s) x

private theorem continuous_step (W : Finset Ω → ℝ) (A : Finset Ω)
    (f : ℝ → Ω → ℝ) (hf : ∀ x, Continuous fun s ↦ f s x) (x : Ω) :
    Continuous fun s ↦ profileStep W A (f s) x :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
    (continuous_const.add (continuous_finsetSum _ fun y _ ↦ hf y))

theorem continuous_profileFlow (W : Finset Ω → ℝ) (A : Finset Ω) (β : ℝ) (n : ℕ) (x : Ω) :
    Continuous fun s ↦ profileFlow W A β n s x := by
  induction n generalizing x with
  | zero => exact continuous_const
  | succ n ih =>
    exact continuous_const.mul (intervalIntegral.continuous_primitive
      (continuous_step W A _ ih x).intervalIntegrable 0)

theorem continuous_profileStep_flow (W : Finset Ω → ℝ) (A : Finset Ω) (β : ℝ) (n : ℕ) (x : Ω) :
    Continuous fun s ↦ profileStep W A (profileFlow W A β n s) x :=
  continuous_step W A _ (continuous_profileFlow W A β n) x

theorem profileFlow_nonneg (hw : ∀ Z, 0 ≤ W Z) (A : Finset Ω) (hβ : 0 ≤ β)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : Ω) : 0 ≤ profileFlow W A β n t x := by
  induction n generalizing t x with
  | zero => exact zero_le_two
  | succ n ih =>
    exact mul_nonneg (mul_nonneg zero_le_two hβ) (intervalIntegral.integral_nonneg ht
      fun _ hu ↦ profileStep_nonneg hw A (ih hu.1) x)

private theorem integral_rate_exp (v t : ℝ) :
    ∫ s in (0 : ℝ)..t, v * Real.exp (v * s) = Real.exp (v * t) - 1 := by
  have hd (s : ℝ) : HasDerivAt (fun u ↦ Real.exp (v * u)) (v * Real.exp (v * s)) s := by
    simpa [mul_comm] using ((hasDerivAt_id' s).const_mul v).exp
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ ↦ hd s) (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- **Weighted path estimate.** The error in the exponential majorant is
factorially small. The only dependence on the volume of the full system
occurs in that vanishing remainder. -/
theorem ProfileBound.sum_flow_le (hP : ProfileBound W A C p m L b) (hE : 1 ≤ E)
    (hβ : 0 ≤ β) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let v := 2 * β * E * L
    ∑ x, E ^ p x * profileFlow W A β n t x ≤
      b * (Real.exp (v * t) - 1) + (2 * ∑ x, E ^ p x) * ((v * t) ^ n / n.factorial) := by
  intro v
  have hE0 := zero_le_one.trans hE
  have hL := hP.site_nonneg
  induction n generalizing t with
  | zero =>
    have hv : 0 ≤ v := by unfold v; positivity
    simp only [profileFlow, ← mul_sum, mul_comm _ (2 : ℝ), pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one]
    exact le_add_of_nonneg_left (mul_nonneg hP.cut_nonneg
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hv ht))))
  | succ n ih =>
    let f (s : ℝ) (x : Ω) := profileStep W A (profileFlow W A β n s) x
    have hf (x : Ω) : Continuous fun s ↦ f s x := continuous_profileStep_flow W A β n x
    let d := 2 * ∑ x, E ^ p x
    have h₁ : IntervalIntegrable (fun s ↦ b * (v * Real.exp (v * s))) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h₂ : IntervalIntegrable (fun s ↦ d * (v * ((v * s) ^ n / n.factorial))) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hint (x : Ω) (_ : x ∈ univ) :
        IntervalIntegrable (fun s ↦ 2 * β * (E ^ p x * f s x)) volume 0 t :=
      (continuous_const.mul (continuous_const.mul (hf x))).intervalIntegrable _ _
    calc _ = ∑ x, ∫ s in (0 : ℝ)..t, 2 * β * (E ^ p x * f s x) := by
              refine sum_congr rfl fun x _ ↦ ?_
              rw [profileFlow, intervalIntegral.integral_const_mul,
                intervalIntegral.integral_const_mul]
              exact mul_left_comm _ _ _
      _ = ∫ s in (0 : ℝ)..t, ∑ x, 2 * β * (E ^ p x * f s x) :=
        (intervalIntegral.integral_finsetSum hint).symm
      _ ≤ ∫ s in (0 : ℝ)..t, b * (v * Real.exp (v * s)) +
              d * (v * ((v * s) ^ n / n.factorial)) := by
        refine intervalIntegral.integral_mono_on ht
          ((continuous_finsetSum _ fun x _ ↦ continuous_const.mul
            (continuous_const.mul (hf x))).intervalIntegrable 0 t) (h₁.add h₂) fun s hs ↦ ?_
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left (hP.sum_step_le hE
          (profileFlow_nonneg hP.nonneg A hβ n hs.1)) (by positivity : 0 ≤ 2 * β)).trans ?_
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (ih hs.1)) (by positivity : 0 ≤ E * L))
          (by positivity : 0 ≤ 2 * β)).trans_eq ?_
        dsimp only [v, d]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul b,
          intervalIntegral.integral_const_mul d, integral_rate_exp,
          integral_alpha_pow_div_factorial v n ht]

end ManyBody
