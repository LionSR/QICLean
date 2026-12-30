/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smoothing along commuting permutations

Average a bounded function over `2r+1` consecutive points of each
permutation orbit, centred at the current point. The resulting
function has oscillation at most `1/(2r+1)` on each step. Its ℓ¹
distance from the input is bounded using the mean displacement
`r(r+1)/(2r+1)` times the sum of the directional variations.
-/

@[expose] public section

open Finset

namespace Equiv.Perm

variable {X : Type*} (p : Equiv.Perm X) (r : ℕ) (f : X → ℝ)

/-- The total absolute change around the cycles of a permutation. -/
noncomputable def variation [Fintype X] : ℝ := ∑ x, |f (p x) - f x|

/-- The shift in position `k` of the interval centred at zero. -/
def orbitShift (k : ℕ) : Equiv.Perm X := p ^ k * (p ^ r)⁻¹

/-- A centred moving average, with multiplicity when a cycle is short. -/
noncomputable def orbitAverage (x : X) : ℝ :=
  (∑ k ∈ range (2 * r + 1), f (orbitShift p r k x)) / (2 * r + 1 : ℝ)

private theorem sum_abs_sub_midpoint :
    ∑ k ∈ range (2 * r + 1), |(k : ℝ) - r| = r * (r + 1 : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) + 1 = (2 * r + 1 + 1) + 1 by omega,
      sum_range_succ', sum_range_succ]
    push_cast
    simp only [add_sub_add_right_eq_sub, ih, zero_sub, abs_neg]
    rw [abs_of_nonneg (show 0 ≤ (r : ℝ) + 1 by positivity),
      abs_of_nonneg (show 0 ≤ 2 * (r : ℝ) + 1 - r by linarith)]
    ring

theorem orbitAverage_mem_Icc (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x : X) :
    p.orbitAverage r f x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (sum_nonneg fun _ _ ↦ (hf _).1) (by positivity), ?_⟩
  rw [orbitAverage, div_le_iff₀ (by positivity)]
  exact (sum_le_sum (fun k _ ↦ (hf (orbitShift p r k x)).2)).trans_eq (by simp)

/-- On a single step all but the endpoints cancel. -/
theorem abs_orbitAverage_sub_le (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x : X) :
    |p.orbitAverage r f (p x) - p.orbitAverage r f x| ≤ 1 / (2 * r + 1 : ℝ) := by
  have hs (k : ℕ) : orbitShift p r k (p x) = orbitShift p r (k + 1) x := by
    rw [orbitShift, orbitShift, ← mul_apply, mul_assoc,
      ← ((Commute.refl p).pow_right r).inv_right.eq, ← mul_assoc, pow_succ]
  unfold orbitAverage
  simp only [hs]
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * (r : ℝ) + 1),
    ← sum_sub_distrib, sum_range_sub (fun k ↦ f (orbitShift p r k x))]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (hf _).1).trans (hf _).2, (sub_le_self _ (hf _).1).trans (hf _).2⟩

/-- A commuting direction keeps any pointwise oscillation estimate. -/
theorem abs_orbitAverage_sub_le_of_commute {q : Equiv.Perm X} (hc : Commute q p)
    {a : ℝ} (h : ∀ x, |f (q x) - f x| ≤ a) (x : X) :
    |p.orbitAverage r f (q x) - p.orbitAverage r f x| ≤ a := by
  have hs (k : ℕ) : orbitShift p r k (q x) = q (orbitShift p r k x) := by
    rw [← mul_apply, ← mul_apply]
    exact congrArg (fun e : Equiv.Perm X ↦ e x)
      ((hc.pow_right k).mul_right (hc.pow_right r).inv_right).eq.symm
  rw [orbitAverage, orbitAverage, ← sub_div, abs_div,
    abs_of_pos (by positivity : 0 < 2 * (r : ℝ) + 1), div_le_iff₀ (by positivity),
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [hs]
  exact (sum_le_sum fun k _ ↦ h (orbitShift p r k x)).trans_eq (by
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring)

variable [Fintype X]

private theorem sum_abs_pow_sub_self (k : ℕ) :
    ∑ x, |f ((p ^ k) x) - f x| ≤ k * p.variation f := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := sum_le_sum (s := univ) fun x _ ↦ abs_sub_le (f ((p ^ (k + 1)) x))
      (f ((p ^ k) x)) (f x)
    refine h.trans ?_
    simp only [pow_succ', mul_apply, sum_add_distrib]
    rw [Equiv.sum_comp (p ^ k) (fun x ↦ |f (p x) - f x|)]
    exact (add_le_add le_rfl ih).trans_eq (by push_cast; unfold variation; ring)

private theorem sum_abs_pow_sub_pow (k l : ℕ) :
    ∑ x, |f ((p ^ k) x) - f ((p ^ l) x)| ≤ |(k : ℝ) - l| * p.variation f := by
  wlog hkl : l ≤ k generalizing k l
  · simp_rw [abs_sub_comm (f ((p ^ k) _)), abs_sub_comm (k : ℝ)]
    exact this l k (le_of_not_ge hkl)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [add_comm l s, pow_add, Nat.cast_add, add_sub_cancel_right, Nat.abs_cast]
  simp only [mul_apply]
  rw [Equiv.sum_comp (p ^ l) (fun x ↦ |f ((p ^ s) x) - f x|)]
  exact sum_abs_pow_sub_self p f s

/-- The moving average is contractive in ℓ¹. -/
theorem sum_abs_orbitAverage_sub_le (g : X → ℝ) :
    ∑ x, |p.orbitAverage r f x - p.orbitAverage r g x| ≤ ∑ x, |f x - g x| := by
  simp only [orbitAverage, ← sub_div, abs_div,
    abs_of_pos (by positivity : 0 < 2 * (r : ℝ) + 1), ← sum_sub_distrib, ← sum_div]
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum (fun x _ ↦ abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm]
  simp_rw [Equiv.sum_comp (orbitShift p r _) (fun x ↦ |f x - g x|)]
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  exact (mul_comm _ _).le

/-- The ℓ¹ displacement is controlled by the mean shift times
the directional variation, with no dependence on the cycle lengths. -/
theorem sum_abs_orbitAverage_sub_self_le :
    ∑ x, |p.orbitAverage r f x - f x| ≤ r * (r + 1 : ℝ) / (2 * r + 1) * p.variation f := by
  have he (x : X) : p.orbitAverage r f x - f x =
      (∑ k ∈ range (2 * r + 1), (f (orbitShift p r k x) - f x)) / (2 * r + 1 : ℝ) := by
    rw [orbitAverage, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div]
    push_cast
    rw [mul_div_cancel_left₀ _ (by positivity)]
  simp only [he, abs_div, abs_of_pos (by positivity : 0 < 2 * (r : ℝ) + 1), ← sum_div]
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (sum_le_sum (fun x _ ↦ abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm, ← sum_abs_sub_midpoint r, sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [← Equiv.sum_comp (p ^ r) (fun x ↦ |f (orbitShift p r k x) - f x|)]
  have hs (x : X) : orbitShift p r k ((p ^ r) x) = (p ^ k) x := by
    rw [← mul_apply, orbitShift, mul_assoc, inv_mul_cancel, mul_one]
  simp only [hs]
  exact sum_abs_pow_sub_pow p f k r

/-- The variation of a cut counts both directions of the crossing.
A permutation has as many entries into a set as exits from it. -/
theorem variation_indicator_eq [DecidableEq X] (A : Finset X) :
    p.variation (fun x ↦ if x ∈ A then 1 else 0) =
      2 * (A.filter fun x ↦ p x ∉ A).card := by
  let h (x : X) : ℝ := if x ∈ A then 1 else 0
  have he (x : X) : |h (p x) - h x| =
      2 * (if x ∈ A ∧ p x ∉ A then (1 : ℝ) else 0) + h (p x) - h x := by
    by_cases ha : x ∈ A <;> by_cases hb : p x ∈ A <;> norm_num [h, ha, hb]
  change ∑ x, |h (p x) - h x| = _
  simp_rw [he]
  rw [sum_sub_distrib, sum_add_distrib, Equiv.sum_comp p h, add_sub_cancel_right, ← mul_sum,
    sum_boole, ← filter_filter]
  simp

/-- **Simultaneous smoothing in commuting directions.** Both the
oscillation and the total cost are uniform in the number of points.
Repeated directions count with their multiplicity. -/
theorem exists_orbit_smoothing {ι : Type*} (σ : ι → Equiv.Perm X)
    (hc : ∀ i j, Commute (σ i) (σ j)) (s : Finset ι)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ F : X → ℝ, (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i ∈ s, ∀ x, |F (σ i x) - F x| ≤ 1 / (2 * r + 1 : ℝ)) ∧
      ∑ x, |F x - f x| ≤ r * (r + 1 : ℝ) / (2 * r + 1) * ∑ i ∈ s, (σ i).variation f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨F, hF, hLip, hcost⟩ := ih
    refine ⟨(σ i).orbitAverage r F, orbitAverage_mem_Icc _ _ _ hF, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact abs_orbitAverage_sub_le _ _ _ hF
      exact abs_orbitAverage_sub_le_of_commute _ _ _ (hc j i) (hLip j hj)
    rw [sum_insert hi, mul_add, add_comm]
    refine (sum_le_sum fun x _ ↦ abs_sub_le _ ((σ i).orbitAverage r f x) _).trans ?_
    rw [sum_add_distrib]
    exact add_le_add ((sum_abs_orbitAverage_sub_le _ _ _ _).trans hcost)
      (sum_abs_orbitAverage_sub_self_le _ _ _)

end Equiv.Perm
