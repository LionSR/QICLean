/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import QICLean.Init.EmptyIndex
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.BigOperators

/-!
# Optimal absolute-sum centers of probability triples

Attained coordinate extrema determine the diameter and both minimax
radii. Requiring the center to have mass one changes the answer:
the clipped box of feasible centers must meet the probability simplex.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ProbabilityTriple

/-- A real triple is a probability vector if its entries are nonnegative and sum to one. -/
def IsProbability (q : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1

/-- The unhalved absolute-sum distance between two triples. -/
def error (q p : Fin 3 → ℝ) : ℝ := ∑ i, |q i - p i|

/-- The largest of three real numbers. -/
def largest (x : Fin 3 → ℝ) : ℝ := max (x 0) (max (x 1) (x 2))

private theorem largest_le_iff (x : Fin 3 → ℝ) {r : ℝ} :
    largest x ≤ r ↔ ∀ i, x i ≤ r := by
  constructor
  · intro h i
    have hh := max_le_iff.mp h
    fin_cases i
    · exact hh.1
    · exact (max_le_iff.mp hh.2).1
    · exact (max_le_iff.mp hh.2).2
  · intro h
    exact max_le (h 0) (max_le (h 1) (h 2))

private theorem le_largest (x : Fin 3 → ℝ) (i : Fin 3) : x i ≤ largest x :=
  (largest_le_iff x).mp le_rfl i

private theorem abs_sum_three_eq_max (a b c : ℝ) :
    |a| + |b| + |c| =
      max |a + b + c| (max |a - b - c| (max |b - a - c| |c - a - b|)) := by
  have h₀ : a + b + c ≤ max |a + b + c|
      (max |a - b - c| (max |b - a - c| |c - a - b|)) :=
    (le_abs_self _).trans (le_max_left _ _)
  have h₁ : |a - b - c| ≤ max |a + b + c|
      (max |a - b - c| (max |b - a - c| |c - a - b|)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : |b - a - c| ≤ max |a + b + c|
      (max |a - b - c| (max |b - a - c| |c - a - b|)) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₃ : |c - a - b| ≤ max |a + b + c|
      (max |a - b - c| (max |b - a - c| |c - a - b|)) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  apply le_antisymm
  · rcases le_total 0 a with ha | ha <;>
      rcases le_total 0 b with hb | hb <;>
      rcases le_total 0 c with hc | hc <;>
      simp only [abs_of_nonneg, abs_of_nonpos, ha, hb, hc] <;>
      linarith [le_abs_self (a - b - c), neg_le_abs (a - b - c),
        le_abs_self (b - a - c), neg_le_abs (b - a - c),
        le_abs_self (c - a - b), neg_le_abs (c - a - b),
        (neg_le_abs (a + b + c)).trans (le_max_left |a + b + c| (max |a - b - c|
          (max |b - a - c| |c - a - b|)))]
  · simp only [max_le_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply abs_le.mpr <;> constructor <;>
      linarith [le_abs_self a, le_abs_self b, le_abs_self c, neg_le_abs a, neg_le_abs b,
        neg_le_abs c]

/-- The absolute sum of three real coordinates is the largest absolute signed sum,
up to reversing all three signs. -/
theorem sum_abs_le_iff (x : Fin 3 → ℝ) (r : ℝ) :
    (∑ i, |x i|) ≤ r ↔ |∑ i, x i| ≤ r ∧ ∀ i, |2 * x i - ∑ j, x j| ≤ r := by
  rw [Fin.sum_univ_three, abs_sum_three_eq_max]
  simp only [max_le_iff, Fin.sum_univ_three]
  have h₀ : 2 * x 0 - (x 0 + x 1 + x 2) = x 0 - x 1 - x 2 := by ring
  have h₁ : 2 * x 1 - (x 0 + x 1 + x 2) = x 1 - x 0 - x 2 := by ring
  have h₂ : 2 * x 2 - (x 0 + x 1 + x 2) = x 2 - x 0 - x 1 := by ring
  rw [and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨ha, hb, hc⟩ i
    fin_cases i
    · exact h₀.symm ▸ ha
    · exact h₁.symm ▸ hb
    · exact h₂.symm ▸ hc
  · intro h
    exact ⟨h₀ ▸ h 0, h₁ ▸ h 1, h₂ ▸ h 2⟩

/-- For inputs of equal mass, an absolute-sum bound is equivalent to three
coordinate bounds at half the radius. -/
theorem error_le_two_mul_iff {q p : Fin 3 → ℝ}
    (hmass : ∑ i, q i = ∑ i, p i) {r : ℝ} (hr : 0 ≤ r) :
    error q p ≤ 2 * r ↔ ∀ i, |q i - p i| ≤ r := by
  have hz : (∑ i, (q i - p i)) = 0 := by rw [Finset.sum_sub_distrib, hmass, sub_self]
  rw [error, sum_abs_le_iff, hz]
  simp only [abs_zero, sub_zero, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2), and_iff_right (by linarith : 0 ≤ 2 * r)]

private theorem error_triangle (q p z : Fin 3 → ℝ) :
    error q z ≤ error q p + error z p := by
  rw [error, error, error, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_sub_comm (z i) (p i)]
  convert abs_add_le (q i - p i) (p i - z i) using 2
  ring

/-- Attained coordinate extrema for a set of probability triples. No convexity,
closedness or finite-cardinality assumption on the set is required. -/
structure Extrema (S : Set (Fin 3 → ℝ)) where
  /-- The coordinatewise minimum values. -/
  lower : Fin 3 → ℝ
  /-- The coordinatewise maximum values. -/
  upper : Fin 3 → ℝ
  /-- Each member of the set is a probability vector. -/
  probability : ∀ q ∈ S, IsProbability q
  /-- Every coordinate lies between its extrema. -/
  bounds : ∀ q ∈ S, ∀ i, lower i ≤ q i ∧ q i ≤ upper i
  /-- The lower endpoint is attained separately in each coordinate. -/
  attainLower : ∀ i, ∃ q ∈ S, q i = lower i
  /-- The upper endpoint is attained separately in each coordinate. -/
  attainUpper : ∀ i, ∃ q ∈ S, q i = upper i

namespace Extrema

variable {S : Set (Fin 3 → ℝ)} (e : Extrema S)

/-- Largest individual coordinate width. -/
def width : ℝ := largest fun i ↦ e.upper i - e.lower i

/-- Excess total mass of the upper extrema. -/
def upperExcess : ℝ := (∑ i, e.upper i) - 1

/-- Missing total mass of the lower extrema. -/
def lowerDeficit : ℝ := 1 - ∑ i, e.lower i

/-- Half the optimal absolute-sum radius when the center is a probability triple. -/
def probabilityRadius : ℝ :=
  max (e.width / 2) (max (e.upperExcess / 3) (e.lowerDeficit / 3))

theorem coordinateWidth_le_width (i : Fin 3) : e.upper i - e.lower i ≤ e.width :=
  le_largest (fun j ↦ e.upper j - e.lower j) i

private theorem lower_nonneg (i : Fin 3) : 0 ≤ e.lower i := by
  obtain ⟨q, hq, hi⟩ := e.attainLower i
  rw [← hi]
  exact (e.probability q hq).1 i

private theorem upper_le_one (i : Fin 3) : e.upper i ≤ 1 := by
  obtain ⟨q, hq, hi⟩ := e.attainUpper i
  rw [← hi, ← (e.probability q hq).2]
  exact Finset.single_le_sum (fun j _ ↦ (e.probability q hq).1 j) (Finset.mem_univ i)

private theorem lower_le_upper (i : Fin 3) : e.lower i ≤ e.upper i := by
  obtain ⟨q, hq, hi⟩ := e.attainLower i
  exact hi ▸ (e.bounds q hq i).2

private theorem width_nonneg : 0 ≤ e.width :=
  (sub_nonneg.mpr (e.lower_le_upper 0)).trans (e.coordinateWidth_le_width 0)

private theorem upper_add_lower_le_one (i j : Fin 3) (hij : i ≠ j) :
    e.upper i + e.lower j ≤ 1 := by
  obtain ⟨q, hq, hi⟩ := e.attainUpper i
  have hj := (e.bounds q hq j).1
  have hs : ∑ k ∈ ({i,j} : Finset (Fin 3)), q k ≤ ∑ k, q k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
      (e.probability q hq).1 k
  rw [Finset.sum_pair hij, (e.probability q hq).2, hi] at hs
  linarith

private theorem exists_sum_eq_one_of_bounds (l u : Fin 3 → ℝ)
    (hlu : ∀ i, l i ≤ u i) (hl : (∑ i, l i) ≤ 1) (hu : 1 ≤ ∑ i, u i) :
    ∃ p : Fin 3 → ℝ, (∀ i, l i ≤ p i ∧ p i ≤ u i) ∧ ∑ i, p i = 1 := by
  by_cases h : (∑ i, u i) = ∑ i, l i
  · exact ⟨l, fun i ↦ ⟨le_rfl, hlu i⟩, le_antisymm hl (h ▸ hu)⟩
  have hd : 0 < (∑ i, u i) - ∑ i, l i := by
    exact sub_pos.mpr (lt_of_le_of_ne (hl.trans hu) (Ne.symm h))
  let t := (1 - ∑ i, l i) / ((∑ i, u i) - ∑ i, l i)
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hd.le
  have ht₁ : t ≤ 1 := (div_le_one hd).2 (by linarith)
  refine ⟨fun i ↦ l i + t * (u i - l i), fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · linarith [mul_nonneg ht₀ (sub_nonneg.mpr (hlu i))]
  · have hh := mul_le_mul_of_nonneg_right ht₁ (sub_nonneg.mpr (hlu i))
    rw [one_mul] at hh
    linarith
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    dsimp [t]
    rw [div_mul_cancel₀ _ (ne_of_gt hd)]
    ring

private theorem sum_clipped_lower_le_one (r : ℝ) (hr : 0 ≤ r)
    (hw : e.width ≤ 2 * r) (hL : e.upperExcess ≤ 3 * r) :
    ∑ i, max (e.upper i - r) 0 ≤ 1 := by
  have hsingle (i : Fin 3) : e.upper i - r ≤ 1 := by linarith [e.upper_le_one i]
  have hpair (i j : Fin 3) (hij : i ≠ j) :
      e.upper i - r + (e.upper j - r) ≤ 1 := by
    linarith [e.upper_add_lower_le_one j i hij.symm, e.coordinateWidth_le_width i]
  have h₀₁ := hpair 0 1 (by decide)
  have h₀₂ := hpair 0 2 (by decide)
  have h₁₂ := hpair 1 2 (by decide)
  rw [upperExcess, Fin.sum_univ_three] at hL
  rw [Fin.sum_univ_three]
  by_cases h₀ : e.upper 0 - r ≤ 0 <;>
    by_cases h₁ : e.upper 1 - r ≤ 0 <;>
    by_cases h₂ : e.upper 2 - r ≤ 0 <;>
    simp only [max_def, h₀, h₁, h₂, ite_true, ite_false] <;>
    linarith [hsingle 0, hsingle 1, hsingle 2]

/-- At the optimal probability radius, a probability center exists. -/
theorem exists_probability_center :
    ∃ p, IsProbability p ∧ ∀ q ∈ S, error q p ≤ 2 * e.probabilityRadius := by
  let r := e.probabilityRadius
  have hwr : e.width / 2 ≤ r := le_max_left _ _
  have hL : e.upperExcess / 3 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hU : e.lowerDeficit / 3 ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  have hr : 0 ≤ r := by linarith [e.width_nonneg]
  let l := fun i ↦ max (e.upper i - r) 0
  let u := fun i ↦ e.lower i + r
  have hbox (i : Fin 3) : l i ≤ u i :=
    max_le (by linarith [e.coordinateWidth_le_width i]) (add_nonneg (e.lower_nonneg i) hr)
  have hl : (∑ i, l i) ≤ 1 := e.sum_clipped_lower_le_one r hr (by linarith) (by linarith)
  have hu : 1 ≤ ∑ i, u i := by
    rw [lowerDeficit, Fin.sum_univ_three] at hU
    simp only [u, Fin.sum_univ_three]
    linarith
  obtain ⟨p, hp, hsum⟩ := exists_sum_eq_one_of_bounds l u hbox hl hu
  refine ⟨p, ⟨fun i ↦ (le_max_right _ _).trans (hp i).1, hsum⟩, ?_⟩
  intro q hq
  apply (error_le_two_mul_iff ((e.probability q hq).2.trans hsum.symm) hr).2
  intro i
  apply abs_le.mpr
  have hlp := (le_max_left (e.upper i - r) 0).trans (hp i).1
  have hup : p i ≤ e.lower i + r := (hp i).2
  exact ⟨by linarith [(e.bounds q hq i).1], by linarith [(e.bounds q hq i).2]⟩

/-- The displayed probability-center radius is a lower bound for every probability center. -/
theorem probabilityRadius_le_of_error_bound {p : Fin 3 → ℝ} (hp : IsProbability p)
    {r : ℝ} (h : ∀ q ∈ S, error q p ≤ 2 * r) : e.probabilityRadius ≤ r := by
  obtain ⟨q, hq, _⟩ := e.attainLower 0
  have hr : 0 ≤ r := by
    have hh : 0 ≤ error q p := Finset.sum_nonneg fun i _ ↦ abs_nonneg (q i - p i)
    linarith [h q hq]
  have hb (q : Fin 3 → ℝ) (hq : q ∈ S) (i : Fin 3) : |q i - p i| ≤ r :=
    (error_le_two_mul_iff ((e.probability q hq).2.trans hp.2.symm) hr).1 (h q hq) i
  have hL (i : Fin 3) : e.upper i - r ≤ p i := by
    obtain ⟨q, hq, hi⟩ := e.attainUpper i
    have hh := (abs_le.mp (hb q hq i)).2
    linarith
  have hU (i : Fin 3) : p i ≤ e.lower i + r := by
    obtain ⟨q, hq, hi⟩ := e.attainLower i
    have hh := (abs_le.mp (hb q hq i)).1
    linarith
  apply max_le
  · have hh : e.width ≤ 2 * r := (largest_le_iff _).2 fun i ↦ by linarith [hL i, hU i]
    linarith
  · have hsum := hp.2
    rw [Fin.sum_univ_three] at hsum
    apply max_le
    · simp only [upperExcess, Fin.sum_univ_three]
      linarith [hL 0, hL 1, hL 2, hsum]
    · simp only [lowerDeficit, Fin.sum_univ_three]
      linarith [hU 0, hU 1, hU 2, hsum]

/-- Exact minimax radius over probability centers, measured in the unhalved absolute sum. -/
theorem isLeast_probabilityCenterError :
    IsLeast {R : ℝ | ∃ p, IsProbability p ∧ ∀ q ∈ S, error q p ≤ R}
      (2 * e.probabilityRadius) := by
  refine ⟨e.exists_probability_center, ?_⟩
  rintro R ⟨p, hp, h⟩
  have hR : e.probabilityRadius ≤ R / 2 :=
    e.probabilityRadius_le_of_error_bound hp (fun q hq ↦ by linarith [h q hq])
  linarith

/-- The probability center's unhalved radius in terms of the three endpoint obstructions. -/
theorem two_mul_probabilityRadius :
    2 * e.probabilityRadius =
      max e.width (max (2 * e.upperExcess / 3) (2 * e.lowerDeficit / 3)) := by
  rw [probabilityRadius, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  have hw : 2 * (e.width / 2) = e.width := by ring
  have hL : 2 * (e.upperExcess / 3) = 2 * e.upperExcess / 3 := by ring
  have hU : 2 * (e.lowerDeficit / 3) = 2 * e.lowerDeficit / 3 := by ring
  rw [hw, hL, hU]

private theorem exists_coordinateWidth_eq_width :
    ∃ i, e.upper i - e.lower i = e.width := by
  let x := fun i ↦ e.upper i - e.lower i
  change ∃ i, x i = max (x 0) (max (x 1) (x 2))
  rcases le_total (x 1) (x 2) with h | h
  · rw [max_eq_right h]
    rcases le_total (x 0) (x 2) with h' | h'
    · exact ⟨2, (max_eq_right h').symm⟩
    · exact ⟨0, (max_eq_left h').symm⟩
  · rw [max_eq_left h]
    rcases le_total (x 0) (x 1) with h' | h'
    · exact ⟨1, (max_eq_right h').symm⟩
    · exact ⟨0, (max_eq_left h').symm⟩

/-- The diameter is twice the largest coordinate width and is attained by a pair
of coordinate extremizers. -/
theorem isGreatest_pairError :
    IsGreatest {R : ℝ | ∃ q ∈ S, ∃ p ∈ S, R = error q p} (2 * e.width) := by
  have hb (q p : Fin 3 → ℝ) (hq : q ∈ S) (hp : p ∈ S) : error q p ≤ 2 * e.width := by
    apply (error_le_two_mul_iff ((e.probability q hq).2.trans
      (e.probability p hp).2.symm) e.width_nonneg).2
    intro i
    have hq' := e.bounds q hq i
    have hp' := e.bounds p hp i
    have hw := e.coordinateWidth_le_width i
    exact abs_le.mpr ⟨by linarith [hq'.1, hp'.2], by linarith [hq'.2, hp'.1]⟩
  constructor
  · obtain ⟨i, hi⟩ := e.exists_coordinateWidth_eq_width
    obtain ⟨q, hq, hu⟩ := e.attainUpper i
    obtain ⟨p, hp, hl⟩ := e.attainLower i
    have hr : 0 ≤ error q p / 2 := div_nonneg
      (Finset.sum_nonneg fun j _ ↦ abs_nonneg (q j - p j)) (by norm_num)
    have h := (error_le_two_mul_iff ((e.probability q hq).2.trans
      (e.probability p hp).2.symm) hr).1 (by ring_nf; exact le_rfl) i
    rw [hu, hl, abs_of_nonneg (sub_nonneg.mpr (e.lower_le_upper i)), hi] at h
    exact ⟨q, hq, p, hp, le_antisymm (by linarith) (hb q p hq hp)⟩
  · rintro _ ⟨q, hq, p, hp, rfl⟩
    exact hb q p hq hp

private theorem width_bounds_upperExcess :
    e.width ≤ e.upperExcess ∧ e.upperExcess ≤ 2 * e.width := by
  constructor
  · apply (largest_le_iff _).2
    intro i
    obtain ⟨q, hq, hi⟩ := e.attainLower i
    have hh := Finset.single_le_sum (f := fun j ↦ e.upper j - q j)
      (fun j _ ↦ sub_nonneg.mpr (e.bounds q hq j).2) (Finset.mem_univ i)
    simp only [Finset.sum_sub_distrib, (e.probability q hq).2, hi] at hh
    exact hh
  · obtain ⟨q, hq, hi⟩ := e.attainUpper 0
    have hb (i : Fin 3) : e.upper i - q i ≤ e.width := by
      linarith [(e.bounds q hq i).1, e.coordinateWidth_le_width i]
    have hsum := (e.probability q hq).2
    rw [Fin.sum_univ_three] at hsum
    simp only [upperExcess, Fin.sum_univ_three]
    linarith [hb 1, hb 2]

private theorem width_bounds_lowerDeficit :
    e.width ≤ e.lowerDeficit ∧ e.lowerDeficit ≤ 2 * e.width := by
  constructor
  · apply (largest_le_iff _).2
    intro i
    obtain ⟨q, hq, hi⟩ := e.attainUpper i
    have hh := Finset.single_le_sum (f := fun j ↦ q j - e.lower j)
      (fun j _ ↦ sub_nonneg.mpr (e.bounds q hq j).1) (Finset.mem_univ i)
    simp only [Finset.sum_sub_distrib, (e.probability q hq).2, hi] at hh
    exact hh
  · obtain ⟨q, hq, hi⟩ := e.attainLower 0
    have hb (i : Fin 3) : q i - e.lower i ≤ e.width := by
      linarith [(e.bounds q hq i).2, e.coordinateWidth_le_width i]
    have hsum := (e.probability q hq).2
    rw [Fin.sum_univ_three] at hsum
    simp only [lowerDeficit, Fin.sum_univ_three]
    linarith [hb 1, hb 2]

/-- Imposing normalization increases the optimal radius by at most a factor of four thirds. -/
theorem probabilityCenterError_bounds :
    e.width ≤ 2 * e.probabilityRadius ∧ 2 * e.probabilityRadius ≤ 4 * e.width / 3 := by
  rw [e.two_mul_probabilityRadius]
  constructor
  · exact le_max_left _ _
  · have hL := e.width_bounds_upperExcess.2
    have hU := e.width_bounds_lowerDeficit.2
    exact max_le (by linarith [e.width_nonneg]) (max_le (by linarith) (by linarith))

/-- Midpoint of an attained coordinate interval. -/
def midpoint (i : Fin 3) : ℝ := (e.upper i + e.lower i) / 2

/-- An optimal real center without requiring its mass to be one. Each coordinate
is one minus the sum of the two other coordinate midpoints. -/
def unrestrictedCenter (i : Fin 3) : ℝ := 1 - ((∑ j, e.midpoint j) - e.midpoint i)

/-- The unrestricted optimal center can still be chosen nonnegative. -/
theorem unrestrictedCenter_nonneg (i : Fin 3) : 0 ≤ e.unrestrictedCenter i := by
  have h01 := e.upper_add_lower_le_one 0 1 (by decide)
  have h02 := e.upper_add_lower_le_one 0 2 (by decide)
  have h10 := e.upper_add_lower_le_one 1 0 (by decide)
  have h12 := e.upper_add_lower_le_one 1 2 (by decide)
  have h20 := e.upper_add_lower_le_one 2 0 (by decide)
  have h21 := e.upper_add_lower_le_one 2 1 (by decide)
  fin_cases i
  · change 0 ≤ e.unrestrictedCenter 0
    simp only [unrestrictedCenter, Fin.sum_univ_three, midpoint]
    linarith
  · change 0 ≤ e.unrestrictedCenter 1
    simp only [unrestrictedCenter, Fin.sum_univ_three, midpoint]
    linarith
  · change 0 ≤ e.unrestrictedCenter 2
    simp only [unrestrictedCenter, Fin.sum_univ_three, midpoint]
    linarith

/-- The nonnegative center attains the largest coordinate width as an upper bound. -/
theorem error_unrestrictedCenter_le {q : Fin 3 → ℝ} (hq : q ∈ S) :
    error q e.unrestrictedCenter ≤ e.width := by
  have ht : (∑ i, (q i - e.unrestrictedCenter i)) = e.upperExcess - e.lowerDeficit := by
    rw [Finset.sum_sub_distrib, (e.probability q hq).2]
    simp only [upperExcess, lowerDeficit, unrestrictedCenter, midpoint, Fin.sum_univ_three]
    ring
  refine (sum_abs_le_iff _ _).2 ⟨?_, ?_⟩
  · rw [ht]
    exact abs_le.mpr ⟨by linarith [e.width_bounds_upperExcess.1,
      e.width_bounds_lowerDeficit.2], by linarith [e.width_bounds_upperExcess.2,
        e.width_bounds_lowerDeficit.1]⟩
  · intro i
    rw [ht, show 2 * (q i - e.unrestrictedCenter i) - (e.upperExcess - e.lowerDeficit) =
        2 * q i - e.upper i - e.lower i by
      simp only [unrestrictedCenter, upperExcess, lowerDeficit, midpoint, Fin.sum_univ_three]
      ring]
    exact abs_le.mpr ⟨by linarith [(e.bounds q hq i).1, e.coordinateWidth_le_width i],
      by linarith [(e.bounds q hq i).2, e.coordinateWidth_le_width i]⟩

/-- Even arbitrary real centers cannot achieve an error below the largest coordinate width. -/
theorem width_le_of_error_bound {p : Fin 3 → ℝ} {r : ℝ}
    (h : ∀ q ∈ S, error q p ≤ r) : e.width ≤ r := by
  obtain ⟨q, hq, z, hz, hqz⟩ := e.isGreatest_pairError.1
  have ht := error_triangle q p z
  change 2 * e.width = error q z at hqz
  rw [← hqz] at ht
  linarith [h q hq, h z hz]

/-- Exact minimax radius over arbitrary real centers, attained by a nonnegative center. -/
theorem isLeast_unrestrictedCenterError :
    IsLeast {R : ℝ | ∃ p, ∀ q ∈ S, error q p ≤ R} e.width :=
  ⟨⟨e.unrestrictedCenter, fun _ ↦ e.error_unrestrictedCenter_le⟩,
    fun _ ⟨_, hp⟩ ↦ e.width_le_of_error_bound hp⟩

end Extrema
/-- Uniform noise mixed with one of the three coordinate point probabilities. -/
def noisyCoordinate (s : ℝ) (j i : Fin 3) : ℝ :=
  (1 - s) / 3 + if i = j then s else 0

/-- Coordinate extrema of the three noisy point probabilities. -/
def noisyCoordinateExtrema {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    Extrema (Set.range (noisyCoordinate s)) where
  lower := fun _ ↦ (1 - s) / 3
  upper := fun _ ↦ (1 - s) / 3 + s
  probability := by
    rintro q ⟨j, rfl⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases h : i = j <;> simp only [noisyCoordinate, h, ite_true, ite_false] <;> linarith
    · simp [noisyCoordinate, Finset.sum_add_distrib]
      ring
  bounds := by
    rintro q ⟨j, rfl⟩ i
    by_cases h : i = j <;> simp only [noisyCoordinate, h, ite_true, ite_false] <;>
      constructor <;> linarith
  attainLower := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨noisyCoordinate s j, ⟨j, rfl⟩, by simp [noisyCoordinate, Ne.symm hj]⟩
  attainUpper := fun i ↦ ⟨noisyCoordinate s i, ⟨i, rfl⟩, by simp [noisyCoordinate]⟩

/-- The probability and unrestricted radii of the noisy coordinates are
respectively four thirds of the noise-retention parameter and that parameter. -/
theorem isLeast_noisyCoordinate_centerErrors {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    IsLeast {R : ℝ | ∃ p, IsProbability p ∧ ∀ q ∈ Set.range (noisyCoordinate s), error q p ≤ R}
      (4 * s / 3) ∧
    IsLeast {R : ℝ | ∃ p, ∀ q ∈ Set.range (noisyCoordinate s), error q p ≤ R} s := by
  let e := noisyCoordinateExtrema h₀ h₁
  have hw : e.width = s := by
    simp [e, Extrema.width, largest, noisyCoordinateExtrema]
  have hL : e.upperExcess = 2 * s := by
    simp only [e, Extrema.upperExcess, noisyCoordinateExtrema, Fin.sum_univ_three]
    ring
  have hU : e.lowerDeficit = s := by
    simp only [e, Extrema.lowerDeficit, noisyCoordinateExtrema, Fin.sum_univ_three]
    ring
  have hR : 2 * e.probabilityRadius = 4 * s / 3 := by
    rw [Extrema.probabilityRadius, hw, hL, hU,
      max_eq_left (show s / 3 ≤ 2 * s / 3 by linarith),
      max_eq_right (show s / 2 ≤ 2 * s / 3 by linarith)]
    ring
  exact ⟨by simpa only [hR] using e.isLeast_probabilityCenterError,
    by simpa only [hw] using e.isLeast_unrestrictedCenterError⟩

end ProbabilityTriple
