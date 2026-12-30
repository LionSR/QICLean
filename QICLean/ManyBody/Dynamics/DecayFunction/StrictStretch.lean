/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
public import QICLean.Analysis.Real.StretchDefect
import QICLean.Analysis.Real.StretchedExponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A pure stretched exponential is a decay function

For `0 < α < 1` the shorter distance in a convolution retains a rate
`c (2 - 2^α)`. The resulting constants work simultaneously for all
algebraic powers `p ≥ 0` and all larger exponential rates.
-/

@[expose] public section

open Real Finset

namespace ManyBody

variable {c c₀ α p : ℝ}

/-- The shorter leg of the convolution supplies a summable exponential.
The estimate includes zero-length legs and infinite graph distances. -/
theorem stretchedDecayFunction_mul_le_of_defect (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c)
    (hα : 0 < α) (hα' : α ≤ 1) (hp : 0 ≤ p) {d e f : ℕ∞} (h : f ≤ d + e) :
    stretchedDecayFunction c α p d * stretchedDecayFunction c α p e ≤
      (stretchedDecayFunction (c₀ * stretchDefect α) α 0 d +
        stretchedDecayFunction (c₀ * stretchDefect α) α 0 e) *
          stretchedDecayFunction c α p f := by
  have hright : 0 ≤ (stretchedDecayFunction (c₀ * stretchDefect α) α 0 d +
      stretchedDecayFunction (c₀ * stretchDefect α) α 0 e) *
        stretchedDecayFunction c α p f :=
    mul_nonneg (add_nonneg (stretchedDecayFunction_nonneg _ _ _ _)
      (stretchedDecayFunction_nonneg _ _ _ _)) (stretchedDecayFunction_nonneg _ _ _ _)
  cases d using ENat.recTopCoe with
  | top => simpa using hright
  | coe d =>
  cases e using ENat.recTopCoe with
  | top => simpa using hright
  | coe e =>
  lift f to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top (d + e)) (by simpa using h)
  have hf : (f : ℝ) ≤ d + e := by exact_mod_cast h
  have hd : 0 ≤ stretchDefect α := by
    unfold stretchDefect
    have := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα'
    rwa [rpow_one, ← sub_nonneg] at this
  have he : exp (-(c * (d : ℝ) ^ α)) * exp (-(c * (e : ℝ) ^ α)) ≤
      (exp (-(c₀ * stretchDefect α * (d : ℝ) ^ α)) +
        exp (-(c₀ * stretchDefect α * (e : ℝ) ^ α))) * exp (-(c * (f : ℝ) ^ α)) := by
    refine le_trans (b := exp (-(c₀ * stretchDefect α * (min (d : ℝ) e) ^ α)) *
      exp (-(c * (f : ℝ) ^ α))) ?_ ?_
    · rw [← exp_add, ← exp_add, exp_le_exp]
      have ht := (rpow_le_rpow (Nat.cast_nonneg f) hf hα.le).trans
        (rpow_add_le_sub_min_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg e) hα hα')
      have h₁ := mul_le_mul_of_nonneg_left ht (hc₀.trans hc)
      have h₂ := mul_le_mul_of_nonneg_right hc
        (by positivity : 0 ≤ stretchDefect α * (min (d : ℝ) e) ^ α)
      unfold stretchDefect at *
      linarith
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    rcases le_total (d : ℝ) e with hde | hde
    · rw [min_eq_left hde]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [min_eq_right hde]
    exact le_add_of_nonneg_left (exp_pos _).le
  have hpow : ((f : ℝ) + 1) ^ p ≤ ((d : ℝ) + 1) ^ p * ((e : ℝ) + 1) ^ p := by
    rw [← mul_rpow (by positivity) (by positivity)]
    apply rpow_le_rpow (by positivity) _ hp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg e)]
  simp only [stretchedDecayFunction_natCast, rpow_zero, div_one]
  rw [div_mul_div_comm, ← mul_div_assoc]
  exact div_le_div₀ (by positivity) he (by positivity) hpow

/-- Pointwise domination by a pure exponential at the retained rate. -/
theorem stretchedDecayFunction_le_defect (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c)
    (hα : 0 ≤ α) (hp : 0 ≤ p) (d : ℕ∞) :
    stretchedDecayFunction c α p d ≤ stretchedDecayFunction (c₀ * stretchDefect α) α 0 d := by
  cases d using ENat.recTopCoe with
  | top => simp
  | coe d =>
    rw [stretchedDecayFunction_natCast, stretchedDecayFunction_natCast, rpow_zero, div_one]
    refine le_trans (div_le_self (exp_pos _).le (one_le_rpow (by simp) hp)) ?_
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hc₀ (stretchDefect_le_one hα)).trans hc) (by positivity)))

/-- A retained-rate row bound gives a convolution bound with a factor of two. -/
theorem isDecayFunction_of_stretchDefect {V : Type*} [Fintype V]
    {G : SimpleGraph V} {N : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c)
    (hα : 0 < α) (hα' : α ≤ 1) (hp : 0 ≤ p)
    (hs : ∀ x, ∑ y, stretchedDecayFunction (c₀ * stretchDefect α) α 0 (G.edist x y) ≤ N) :
    IsDecayFunction G (stretchedDecayFunction c α p) N (2 * N) where
  nonneg := stretchedDecayFunction_nonneg _ _ _
  antitone := antitone_stretchedDecayFunction (hc₀.trans hc) hα.le _ hp
  sum_le x := (sum_le_sum fun _ _ ↦
    stretchedDecayFunction_le_defect hc₀ hc hα.le hp _).trans (hs x)
  sum_mul_le x y := by
    refine (sum_le_sum fun z _ ↦
      stretchedDecayFunction_mul_le_of_defect hc₀ hc hα hα' hp G.edist_triangle).trans ?_
    rw [← sum_mul, sum_add_distrib, two_mul]
    refine mul_le_mul_of_nonneg_right (add_le_add (hs x) ?_)
      (stretchedDecayFunction_nonneg _ _ _ _)
    simpa only [SimpleGraph.edist_comm (v := y)] using hs y

universe u

/-- No lower bound on the algebraic exponent beyond `p ≥ 0` is needed.
One positive convolution constant covers every rate `c ≥ c₀ > 0`. -/
theorem exists_isDecayFunction_of_strict_stretch (K : ℝ) (k : ℕ)
    (hc₀ : 0 < c₀) (hα : 0 < α) (hα' : α < 1) :
    ∃ N : ℝ, 0 < N ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (∀ x (r : ℕ), ((univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤
        K * ((r : ℝ) + 1) ^ k) →
      ∀ {c p : ℝ}, c₀ ≤ c → 0 ≤ p → IsDecayFunction G (stretchedDecayFunction c α p) N (2 * N) := by
  obtain ⟨M, hM, hrow⟩ := exists_sum_range_pow_mul_exp_neg_rpow_le
    (mul_pos hc₀ (stretchDefect_pos hα')) hα hα'.le k
  refine ⟨|K| * M + 1, by positivity, fun G hG c p hc hp ↦
    isDecayFunction_of_stretchDefect hc₀.le hc hα hα'.le hp fun x ↦ ?_⟩
  refine sum_edist_le_of_card_sphere_le
    (g := fun r ↦ |K| * (((r : ℝ) + 1) ^ k * exp (-(c₀ * stretchDefect α * (r : ℝ) ^ α))))
    x (hG x) (stretchedDecayFunction_nonneg _ _ _) (stretchedDecayFunction_top _ _ _) ?_ ?_
  · intro r
    rw [stretchedDecayFunction_natCast, rpow_zero, div_one, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  · intro n
    rw [← mul_sum]
    exact le_trans (mul_le_mul_of_nonneg_left (hrow n) (abs_nonneg _))
      (le_add_of_nonneg_right zero_le_one)

end ManyBody
