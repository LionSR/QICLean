/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction.Factor
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.Analysis.Real.StretchedPowerTail
import Mathlib.Tactic.Ring

/-!
# Uniform tails with the original rate and optimal power

The constants can be chosen for any lower rate and lower polynomial
power, then used for every faster decay. No convolution assumption
is needed for the exterior estimate itself.
-/

@[expose] public section

open Real Finset

namespace ManyBody

universe u

variable {c₀ α p₀ c p k K : ℝ}

private theorem stretchedPower_mul (k : ℝ) {l : ℕ} (h : 0 < l)
    (c₀ c α p₀ p : ℝ) :
    stretchedPower c₀ α (k - p₀ + (1 - α)) l *
      (exp (-((c - c₀) * (l : ℝ) ^ α)) / (l : ℝ) ^ (p - p₀)) =
    stretchedPower c α (k - p + (1 - α)) l := by
  have hl : 0 < (l : ℝ) := by exact_mod_cast h
  rw [stretchedPower, stretchedPower, ← mul_div_assoc, mul_assoc, ← exp_add,
    show -(c₀ * (l : ℝ) ^ α) + -((c - c₀) * (l : ℝ) ^ α) = -(c * (l : ℝ) ^ α) by ring,
    mul_div_right_comm, ← rpow_sub hl, show k - p₀ + (1 - α) - (p - p₀) = k - p + (1 - α) by ring]

private theorem sum_strict_tail {V : Type*} [Fintype V] {G : SimpleGraph V} {C : ℝ}
    (hC : ∀ l n : ℕ, ∑ r ∈ range n, (if l < r then ((r : ℝ) + 1) ^ k *
      (exp (-(c₀ * (r : ℝ) ^ α)) / ((r : ℝ) + 1) ^ p₀) else 0) ≤
        C * stretchedPower c₀ α (k - p₀ + (1 - α)) (l + 1))
    (x : V) (hs : ∀ r : ℕ, ((univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤
      K * ((r : ℝ) + 1) ^ k) (D : Finset V) (l : ℕ)
    (hl : ∀ y ∈ D, (l : ℕ∞) < G.edist x y) :
    ∑ y ∈ D, stretchedDecayFunction c₀ α p₀ (G.edist x y) ≤
      |K| * C * stretchedPower c₀ α (k - p₀ + (1 - α)) (l + 1) := by
  let f := fun d : ℕ∞ ↦ if (l : ℕ∞) < d then stretchedDecayFunction c₀ α p₀ d else 0
  have hf (d : ℕ∞) : 0 ≤ f d := by
    unfold f
    split
    · exact stretchedDecayFunction_nonneg _ _ _ _
    rfl
  calc
    _ = ∑ y ∈ D, f (G.edist x y) := sum_congr rfl fun _ hy ↦ (ite_eq_left (hl _ hy)).symm
    _ ≤ ∑ y, f (G.edist x y) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ hf _
    _ ≤ _ := by
      refine sum_edist_le_of_card_sphere_le
        (g := fun r ↦ |K| * (if l < r then ((r : ℝ) + 1) ^ k *
          (exp (-(c₀ * (r : ℝ) ^ α)) / ((r : ℝ) + 1) ^ p₀) else 0)) x hs hf (by simp [f]) ?_ ?_
      · intro r
        by_cases hr : l < r
        · simp only [f, Nat.cast_lt, ite_eq_left hr, stretchedDecayFunction_natCast, mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        simp [f, hr]
      · intro n
        rw [← mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC l n) (abs_nonneg _)

/-- Exterior tail estimate at the full exponential rate and real sphere dimension. -/
theorem exists_sum_stretched_exact_tail (K k p₀ : ℝ) (hc₀ : 0 < c₀)
    (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (x : V),
      (∀ r : ℕ, ((univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤
        K * ((r : ℝ) + 1) ^ k) →
      ∀ {c p : ℝ}, c₀ ≤ c → p₀ ≤ p → ∀ (D : Finset V) (l : ℕ),
      (∀ y ∈ D, (l : ℕ∞) < G.edist x y) →
      ∑ y ∈ D, stretchedDecayFunction c α p (G.edist x y) ≤
        C * stretchedPower c α (k - p + (1 - α)) (l + 1) := by
  obtain ⟨C, hC, hc'⟩ := exists_stretched_tail_bound hc₀ hα hα' k p₀
  refine ⟨|K| * C + 1, by positivity, fun G x hx c p hc hp D l hl ↦ ?_⟩
  let a := exp (-((c - c₀) * (((l : ℝ) + 1)) ^ α)) / ((l : ℝ) + 1) ^ (p - p₀)
  have ha : 0 < a := by unfold a; positivity
  calc
    _ ≤ ∑ y ∈ D, stretchedDecayFunction c₀ α p₀ (G.edist x y) * a := by
      refine sum_le_sum fun y hy ↦ ?_
      rw [stretchedDecayFunction_factor c c₀ α p p₀]
      refine mul_le_mul_of_nonneg_left ?_ (stretchedDecayFunction_nonneg _ _ _ _)
      have hyd : ((l + 1 : ℕ) : ℕ∞) ≤ G.edist x y := by
        rw [Nat.cast_add, Nat.cast_one]
        exact (ENat.add_one_le_iff (ENat.natCast_ne_top l)).mpr (hl y hy)
      refine le_trans (antitone_stretchedDecayFunction (sub_nonneg.mpr hc)
        hα.le _ (sub_nonneg.mpr hp) hyd) ?_
      rw [stretchedDecayFunction_natCast, Nat.cast_add, Nat.cast_one]
      exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
        (rpow_le_rpow (by positivity) (le_add_of_nonneg_right zero_le_one) (sub_nonneg.mpr hp))
    _ ≤ |K| * C * stretchedPower c₀ α (k - p₀ + (1 - α)) (l + 1) * a := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_strict_tail hc' x hx D l hl) ha.le
    _ = |K| * C * stretchedPower c α (k - p + (1 - α)) (l + 1) := by
      have h := stretchedPower_mul k (Nat.succ_pos l) c₀ c α p₀ p
      rw [Nat.cast_succ] at h
      unfold a
      rw [mul_assoc, h]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (stretchedPower_pos (by positivity) _ _ _).le

end ManyBody
