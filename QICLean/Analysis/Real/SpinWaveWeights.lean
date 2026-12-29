/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.SincBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sine weights for centered intervals

The free boundary condition at the end of an interval of `n` sites gives the angle
`t = π / (2 n)`. On successive pairs of sites at distance `m / 2` from the center,
divide the first odd sine mode by the linear profile `m`. The resulting weights
`weight t m` solve a weighted difference equation. The estimates below also control a
perturbation of each edge coefficient by the excess mass at its ends.
The same summation by endpoints gives the sharp path inequality used to
test the criterion on the ferromagnet.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace ProjectionGeometry.SpinWave

/-- The ratio of the first odd mode to the linear function at distance `m / 2`. -/
def weight (t m : ℝ) : ℝ := sin (m * t) / m

/-- Half of the product of two consecutive radii in units of half a lattice spacing. -/
def conductance (m : ℝ) : ℝ := m * (m + 2) / 2

/-- Coefficient for the contribution of the excess masses at the ends of the edge. -/
def penalty (m : ℝ) : ℝ := min 9 (9 * (m + 2) / (4 * m - 2))

private def flux (t m : ℝ) : ℝ := conductance m * (weight t m - weight t (m + 2))

private def cost (t m : ℝ) : ℝ :=
  conductance m / 2 * penalty m * (weight t m - weight t (m + 2)) ^ 2

variable {m n t : ℝ}

theorem weight_pos (hm : 0 < m) (hmn : m ≤ n) (ht : n * t = π / 2) : 0 < weight t m := by
  have ht0 : 0 < t := pos_of_mul_pos_right (ht.symm ▸ (by positivity : 0 < π / 2))
    (hm.le.trans hmn)
  exact div_pos (sin_pos_of_pos_of_lt_pi (mul_pos hm ht0)
    ((mul_le_mul_of_nonneg_right hmn ht0.le).trans_lt (by linarith [pi_pos]))) hm

theorem weight_step_le (hm : 0 < m) (hmn : m + 2 ≤ n) (ht : n * t = π / 2) :
    weight t (m + 2) ≤ weight t m := by
  have ht0 : 0 < t := pos_of_mul_pos_right (show 0 < n * t by rw [ht]; positivity) (by linarith)
  exact sin_mul_div_antitone hm (by linarith) ht0.le
    ((mul_le_mul_of_nonneg_right hmn ht0.le).trans (by linarith [pi_pos]))

theorem threshold_eq (ht : n * t = π / 2) : 1 - cos (π / n) = 2 * sin t ^ 2 := by
  have hn : n ≠ 0 := by intro h; rw [h, zero_mul] at ht; linarith [pi_pos]
  rw [(div_eq_iff hn).mpr (show π = 2 * t * n by linarith), cos_two_mul']
  linarith [sin_sq_add_cos_sq t]

theorem threshold_bound (hn : 0 < n) (ht : n * t = π / 2) : 2 * sin t ^ 2 * n ^ 2 ≤ 5 := by
  have ht0 : 0 < t := pos_of_mul_pos_right (show 0 < n * t by rw [ht]; positivity) hn.le
  calc
    _ ≤ 2 * t ^ 2 * n ^ 2 := by
      rw [← sq_abs (sin t)]
      gcongr
      exact abs_sin_le_abs.trans (abs_of_pos ht0).le
    _ = π ^ 2 / 2 := by nlinarith [congrArg (fun x : ℝ ↦ x ^ 2) ht]
    _ ≤ 5 := by nlinarith [pi_lt_d2, pi_pos]

private theorem flux_eq (t m : ℝ) :
    flux t m = ((m + 2) * sin (m * t) - m * sin ((m + 2) * t)) / 2 := by
  by_cases h : m = 0
  · simp [flux, conductance, h]
  by_cases h' : m + 2 = 0
  · simp [flux, conductance, h']
  unfold flux conductance weight
  field_simp

private theorem flux_sub (t m : ℝ) :
    flux t m - flux t (m - 2) = 2 * sin t ^ 2 * m ^ 2 * weight t m := by
  have h := sin_add_sin ((m + 2) * t) ((m - 2) * t)
  rw [show ((m + 2) * t + (m - 2) * t) / 2 = m * t by ring,
    show ((m + 2) * t - (m - 2) * t) / 2 = 2 * t by ring, cos_two_mul'] at h
  rw [flux_eq, flux_eq, sub_add_cancel]
  by_cases hm : m = 0
  · simp [hm]
  rw [show 2 * sin t ^ 2 * m ^ 2 * weight t m =
      2 * sin t ^ 2 * m * sin (m * t) by unfold weight; field_simp]
  apply (mul_right_injective₀ (by norm_num : (2 : ℝ) ≠ 0))
  linear_combination -m * h - 2 * m * sin (m * t) * sin_sq_add_cos_sq t

private theorem flux_last (ht : (m + 1) * t = π / 2) :
    flux t m = m * weight t m := by
  have h : sin ((m + 2) * t) = sin (m * t) := by
    rw [show (m + 2) * t = π - m * t by linarith, sin_pi_sub]
  rw [flux_eq, h]
  by_cases hm : m = 0
  · simp [hm]
  unfold weight
  field_simp
  ring

private theorem initial {m : ℝ} (hm : m = 1 ∨ m = 2) (t : ℝ) :
    flux t (m - 2) = 0 ∧ cost t (m - 2) = 0 := by
  rcases hm with rfl | rfl <;> norm_num [flux, cost, conductance, weight]

private theorem penalty_bound {m : ℝ} :
    penalty m ≤ 9 * (m + 2) / (4 * m - 2) := min_le_right _ _

private theorem penalty_nonneg (hm : 1 ≤ m) : 0 ≤ penalty m :=
  le_min (by norm_num) (div_nonneg (by linarith) (by linarith))

private theorem left_cost (hm : 3 ≤ m) (hmn : m + 1 ≤ n) (ht : n * t = π / 2) :
    cost t (m - 2) ≤ (m - 2) * m / 4 * (9 * m / (4 * m - 10)) *
      (21 / 16 * sin t * m / n * weight t m) ^ 2 := by
  have h := (sin_weight_step_bounds (show 1 ≤ m - 2 by linarith)
    (by linarith : m - 2 + 2 ≤ n) (by linarith) ht).2
  rw [sub_add_cancel] at h
  unfold cost conductance
  rw [sub_add_cancel, div_div]
  have hm' : 1 ≤ m - 2 := by linarith
  have he := weight_step_le (show 0 < m - 2 by linarith)
    (by linarith : m - 2 + 2 ≤ n) ht
  rw [sub_add_cancel] at he
  have hp := penalty_bound (m := m - 2)
  rw [sub_add_cancel, show 4 * (m - 2) - 2 = 4 * m - 10 by ring] at hp
  have hpo := penalty_nonneg hm'
  have hmp : 0 < m := by linarith
  have hmp' : 0 < m - 2 := by linarith
  have hq := sub_nonneg.mpr he
  have hq' := hpo.trans hp
  norm_num
  gcongr
  exact h


private def unitCost (t m n : ℝ) :=
  (63 / 64) ^ 2 * (2 * sin t ^ 2 * m * weight t m ^ 2 / n ^ 2)

private def left (m : ℝ) := (m - 2) * m ^ 3 / (2 * m - 5)

private def right (m : ℝ) := (m + 2) ^ 2 * (m + 1) ^ 2 / (2 * m - 1)

private theorem cost_prev_le (hm : m = 2 ∨ 3 ≤ m) (hmn : m + 1 ≤ n) (ht : n * t = π / 2) :
    cost t (m - 2) ≤ left m * unitCost t m n := by
  rcases hm with rfl | hm
  · rw [(initial (.inr rfl) t).2]
    simp [left]
  apply (left_cost hm hmn ht).trans_eq
  have h1 : 0 < 2 * m - 5 := by linarith
  have hn : 0 < n := by linarith
  unfold left unitCost
  rw [show 4 * m - 10 = 2 * (2 * m - 5) by ring]
  field_simp
  ring

private theorem cost_le (hm : 1 ≤ m) (hmn : m + 3 ≤ n) (ht : n * t = π / 2) :
    cost t m ≤ right m * unitCost t m n := by
  have hmp : 0 < m := by linarith
  have hnp : 0 < n := by linarith
  have h1 : 0 < 2 * m - 1 := by linarith
  have hp := penalty_bound (m := m)
  have hp' := (penalty_nonneg hm).trans hp
  have hw := sub_nonneg.mpr (weight_step_le hmp (by linarith : m + 2 ≤ n) ht)
  calc
    _ ≤ m * (m + 2) / 2 / 2 * (9 * (m + 2) / (4 * m - 2)) *
        (21 / 16 * sin t * (m + 1) / n * weight t m) ^ 2 := by
      unfold cost conductance
      gcongr
      exact (sin_weight_step_bounds hm (by linarith : m + 2 ≤ n) (by linarith) ht).1
    _ = _ := by
      unfold right unitCost
      rw [show 4 * m - 2 = 2 * (2 * m - 1) by ring]
      field_simp
      ring

private theorem left_add_right (hm : m = 2 ∨ 3 ≤ m) : left m + right m + 1 ≤ m * (m + 3) ^ 2 := by
  rcases hm with rfl | hm
  · norm_num [left, right]
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hm
  rw [← sub_nonneg, show (3 + x) * (3 + x + 3) ^ 2 - (left (3 + x) + right (3 + x) + 1) =
    (10 * x ^ 4 + 91 * x ^ 3 + 238 * x ^ 2 + 160 * x) / ((2 * x + 1) * (2 * x + 5)) by
      unfold left right
      rw [show 2 * (3 + x) - 5 = 2 * x + 1 by ring,
        show 2 * (3 + x) - 1 = 2 * x + 5 by ring]
      field_simp
      ring]
  positivity

private theorem left_last (hm : m = 2 ∨ 3 ≤ m) : left m + 1 ≤ m * (m + 1) ^ 2 := by
  rcases hm with rfl | hm
  · norm_num [left]
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hm
  rw [← sub_nonneg, show (3 + x) * (3 + x + 1) ^ 2 - (left (3 + x) + 1) =
    (x ^ 4 + 13 * x ^ 3 + 55 * x ^ 2 + 80 * x + 20) / (2 * x + 1) by
      unfold left
      rw [show 2 * (3 + x) - 5 = 2 * x + 1 by ring]
      field_simp
      ring]
  positivity

private theorem reserve {p : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n) (ht : n * t = π / 2)
    (hp : p ≤ m * n ^ 2 * unitCost t m n) :
    p + 2 * sin t ^ 2 / (36 * n ^ 2) * m ^ 2 ≤ 2 * sin t ^ 2 * m ^ 2 * weight t m ^ 2 := by
  have hn : 0 < n := by linarith
  have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_right (by rw [ht]; positivity) hn
  have hw : 1 / n ≤ weight t m := by
    have h := sin_mul_div_antitone (show 0 < m by linarith) hmn ht0 (by linarith [pi_pos])
    rwa [ht, sin_pi_div_two] at h
  have he : m * n ^ 2 * unitCost t m n =
      (63 / 64) ^ 2 * (2 * sin t ^ 2 * m ^ 2 * weight t m ^ 2) := by
    unfold unitCost
    field_simp
  rw [he] at hp
  have h : 2 * sin t ^ 2 / (36 * n ^ 2) * m ^ 2 ≤
      (2 * sin t ^ 2 * m ^ 2 * weight t m ^ 2) / 36 := by
    rw [show 2 * sin t ^ 2 / (36 * n ^ 2) * m ^ 2 =
      (2 * sin t ^ 2 * m ^ 2 * (1 / n) ^ 2) / 36 by ring]
    gcongr
  linarith only [hp, h, show 0 ≤ 2 * sin t ^ 2 * m ^ 2 * weight t m ^ 2 by positivity]

private theorem cost_one (hn : 4 ≤ n) (ht : n * t = π / 2) :
    cost t 1 ≤ 1 * n ^ 2 * unitCost t 1 n := by
  have hn0 : 0 < n := by linarith
  have ht0 : 0 < t := pos_of_mul_pos_right (show 0 < n * t by rw [ht]; positivity) hn0.le
  have ht1 : t ≤ π / 8 := by nlinarith
  have h6 : 6 * sin t ^ 2 ≤ 15 / 16 := by
    have h1 := abs_sin_le_abs.trans (abs_of_pos ht0).le
    have h2 : |sin t| ≤ 3.15 / 8 := h1.trans (ht1.trans (by linarith [pi_lt_d2]))
    nlinarith [sq_abs (sin t), abs_nonneg (sin t)]
  rw [show 1 * n ^ 2 * unitCost t 1 n = (63 / 64) ^ 2 * (2 * sin t ^ 4) by
    unfold unitCost weight
    field_simp]
  norm_num [cost, penalty, conductance, weight, sin_three_mul, min_eq_left]
  linarith only [mul_le_mul_of_nonneg_right h6 (show 0 ≤ sin t ^ 4 by positivity),
    show 0 ≤ sin t ^ 4 by positivity]

private theorem cost_sum_le (hm : m = 1 ∨ m = 2 ∨ 3 ≤ m) (hmn : m + 3 ≤ n)
    (ht : n * t = π / 2) :
    cost t (m - 2) + cost t m + 2 * sin t ^ 2 / (36 * n ^ 2) * m ^ 2 ≤
      2 * sin t ^ 2 * m ^ 2 * weight t m ^ 2 := by
  have hm0 : 1 ≤ m := by rcases hm with rfl | rfl | h <;> linarith
  apply reserve hm0 (by linarith) ht
  rcases hm with rfl | hm
  · rw [(initial (.inl rfl) t).2, zero_add]
    exact cost_one (by linarith) ht
  refine (add_le_add (cost_prev_le hm (by linarith) ht) (cost_le hm0 hmn ht)).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by unfold unitCost; positivity)
  apply (show left m + right m ≤ m * (m + 3) ^ 2 by linarith [left_add_right hm]).trans
  gcongr

private theorem cost_last_le (hm : m = 2 ∨ 3 ≤ m) (ht : (m + 1) * t = π / 2) :
    cost t (m - 2) + 2 * sin t ^ 2 / (36 * (m + 1) ^ 2) * m ^ 2 ≤
      2 * sin t ^ 2 * m ^ 2 * weight t m ^ 2 := by
  have hm0 : 1 ≤ m := by rcases hm with rfl | h <;> linarith
  apply reserve hm0 (by linarith) ht
  exact (cost_prev_le hm le_rfl ht).trans
    (mul_le_mul_of_nonneg_right (by linarith [left_last hm]) (by unfold unitCost; positivity))

private theorem sum_by_ends (L R : ℕ → ℝ) (l : ℕ) (hL : L 0 = 0) :
    ∑ i ∈ range l, (R i + L (i + 1)) = (∑ i ∈ range l, (L i + R i)) + L l := by
  rw [sum_add_distrib, sum_add_distrib]
  have h := sum_range_succ' L l
  rw [sum_range_succ, hL, add_zero] at h
  linarith

/-- **Dirichlet path inequality.** The first sine mode is positive at interior
sites, so weighted Young inequalities on consecutive pairs telescope. -/
theorem path_mode_le_cos (a : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ range (k - 1), a i * a (i + 1) ≤
      cos (π / (k + 1)) * ∑ i ∈ range k, a i ^ 2 := by
  obtain _ | l := k
  · omega
  let θ := π / ((l + 1 : ℕ) + 1 : ℝ)
  let s (i : ℕ) := sin (i * θ)
  have hθ : ((l + 2 : ℕ) : ℝ) * θ = π := by
    unfold θ
    push_cast
    rw [show (l : ℝ) + 2 = l + 1 + 1 by ring]
    field_simp
  have hs (i : ℕ) (hi : i ≤ l) : 0 < s (i + 1) := by
    have ht : 0 < θ := by unfold θ; positivity
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [← hθ]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) ht
  let L (i : ℕ) := s i / s (i + 1) * a i ^ 2
  let R (i : ℕ) := s (i + 2) / s (i + 1) * a i ^ 2
  have hL : L 0 = 0 := by simp [L, s]
  have hR : R l = 0 := by
    unfold R s
    rw [hθ, sin_pi, zero_div, zero_mul]
  have hrow (i : ℕ) (hi : i ∈ range (l + 1)) :
      L i + R i = 2 * cos θ * a i ^ 2 := by
    have h1 : s i + s (i + 2) = 2 * s (i + 1) * cos θ := by
      unfold s
      rw [add_comm, sin_add_sin]
      push_cast
      rw [show ((i + 2) * θ + i * θ) / 2 = (i + 1) * θ by ring,
        show ((i + 2) * θ - i * θ) / 2 = θ by ring]
    unfold L R
    rw [← add_mul, ← add_div, h1]
    have h2 := hs i (Nat.le_of_lt_succ (mem_range.mp hi))
    field_simp
  have hedge (i : ℕ) (hi : i ∈ range l) :
      2 * (a i * a (i + 1)) ≤ R i + L (i + 1) := by
    have h1 := hs i (mem_range.mp hi).le
    have h2 := hs (i + 1) (mem_range.mp hi)
    unfold L R
    field_simp
    linarith only [sq_nonneg (s (i + 2) * a i - s (i + 1) * a (i + 1))]
  have h := sum_le_sum hedge
  rw [← mul_sum, sum_by_ends L R l hL, show L l = L l + R l by rw [hR, add_zero],
    ← sum_range_succ (fun i ↦ L i + R i), sum_congr rfl hrow, ← mul_sum, mul_assoc] at h
  exact le_of_mul_le_mul_left h (by norm_num)

/-- **Energy of the sampled sine mode.** The edge joining `m` and `m+2` has
conductance `m(m+2)/2`, and can pay an additional
`m(m+2) τ(m) (Y_m + Y_{m+2})/4` if the mass at each `m` increases by `m² Y_m`.
Here `τ` is `penalty` and the last vertex has the additional potential `m`.
The positive remainder controls every mass excess, even at the threshold. -/
theorem weighted_energy_le (r : ℕ → ℝ) (Y : ℕ → ℝ) (e : ℝ) (l : ℕ)
    (h0 : r 0 = 1 ∨ r 0 = 2) (hstep : ∀ i, r (i + 1) = r i + 2)
    (hl : 2 ≤ r l) (ht : (r l + 1) * t = π / 2) (hY : ∀ i ≤ l, 0 ≤ Y i) :
    r l * weight t (r l) ^ 2 * e +
      ∑ i ∈ range l, (weight t (r i) - weight t (r (i + 1))) ^ 2 *
        (conductance (r i) * e + conductance (r i) / 2 * penalty (r i) * (Y i + Y (i + 1))) +
      2 * sin t ^ 2 / (36 * (r l + 1) ^ 2) * ∑ i ∈ range (l + 1), r i ^ 2 * Y i ≤
    2 * sin t ^ 2 * ∑ i ∈ range (l + 1), weight t (r i) ^ 2 * r i ^ 2 * (e + Y i) := by
  let L (i : ℕ) := -flux t (r i - 2) * weight t (r i) * e + cost t (r i - 2) * Y i
  let R (i : ℕ) := flux t (r i) * weight t (r i) * e + cost t (r i) * Y i
  have hL : L 0 = 0 := by simp [L, (initial h0 t).1, (initial h0 t).2]
  have edge (i : ℕ) :
      (weight t (r i) - weight t (r (i + 1))) ^ 2 *
        (conductance (r i) * e + conductance (r i) / 2 * penalty (r i) * (Y i + Y (i + 1))) =
      R i + L (i + 1) := by
    simp only [L, R, hstep, add_sub_cancel_right, flux, cost]
    ring
  have hr (i : ℕ) : r i = r 0 + 2 * i := by
    induction i with
    | zero => simp
    | succ i ih => rw [hstep, ih]; push_cast; ring
  have hcases (i : ℕ) : r i = 1 ∨ r i = 2 ∨ 3 ≤ r i := by
    cases i with
    | zero => tauto
    | succ i =>
      right; right
      rw [hstep, hr]
      rcases h0 with h | h <;> linarith [Nat.cast_nonneg (α := ℝ) i]
  have hrow (i : ℕ) (hi : i ∈ range l) :
      L i + R i + 2 * sin t ^ 2 / (36 * (r l + 1) ^ 2) * (r i ^ 2 * Y i) ≤
        2 * sin t ^ 2 * (weight t (r i) ^ 2 * r i ^ 2 * (e + Y i)) := by
    have hi' := mem_range.mp hi
    have hm : r i + 3 ≤ r l + 1 := by
      rw [hr i, hr l]
      have h : (i : ℝ) + 1 ≤ l := by exact_mod_cast hi'
      linarith
    have h := mul_le_mul_of_nonneg_right (cost_sum_le (hcases i) hm ht) (hY i hi'.le)
    unfold L R
    linear_combination h + weight t (r i) * e * flux_sub t (r i)
  have hfinal : r l * weight t (r l) ^ 2 * e + L l +
      2 * sin t ^ 2 / (36 * (r l + 1) ^ 2) * (r l ^ 2 * Y l) ≤
      2 * sin t ^ 2 * (weight t (r l) ^ 2 * r l ^ 2 * (e + Y l)) := by
    have hm := (hcases l).resolve_left (by linarith)
    have h := mul_le_mul_of_nonneg_right (cost_last_le hm ht) (hY l le_rfl)
    have h' := flux_sub t (r l)
    rw [flux_last ht] at h'
    unfold L
    linear_combination h + weight t (r l) * e * h'
  have hpart := sum_le_sum hrow
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hpart
  rw [sum_congr rfl (fun i _ ↦ edge i), sum_by_ends L R l hL, sum_range_succ, sum_range_succ]
  linarith only [hpart, hfinal]

/-- Coefficient of the eigenvalue in the lower estimate for a mass increment. -/
def correction (m e B : ℝ) : ℝ := 2 * B / m + (m - 1) * e

/-- The corresponding correction at the edge from `m` to `m+2`. -/
def edgeCorrection (m e B B' D : ℝ) : ℝ :=
  conductance m / 2 * (correction m e B + correction (m + 2) e B' - 4 * D / m)

private theorem edge_correction_le {e B B' D : ℝ} (hm : 1 ≤ m) (hmn : m + 2 ≤ n)
    (ht : n * t = π / 2) (he : 0 ≤ e) (hD : 0 ≤ D) (hB : B' = B + D) :
    flux t m * weight t m * correction m e B - weight t m ^ 2 * B' +
      (-flux t m * weight t (m + 2) * correction (m + 2) e B' + weight t (m + 2) ^ 2 * B') ≤
      (weight t m - weight t (m + 2)) ^ 2 * edgeCorrection m e B B' D := by
  have hm0 : 0 < m := by linarith
  have ht0 : 0 < t := pos_of_mul_pos_right (show 0 < n * t by rw [ht]; positivity) (by linarith)
  have hb := weight_pos (by linarith : 0 < m + 2) hmn ht
  have hstep := weight_step_le hm0 hmn ht
  have hratio : weight t m ≤ 3 * weight t (m + 2) := by
    have hsin : sin (m * t) ≤ sin ((m + 2) * t) := by
      have h := (mul_le_mul_of_nonneg_right hmn ht0.le).trans_eq ht
      apply monotoneOn_sin <;> first | constructor <;> nlinarith [pi_pos] | nlinarith
    have h1 : m * weight t m ≤ (m + 2) * weight t (m + 2) := by
      unfold weight
      rwa [mul_div_cancel₀ _ hm0.ne', mul_div_cancel₀ _ (by positivity)]
    apply le_of_mul_le_mul_left _ hm0
    linarith [mul_le_mul_of_nonneg_right hm hb.le]
  have h2 : 2 * (weight t m - weight t (m + 2)) ^ 2 ≤
      weight t m ^ 2 - weight t (m + 2) ^ 2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hstep) (sub_nonneg.mpr hratio)]
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (m + 2) / 2 * D by positivity)
  have h4 := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb.le hstep 2))
    (show 0 ≤ m * (m + 2) / 2 * e by positivity)
  rw [hB]
  unfold edgeCorrection flux conductance correction
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) h3 + h4

/-- **Cancellation of the eigenvalue corrections.** After summing by parts, the
error is at most the total mass plus one term at the final window. The latter
cancels against the energy subtracted in the variational estimate. -/
theorem weighted_correction_le (r B D : ℕ → ℝ) (e : ℝ) (l : ℕ)
    (h0 : r 0 = 1 ∨ r 0 = 2) (hstep : ∀ i, r (i + 1) = r i + 2)
    (hr : ∀ i, 1 ≤ r i) (hmono : Monotone r) (ht : (r l + 1) * t = π / 2)
    (he : 0 ≤ e) (hD : ∀ i, 0 ≤ D i) (hB0 : B 0 = 0)
    (hB : ∀ i ≤ l, B (i + 1) = B i + D i) (hl : r l * (r l - 1) * e ≤ 2 * D l) :
    2 * sin t ^ 2 *
        ∑ i ∈ range (l + 1), weight t (r i) ^ 2 * r i ^ 2 * correction (r i) e (B i) ≤
      (∑ i ∈ range (l + 1), weight t (r i) ^ 2 * D i) + weight t (r l) ^ 2 * B (l + 1) +
        ∑ i ∈ range l, (weight t (r i) - weight t (r (i + 1))) ^ 2 *
          edgeCorrection (r i) e (B i) (B (i + 1)) (D i) := by
  let L (i : ℕ) := -flux t (r i - 2) * weight t (r i) * correction (r i) e (B i) +
    weight t (r i) ^ 2 * B i
  let R (i : ℕ) := flux t (r i) * weight t (r i) * correction (r i) e (B i) -
    weight t (r i) ^ 2 * B (i + 1)
  have hL : L 0 = 0 := by simp [L, (initial h0 t).1, hB0]
  have edge (i : ℕ) (hi : i ∈ range l) :
      R i + L (i + 1) ≤ (weight t (r i) - weight t (r (i + 1))) ^ 2 *
        edgeCorrection (r i) e (B i) (B (i + 1)) (D i) := by
    have hi' := mem_range.mp hi
    have hmn : r i + 2 ≤ r l + 1 := by rw [← hstep]; linarith [hmono hi']
    simp only [L, R, hstep, add_sub_cancel_right]
    exact edge_correction_le (hr i) hmn ht he (hD i) (hB i hi'.le)
  have hR : R l ≤ weight t (r l) ^ 2 * B (l + 1) := by
    have hk := lt_of_lt_of_le zero_lt_one (hr l)
    have h1 : r l * correction (r l) e (B l) ≤ 2 * B (l + 1) := by
      rw [correction, mul_add, mul_div_cancel₀ _ hk.ne', hB l le_rfl]
      linarith
    unfold R
    rw [flux_last ht]
    linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (weight t (r l)))]
  have hrow (i : ℕ) (hi : i ∈ range (l + 1)) :
      2 * sin t ^ 2 * (weight t (r i) ^ 2 * r i ^ 2 * correction (r i) e (B i)) -
        weight t (r i) ^ 2 * D i = L i + R i := by
    unfold L R
    rw [hB i (Nat.le_of_lt_succ (mem_range.mp hi))]
    linear_combination -weight t (r i) * correction (r i) e (B i) * flux_sub t (r i)
  have h := sum_le_sum edge
  rw [sum_by_ends L R l hL] at h
  rw [add_assoc, ← sub_le_iff_le_add', mul_sum, ← sum_sub_distrib, sum_congr rfl hrow,
    sum_range_succ]
  linarith only [h, hR]

end ProjectionGeometry.SpinWave
