/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.PowerTail
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-sided estimates and limits for power tails

Telescoping bounds one lattice step apart give the exact coefficient.
The comparison also applies to any convergent sequence of prefactors.
-/

@[expose] public section

open Filter Topology Finset

namespace Real

/-- The converse one-step estimate, using the other endpoint. -/
theorem sub_le_inv_rpow_succ {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    1 / (q * x ^ q) - 1 / (q * (x + 1) ^ q) ≤ 1 / x ^ (q + 1) := by
  have hy : 0 < x + 1 := by positivity
  have hs : -(1 / x) ≤ log (x / (x + 1)) := by
    have h := log_le_sub_one_of_pos (div_pos hy hx)
    rw [log_div hy.ne' hx.ne'] at h
    rw [log_div hx.ne' hy.ne']
    linarith [show (x + 1) / x = 1 + 1 / x by field_simp]
  have h : -(q / x) + 1 ≤ x ^ q / (x + 1) ^ q := by
    rw [← div_rpow hx.le hy.le, rpow_def_of_pos (div_pos hx hy)]
    apply le_trans _ (add_one_le_exp _)
    rw [div_eq_mul_one_div, mul_comm q, ← neg_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hs hq.le) _
  rw [rpow_add hx, rpow_one]
  have h₁ := rpow_pos_of_pos hx q
  have h₂ := rpow_pos_of_pos hy q
  field_simp at h ⊢
  linarith

variable {q : ℝ}

private noncomputable def w (q : ℝ) (r : ℕ) := 1 / ((r : ℝ) + 1) ^ (q + 1)

private theorem w_pos (q : ℝ) (r : ℕ) : 0 < w q r := by unfold w; positivity

private theorem summable_w_iff : Summable (w q) ↔ 0 < q := by
  have h := summable_one_div_nat_add_rpow 1 (q + 1)
  simp_rw [show ∀ n : ℕ, |(n : ℝ) + 1| = n + 1 from fun n ↦ abs_of_pos (by positivity)] at h
  exact h.trans (by constructor <;> intro <;> linarith)

private theorem tendsto_inv_shift (hq : 0 < q) (a : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 / (q * ((n : ℝ) + a) ^ q)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (((tendsto_rpow_atTop hq).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop hq)

/-- Integral comparison with the endpoints visible, for every real exponent. -/
theorem inv_power_tail_bounds (hq : 0 < q) (l : ℕ) :
    1 / (q * ((l : ℝ) + 2) ^ q) ≤
      (∑' n : ℕ, 1 / (((n + (l + 1) : ℕ) : ℝ) + 1) ^ (q + 1)) ∧
    (∑' n : ℕ, 1 / (((n + (l + 1) : ℕ) : ℝ) + 1) ^ (q + 1)) ≤
      1 / (q * ((l : ℝ) + 1) ^ q) := by
  have ht := ((summable_nat_add_iff (l + 1)).mpr (summable_w_iff.mpr hq)).hasSum.tendsto_sum_nat
  let f := fun k n : ℕ ↦ 1 / (q * ((n : ℝ) + ((l : ℝ) + k)) ^ q)
  have hlim (k : ℕ) : Tendsto (fun n ↦ ∑ i ∈ range n, (f k i - f k (i + 1))) atTop
      (𝓝 (1 / (q * ((l : ℝ) + k) ^ q))) := by
    simp_rw [sum_range_sub', f, Nat.cast_zero, zero_add]
    simpa only [sub_zero] using
      (tendsto_inv_shift hq ((l : ℝ) + k)).const_sub (1 / (q * ((l : ℝ) + k) ^ q))
  have h₁ := hlim 1
  have h₂ := hlim 2
  rw [Nat.cast_one] at h₁
  rw [Nat.cast_ofNat] at h₂
  constructor
  · refine le_of_tendsto_of_tendsto' h₂ ht fun n ↦ sum_le_sum fun i _ ↦ ?_
    simpa only [f, w, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two,
      add_left_comm (1 : ℝ), add_comm (1 : ℝ) 2] using
      sub_le_inv_rpow_succ hq (by positivity : 0 < (i : ℝ) + (l + 2 : ℝ))
  · refine le_of_tendsto_of_tendsto' ht h₁ fun n ↦ sum_le_sum fun i _ ↦ ?_
    simp only [f, w, Nat.cast_add, Nat.cast_one]
    rw [show (i : ℝ) + 1 + (l + 1 : ℝ) = (i : ℝ) + (l + 1 : ℝ) + 1 by ring]
    exact inv_rpow_succ_le_sub hq (by positivity)

/-- Leading constant of the discrete inverse-power tail. -/
theorem tendsto_inv_power_tail (hq : 0 < q) :
    Tendsto (fun l : ℕ ↦ ((l : ℝ) + 1) ^ q *
      ∑' n : ℕ, 1 / (((n + (l + 1) : ℕ) : ℝ) + 1) ^ (q + 1)) atTop (𝓝 (1 / q)) := by
  have ht := (((tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_natCast_div_add_atTop (1 : ℝ))).rpow_const (p := q) (.inl one_ne_zero)).div_const q
  simp only [one_rpow, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_ ?_
  · intro l
    dsimp only
    rw [div_rpow (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_left (inv_power_tail_bounds hq l).1
      (by positivity : 0 ≤ ((l : ℝ) + 1) ^ q) using 1
    ring
  · intro l
    apply le_trans (mul_le_mul_of_nonneg_left (inv_power_tail_bounds hq l).2
      (by positivity : 0 ≤ ((l : ℝ) + 1) ^ q))
    exact le_of_eq (by field_simp)

variable {a : ℕ → ℝ} {c : ℝ}

private theorem summable_mul_w (ha : Tendsto a atTop (𝓝 c)) (hq : 0 < q) :
    Summable (fun n ↦ a n * w q n) := by
  apply ((summable_w_iff.mpr hq).mul_left (|c| + 1)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ha.abs.eventually_le_const (by linarith : |c| < |c| + 1)] with n hn
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (w_pos _ _)]
  exact mul_le_mul_of_nonneg_right hn (w_pos _ _).le

/-- Threshold for power summability with a strictly positive limiting prefactor. -/
theorem summable_mul_inv_power_iff (ha : Tendsto a atTop (𝓝 c)) (hc : 0 < c) (q : ℝ) :
    Summable (fun n ↦ a n * (1 / ((n : ℝ) + 1) ^ (q + 1))) ↔ 0 < q := by
  refine ⟨fun h ↦ ?_, summable_mul_w ha⟩
  have hp : 0 < c / 2 := by positivity
  apply summable_w_iff.mp
  apply (summable_mul_left_iff hp.ne').mp
  apply h.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ha.eventually_const_le (half_lt_self hc)] with n hn
  rw [norm_eq_abs, abs_of_pos (mul_pos hp (w_pos _ _))]
  exact mul_le_mul_of_nonneg_right hn (w_pos _ _).le

/-- A decaying power multiplied by a convergent sequence has the same
relative leading coefficient in its tail sum. The limit may be zero. -/
theorem tendsto_mul_inv_power_tail (ha : Tendsto a atTop (𝓝 c)) (hq : 0 < q) :
    Tendsto (fun l : ℕ ↦ ((l : ℝ) + 1) ^ q * ∑' n : ℕ,
      a (n + (l + 1)) * (1 / (((n + (l + 1) : ℕ) : ℝ) + 1) ^ (q + 1)))
      atTop (𝓝 (c / q)) := by
  have h₁ (l : ℕ) := (summable_nat_add_iff (l + 1)).mpr (summable_w_iff.mpr hq)
  have h₂ (l : ℕ) := (summable_nat_add_iff (l + 1)).mpr (summable_mul_w ha hq)
  have ht (z : ℝ) : Tendsto (fun l : ℕ ↦ ((l : ℝ) + 1) ^ q *
      ∑' n : ℕ, z * w q (n + (l + 1))) atTop (𝓝 (z / q)) := by
    have h := (tendsto_inv_power_tail hq).const_mul z
    rw [← mul_div_assoc, mul_one] at h
    refine h.congr fun l ↦ ?_
    rw [(h₁ l).tsum_mul_left, mul_left_comm]
    rfl
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨z, hbz, hzc⟩ := exists_between ((lt_div_iff₀ hq).mp hb)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.eventually_const_le hzc)
    filter_upwards [eventually_ge_atTop N, (ht z).eventually
      (lt_mem_nhds ((lt_div_iff₀ hq).mpr hbz))] with l hl hb'
    refine lt_of_lt_of_le hb' (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact ((h₁ l).mul_left z).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_right (hN _ (by omega)) (w_pos _ _).le) (h₂ l)
  · obtain ⟨z, hcz, hzb⟩ := exists_between ((div_lt_iff₀ hq).mp hb)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.eventually_le_const hcz)
    filter_upwards [eventually_ge_atTop N, (ht z).eventually
      (gt_mem_nhds ((div_lt_iff₀ hq).mpr hzb))] with l hl hb'
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) hb'
    exact (h₂ l).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_right (hN _ (by omega)) (w_pos _ _).le) ((h₁ l).mul_left z)

end Real
