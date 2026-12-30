/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.SlopeRatio
public import QICLean.Analysis.Real.PowerMeanLimit

/-!
# Exact leading factor on a fixed ring

At even half-length the factor is the reciprocal half-length.
At odd half-length it is the reciprocal of twice the weighted
geometric mean of the two group sizes.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Real

variable {m p : ℕ}

/-- Leading prefactor of the odd-cycle loss.
Here `m` is the smaller of the two alternating group sizes. -/
noncomputable def cyclePrefactor (p : ℕ) : ℝ :=
  if p % 2 = 0 then 1 / (p : ℝ) else
    let m := p / 2
    exp (m / (2 * (m : ℝ) + 1) * log (cycleRatio m)) / (2 * (m + 1 : ℝ))

theorem cyclePrefactor_pos (hp : 2 ≤ p) : 0 < cyclePrefactor p := by
  have : 0 < p := by omega
  unfold cyclePrefactor
  split
  · positivity
  dsimp
  positivity

theorem tendsto_slopeMean_pow (m : ℕ) :
    Tendsto (fun k : ℕ ↦ slopeMean m k ^ k) atTop
      (𝓝 (exp (m / (2 * (m : ℝ) + 1) * log (cycleRatio m)))) :=
  tendsto_exp_mixture_pow _ _

private theorem tendsto_scaled_matching (hm : 0 < m) :
    let H := cycleRatio (2 * m + 1)
    let Z := exp (m / (2 * (m : ℝ) + 1) * log (cycleRatio m))
    Tendsto (fun k : ℕ ↦ 1 / (2 * (H ^ k * cycleLoss (2 * m + 1) k)))
      atTop (𝓝 ((m + 1 : ℝ) / Z)) := by
  intro H Z
  have hZ : 0 < Z := exp_pos _
  have hH : 1 < H := cycleRatio_gt_one (by omega)
  have h₀ (a : ℝ) :
      Tendsto (fun k : ℕ ↦ ((m : ℝ) + 1) / slopeMean m k ^ k + a / H ^ k)
        atTop (𝓝 ((m + 1 : ℝ) / Z)) := by
    have hs := (tendsto_const_nhds (x := (m : ℝ) + 1)).div (tendsto_slopeMean_pow m) hZ.ne'
    simpa only [add_zero, Pi.div_apply] using! hs.add
      ((tendsto_const_nhds (x := a)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hH))
  have hs (k : ℕ) (hk : 0 < k) :
      let M := 1 / (2 * (H ^ k * cycleLoss (2 * m + 1) k))
      (m + 1 : ℝ) / slopeMean m k ^ k + m / H ^ k ≤ M ∧
        M ≤ (m + 1 : ℝ) / slopeMean m k ^ k + (m + 1 : ℝ) / H ^ k := by
    obtain ⟨q⟩ := exists_oddSlopes hm hk
    have he : 1 / (2 * (H ^ k * cycleLoss (2 * m + 1) k)) = q.matched / H ^ k := by
      rw [cycleLoss_odd hm hk q, OddSlopes.excess]
      have := q.matched_pos
      have : 0 < H := zero_lt_one.trans hH
      field_simp
    rw [he]
    exact q.scaled_matched hm hk
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (h₀ m) (h₀ (m + 1))
    ((eventually_gt_atTop 0).mono fun k hk ↦ (hs k hk).1)
    ((eventually_gt_atTop 0).mono fun k hk ↦ (hs k hk).2)

theorem tendsto_scaled_odd_cycle (hm : 0 < m) :
    Tendsto (fun k : ℕ ↦ cycleRatio (2 * m + 1) ^ k * cycleLoss (2 * m + 1) k) atTop
      (𝓝 (exp (m / (2 * (m : ℝ) + 1) * log (cycleRatio m)) / (2 * (m + 1 : ℝ)))) := by
  have h := ((tendsto_scaled_matching hm).inv₀ (by positivity)).div_const 2
  rw [inv_div, ← div_mul_eq_div_div, mul_comm (_ + (1 : ℝ))] at h
  refine h.congr fun k ↦ ?_
  rw [one_div, inv_inv]
  ring

theorem tendsto_scaled_even_cycle (hm : 0 < m) :
    Tendsto (fun k : ℕ ↦ cycleRatio (2 * m) ^ k * cycleLoss (2 * m) k) atTop
      (𝓝 (1 / ((2 * m : ℕ) : ℝ))) := by
  let h := cycleRatio (2 * m)
  have hh : 1 < h := cycleRatio_gt_one (by omega)
  have hz : Tendsto (fun k : ℕ ↦ 1 / h ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hh)
  have hs : Tendsto (fun k : ℕ ↦ 1 / h ^ k + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using hz.add_const 1
  have hm' : 0 < ((2 * m : ℕ) : ℝ) := by positivity
  have h₀ := (tendsto_const_nhds (x := (1 : ℝ))).div (hs.const_mul ((2 * m : ℕ) : ℝ))
    (by positivity)
  rw [mul_one] at h₀
  refine h₀.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [cycleLoss_even hm hk]
  change 1 / (((2 * m : ℕ) : ℝ) * (1 / h ^ k + 1)) =
    h ^ k * (1 / (((2 * m : ℕ) : ℝ) * (1 + h ^ k)))
  have : 0 < h := zero_lt_one.trans hh
  field_simp

/-- **Fixed ring asymptotic.** Both the exponential base and its
multiplicative prefactor are sharp. -/
theorem tendsto_scaled_cycleLoss (hp : 2 ≤ p) :
    Tendsto (fun k : ℕ ↦ cycleRatio p ^ k * cycleLoss p k) atTop (𝓝 (cyclePrefactor p)) := by
  let m := p / 2
  have hm : 0 < m := by unfold m; omega
  by_cases he : p = 2 * m
  · rw [he, cyclePrefactor, ite_eq_left (by omega)]
    exact tendsto_scaled_even_cycle hm
  rw [show p = 2 * m + 1 by unfold m at *; omega, cyclePrefactor, ite_eq_right (by omega),
    show (2 * m + 1) / 2 = m by omega]
  exact tendsto_scaled_odd_cycle hm

end Real
