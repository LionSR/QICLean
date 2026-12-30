/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.CycleTangent
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# A sequence of cycles realizing the limiting coefficient

Choose the next larger even half-length above `k/(1+c)`. The cycle
then has linearly many vertices and its excess is at least
`c/(k+2(1+c))`. Both the lower estimate and the tangent upper
estimate have leading constant `c`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Real

variable {k : ℕ}

/-- Index `m` for a staircase on `4m+1` sites. -/
noncomputable def cycleSize (k : ℕ) : ℕ :=
  ⌊k / (2 * (1 + cycleConstant))⌋₊ + 1

theorem cycleSize_pos (k : ℕ) : 0 < cycleSize k := Nat.succ_pos _

theorem cycleSize_bounds (k : ℕ) :
    k < (2 * (cycleSize k : ℝ)) * (1 + cycleConstant) ∧
    (2 * (cycleSize k : ℝ)) * (1 + cycleConstant) ≤ k + 2 * (1 + cycleConstant) := by
  have hc := cycleConstant_pos
  let b := 2 * (1 + cycleConstant)
  have hb : 0 < b := by unfold b; positivity
  have hl := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one ((k : ℝ) / b))
  have hu := (le_div_iff₀ hb).mp (Nat.floor_le (by positivity : 0 ≤ (k : ℝ) / b))
  unfold cycleSize
  rw [Nat.cast_add, Nat.cast_one]
  unfold b at hl hu
  constructor <;> linarith

/-- Quantitative lower bound for the excess on the chosen staircase. -/
theorem cycleExcess_lower (k : ℕ) :
    cycleConstant / (k + 2 * (1 + cycleConstant)) ≤ cycleExcess (2 * cycleSize k) k := by
  have hc := cycleConstant_pos
  have hm := cycleSize_pos k
  let p := 2 * (cycleSize k : ℝ)
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨hl, hu⟩ := cycleSize_bounds k
  have hx : (1 + 1 / p) ^ k ≤ exp (1 + cycleConstant) := by
    refine (pow_le_pow_left₀ (by positivity) (show 1 + 1 / p ≤ exp (1 / p) by
      rw [add_comm]; exact add_one_le_exp _) k).trans ?_
    rw [← exp_natCast_mul, exp_le_exp, ← div_eq_mul_one_div, div_le_iff₀' hp]
    exact hl.le
  unfold cycleExcess
  push_cast
  change _ ≤ 1 / (p * (1 + (1 + 1 / p) ^ k))
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans ?_ hu
  change _ ≤ p * (1 + cycleConstant)
  rw [mul_left_comm, mul_add cycleConstant, mul_one, add_comm cycleConstant]
  exact mul_le_mul_of_nonneg_left (by
    linarith [(mul_le_mul_of_nonneg_left hx hc.le).trans_eq cycleConstant_eq]) hp.le

theorem tendsto_cycleTangent : Tendsto cycleTangent atTop (𝓝 cycleConstant) := by
  have he : 1 / exp (1 + cycleConstant) = cycleConstant :=
    (div_eq_iff (exp_pos _).ne').mpr cycleConstant_eq.symm
  simpa only [he] using! (tendsto_const_nhds (x := (1 : ℝ))).div
    (tendsto_one_add_div_pow_exp (1 + cycleConstant)) (exp_pos _).ne'

theorem tendsto_cycle_lower :
    Tendsto (fun k : ℕ ↦ k * (cycleConstant / (k + 2 * (1 + cycleConstant))))
      atTop (𝓝 cycleConstant) := by
  let d := 2 * (1 + cycleConstant)
  have hs := cycleConstant_pos
  have hd : 0 < d := by unfold d; positivity
  have hz : Tendsto (fun k : ℕ ↦ d * cycleConstant / (k + d)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun _ ↦ le_add_of_nonneg_right hd.le) tendsto_natCast_atTop_atTop)
  have h := (tendsto_const_nhds (x := cycleConstant)).sub hz
  rw [sub_zero] at h
  refine h.congr fun k ↦ ?_
  change cycleConstant - d * cycleConstant / (k + d) = (k : ℝ) * (cycleConstant / (k + d))
  field_simp
  ring

end Real
