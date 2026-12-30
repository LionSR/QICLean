/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.LocalizationTime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Sharp inverse-power dynamics

The optimal error on open or periodic boxes has a fixed-time coefficient
and a nontrivial scaling limit at times of order `(l+1)^q`. The same
lower bounds apply to any larger class of Hamiltonians.
-/

@[expose] public section

open Real IntegerLattice Filter Topology

namespace ManyBody

variable {q b : ℝ}

/-- Infinite-volume capacity to leading order, for every real excess power. -/
theorem tendsto_power_latticeCapacity (d : ℕ) (α : ℝ) (hq : 0 < q) (hb : 0 ≤ b) :
    Tendsto (fun l : ℕ ↦ ((l : ℝ) + 1) ^ q *
      latticeCapacity (d + 1) l (stretchedDecayFunction 0 α (d + 1 + q)) b)
      atTop (𝓝 (b * (2 ^ (d + 1) / (d.factorial * q)))) := by
  refine tendsto_mul_latticeCapacity ?_ (by simp) hb ?_
  · rw [stretchedDecayFunction_zero_eq_inversePower, summable_shellWeight_inversePower_iff]
    exact lt_add_of_pos_right _ hq
  · rw [stretchedDecayFunction_zero_eq_inversePower]
    exact tendsto_exteriorMass_inversePower d hq

/-- Exact leading coefficient of the smallest uniform fixed-time error. -/
theorem tendsto_power_lattice_error (d : ℕ) (α t : ℝ) (hq : 0 < q) (hb : 0 ≤ b) :
    Tendsto (fun l : ℕ ↦ ((l : ℝ) + 1) ^ q * localizationModulus t
      (latticeCapacity (d + 1) l (stretchedDecayFunction 0 α (d + 1 + q)) b))
      atTop (𝓝 (2 * (b * (2 ^ (d + 1) / (d.factorial * q)) * |t|))) :=
  tendsto_scaled_lattice_error (tendsto_power_latticeCapacity d α hq hb)
    ((tendsto_rpow_atTop hq).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) t

/-- Limit curve at times proportional to `(l+1)^q`, including saturation at one. -/
theorem tendsto_power_localization_curve (d : ℕ) (α : ℝ) (hq : 0 < q) (hb : 0 ≤ b)
    {t : ℕ → ℝ} {τ : ℝ}
    (ht : Tendsto (fun l ↦ t l / ((l : ℝ) + 1) ^ q) atTop (𝓝 τ)) :
    Tendsto (fun l ↦ localizationModulus (t l)
      (latticeCapacity (d + 1) l (stretchedDecayFunction 0 α (d + 1 + q)) b))
      atTop (𝓝 (localizationModulus τ (b * (2 ^ (d + 1) / (d.factorial * q))))) :=
  tendsto_localizationModulus_of_div (tendsto_power_latticeCapacity d α hq hb)
    (fun _ ↦ by positivity) ht

/-- Time window to leading order. Its operational interpretation uses `0 ≤ ε < 1`. -/
theorem tendsto_power_localizationTime (d : ℕ) (α ε : ℝ) (hq : 0 < q) (hb : 0 < b) :
    Tendsto (fun l : ℕ ↦ localizationTime ε
      (latticeCapacity (d + 1) l (stretchedDecayFunction 0 α (d + 1 + q)) b) /
        ((l : ℝ) + 1) ^ q)
      atTop (𝓝 (localizationTime ε (b * (2 ^ (d + 1) / (d.factorial * q))))) :=
  tendsto_localizationTime_div (tendsto_power_latticeCapacity d α hq hb.le)
    (by positivity) ε

/-- No uniform improvement to a smaller error order is possible, even for
the commuting subclass on open finite boxes. -/
theorem eventually_not_commutingSiteBound_of_small_error (d : ℕ) (α : ℝ)
    (hq : 0 < q) (hb : 0 < b) {t : ℝ} (ht : t ≠ 0) {ε : ℕ → ℝ}
    (he : Tendsto (fun l : ℕ ↦ ((l : ℝ) + 1) ^ q * ε l) atTop (𝓝 0)) :
    ∀ᶠ l in atTop, ∃ (a z : Fin (d + 1) → ℤ) (x : integerBox a z),
      ¬ CommutingSiteBound (integerBoxGraph a z) x l
        (stretchedDecayFunction 0 α (d + 1 + q)) b t (ε l) := by
  have h := tendsto_power_lattice_error d α t hq hb.le
  have := abs_pos.mpr ht
  filter_upwards [he.eventually_lt h (by positivity)] with l hl
  by_contra! hall
  have hle := (commutingSiteBound_boxes_iff (stretchedDecayFunction_nonneg _ _ _)
    (stretchedDecayFunction_top _ _ _) hb.le).mp hall
  exact (not_le.mpr hl) (mul_le_mul_of_nonneg_left hle (by positivity))

end ManyBody
