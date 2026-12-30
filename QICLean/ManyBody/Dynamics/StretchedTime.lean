/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.LocalizationTime
public import QICLean.Analysis.Real.StretchedLattice

/-!
# Optimal single-site errors with stretched-exponential decay

The scale factor below is the reciprocal of the tail profile. The
statements also apply at `α = 1` and for negative powers `p`.
-/

@[expose] public section

open Real IntegerLattice Filter Topology

namespace ManyBody

variable {b c α : ℝ}

/-- Scale of the optimal propagation time for a fixed accuracy. -/
noncomputable def stretchedTimeScale (d : ℕ) (c α p : ℝ) (l : ℕ) : ℝ :=
  (stretchedPower c α ((d : ℝ) - p + (1 - α)) (l + 1))⁻¹

theorem stretchedTimeScale_pos (d : ℕ) (c α p : ℝ) (l : ℕ) :
    0 < stretchedTimeScale d c α p l :=
  inv_pos.mpr (stretchedPower_pos (by positivity) _ _ _)

theorem tendsto_stretchedTimeScale (d : ℕ) (p : ℝ) (hc : 0 < c) (hα : 0 < α) :
    Tendsto (stretchedTimeScale d c α p) atTop atTop := by
  have h : Tendsto (fun l : ℕ ↦ stretchedPower c α ((d : ℝ) - p + (1 - α)) (l + 1))
      atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_stretchedPower_zero hc hα _).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), ?_⟩
    exact Eventually.of_forall fun l ↦ stretchedPower_pos (by positivity) _ _ _
  exact tendsto_inv_nhdsGT_zero.comp h

/-- Leading coefficient of the lattice capacity, including the geometric endpoint. -/
theorem tendsto_stretched_latticeCapacity (d : ℕ) (p : ℝ) (hc : 0 < c)
    (hα : 0 < α) (hα' : α ≤ 1) (hb : 0 ≤ b) :
    Tendsto (fun l ↦ stretchedTimeScale d c α p l *
      latticeCapacity (d + 1) l (stretchedDecayFunction c α p) b)
      atTop (𝓝 (b * (2 ^ (d + 1) / d.factorial / stretchStep c α))) := by
  obtain ⟨hs, h⟩ := summable_and_tendsto_stretched_exteriorMass d hc hα hα' p
    (f := fun n ↦ stretchedDecayFunction c α p n) (stretchedDecayFunction_natCast _ _ _)
  refine tendsto_mul_latticeCapacity hs ?_ hb (h.congr fun l ↦ ?_)
  · simp [stretchedDecayFunction, zero_rpow hα.ne']
  · rw [stretchedTimeScale, div_eq_inv_mul]

/-- Exact fixed-time lower and upper coefficient in the commuting class. -/
theorem tendsto_stretched_lattice_error (d : ℕ) (p t : ℝ) (hc : 0 < c)
    (hα : 0 < α) (hα' : α ≤ 1) (hb : 0 ≤ b) :
    Tendsto (fun l ↦ stretchedTimeScale d c α p l * localizationModulus t
      (latticeCapacity (d + 1) l (stretchedDecayFunction c α p) b))
      atTop (𝓝 (2 * (b * (2 ^ (d + 1) / d.factorial / stretchStep c α) * |t|))) :=
  tendsto_scaled_lattice_error (tendsto_stretched_latticeCapacity d p hc hα hα' hb)
    (tendsto_stretchedTimeScale d p hc hα) _

/-- Limiting curve in the entire transition window. -/
theorem tendsto_stretched_localization_curve (d : ℕ) (p : ℝ) (hc : 0 < c)
    (hα : 0 < α) (hα' : α ≤ 1) (hb : 0 ≤ b) {t : ℕ → ℝ} {τ : ℝ}
    (ht : Tendsto (fun l ↦ t l / stretchedTimeScale d c α p l) atTop (𝓝 τ)) :
    Tendsto (fun l ↦ localizationModulus (t l)
      (latticeCapacity (d + 1) l (stretchedDecayFunction c α p) b))
      atTop (𝓝 (localizationModulus τ (b * (2 ^ (d + 1) / d.factorial / stretchStep c α)))) :=
  tendsto_localizationModulus_of_div (tendsto_stretched_latticeCapacity d p hc hα hα' hb)
    (stretchedTimeScale_pos _ _ _ _) ht

/-- Sharp time scale for any fixed accuracy strictly between zero and one. -/
theorem tendsto_stretched_localizationTime (d : ℕ) (p ε : ℝ) (hc : 0 < c)
    (hα : 0 < α) (hα' : α ≤ 1) (hb : 0 < b) :
    Tendsto (fun l ↦ localizationTime ε
      (latticeCapacity (d + 1) l (stretchedDecayFunction c α p) b) / stretchedTimeScale d c α p l)
      atTop (𝓝 (localizationTime ε (b * (2 ^ (d + 1) / d.factorial / stretchStep c α)))) := by
  have := stretchStep_pos hc hα
  exact tendsto_localizationTime_div (tendsto_stretched_latticeCapacity d p hc hα hα' hb.le)
    (by positivity) ε

end ManyBody
