/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.NonsummableDecay
public import QICLean.Analysis.Real.ModulusLimits
public import QICLean.ManyBody.Dynamics.PowerBoxes

/-!
# Converting a radial tail asymptotic into error and time asymptotics

At large radii the site cap is inactive. The same scaled capacity gives
a fixed-time expansion, a limiting curve for growing times, and the
maximum time for a prescribed error.
-/

@[expose] public section

open Real IntegerLattice Filter Topology

namespace ManyBody

variable {d : ℕ} {F : ℕ∞ → ℝ} {b : ℝ} {s : ℕ → ℝ} {c : ℝ}

/-- The shell budget alone sets the error eventually. -/
theorem latticeCapacity_eventuallyEq (hs : Summable (shellWeight d (fun r ↦ F ↑r)))
    (h₀ : 0 < F 0) (hb : 0 ≤ b) :
    (fun l ↦ latticeCapacity d l F b) =ᶠ[atTop]
      fun l ↦ b * exteriorMass d (fun r ↦ F ↑r) l := by
  have h₁ : Tendsto (exteriorMass d (fun r ↦ F ↑r)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_sum_nat_add _)
  filter_upwards [h₁.eventually_le_const h₀] with l hl
  exact (latticeCapacity_of_summable hs _ _).trans
    (min_eq_right (mul_le_mul_of_nonneg_left hl hb))

/-- Scaled capacity for any summable radial kernel with a tail equivalent. -/
theorem tendsto_mul_latticeCapacity (hs : Summable (shellWeight d (fun r ↦ F ↑r)))
    (h₀ : 0 < F 0) (hb : 0 ≤ b)
    (h : Tendsto (fun l ↦ s l * exteriorMass d (fun r ↦ F ↑r) l) atTop (𝓝 c)) :
    Tendsto (fun l ↦ s l * latticeCapacity d l F b) atTop (𝓝 (b * c)) := by
  refine (h.const_mul b).congr' ?_
  filter_upwards [latticeCapacity_eventuallyEq hs h₀ hb] with l hl
  rw [hl, mul_left_comm]

/-- Fixed-time error from the scaled capacity, without a sign restriction on time. -/
theorem tendsto_scaled_lattice_error
    (h : Tendsto (fun l ↦ s l * latticeCapacity d l F b) atTop (𝓝 c))
    (hs : Tendsto s atTop atTop) (t : ℝ) :
    Tendsto (fun l ↦ s l * localizationModulus t (latticeCapacity d l F b))
      atTop (𝓝 (2 * (c * |t|))) := by
  apply tendsto_mul_localizationModulus h
  refine (h.div_atTop hs).congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with l hl
  exact mul_div_cancel_left₀ _ hl.ne'

/-- A prescribed accuracy determines the exact time interval uniformly over open boxes. -/
theorem commutingSiteBound_boxes_iff_time {t ε : ℝ} {l : ℕ}
    (hF : ∀ r, 0 ≤ F r) (htop : F ⊤ = 0) (hb : 0 ≤ b)
    (hε : 0 ≤ ε) (hε' : ε < 1) (h : 0 < latticeCapacity d l F b) :
    (∀ (a z : Fin d → ℤ) (x : integerBox a z),
      CommutingSiteBound (integerBoxGraph a z) x l F b t ε) ↔
        |t| ≤ localizationTime ε (latticeCapacity d l F b) :=
  (commutingSiteBound_boxes_iff hF htop hb).trans (localizationModulus_le_iff h hε hε')

end ManyBody
