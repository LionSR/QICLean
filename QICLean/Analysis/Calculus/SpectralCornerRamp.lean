/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Algebra
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The linear ramp between two cutoffs

The continuous function that vanishes up to `a`, equals one from `b` on, and is affine in between.
Applied by the functional calculus to a Hermitian matrix without spectrum in `(a, b)`, it is the
spectral projection above the gap. This is the cutoff function of arXiv:1010.3732, Appendix C,
lines 2653–2717, and of arXiv:1703.09188, Corollary `coruvSF`, lines 942–947.
-/

@[expose] public section

namespace Matrix

/-- A continuous ramp which selects the high spectral component outside
the interval between two cutoffs. Source context: arXiv:1010.3732,
Appendix C, lines 2653–2717. -/
noncomputable def spectralCornerRamp (a b x : ℝ) : ℝ := min 1 (max 0 ((x - a) / (b - a)))

/-- Continuity of the cutoff ramp. Source context: arXiv:1010.3732,
Appendix C, lines 2653–2717. -/
theorem continuous_spectralCornerRamp (a b : ℝ) : Continuous (spectralCornerRamp a b) :=
  continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))

/-- The cutoff ramp vanishes below its lower cutoff. Source context:
arXiv:1010.3732, Appendix C, lines 2653–2717. -/
theorem spectralCornerRamp_eq_zero_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    spectralCornerRamp a b x = 0 := by
  have hratio : (x - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le)
  simp only [spectralCornerRamp, max_eq_left hratio, min_eq_right zero_le_one]

/-- The cutoff ramp equals one above its upper cutoff. Source context:
arXiv:1010.3732, Appendix C, lines 2653–2717. -/
theorem spectralCornerRamp_eq_one_of_le {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    spectralCornerRamp a b x = 1 := by
  have hratio : 1 ≤ (x - a) / (b - a) :=
    (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  simp only [spectralCornerRamp, max_eq_right (zero_le_one.trans hratio), min_eq_left hratio]

/-- Off the closed interval `[a, b]` the ramp takes only the values `0` and `1`. -/
theorem spectralCornerRamp_mul_self {a b t : ℝ} (hab : a < b) (ht : t ∉ Set.Icc a b) :
    spectralCornerRamp a b t * spectralCornerRamp a b t = spectralCornerRamp a b t := by
  rcases le_or_gt t a with h | h
  · simp [spectralCornerRamp_eq_zero_of_le hab h]
  · have : b ≤ t := by by_contra h'; exact ht ⟨h.le, (not_le.mp h').le⟩
    simp [spectralCornerRamp_eq_one_of_le hab this]

end Matrix
