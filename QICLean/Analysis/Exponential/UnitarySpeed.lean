/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.UnitaryEvolution
public import QICLean.Analysis.Norm.UnitaryArc
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp comparison of unitary propagators

Apply the chord estimate to the relative propagator, with the
integrated difference of the generators as length parameter.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace MatrixEvolution

variable {G H U V : ℝ → Matrix n n ℂ}

/-- **Sharp Duhamel bound.** Two initially equal evolutions stay within
the chord of their integrated generator discrepancy, up to angle `π`. -/
theorem norm_sub_le_chord
    (hGc : Continuous G) (hHc : Continuous H)
    (hG : ∀ s, (G s).IsHermitian) (hH : ∀ s, (H s).IsHermitian)
    (hU0 : U 0 = 1) (hV0 : V 0 = 1)
    (hU : ∀ s, HasDerivAt U ((Complex.I • G s) * U s) s)
    (hV : ∀ s, HasDerivAt V ((Complex.I • H s) * V s) s) (t : ℝ)
    {a : ℝ} (ha : |∫ s in 0..t, ‖G s - H s‖| ≤ a) (ha' : a ≤ Real.pi) :
    ‖U t - V t‖ ≤ 2 * Real.sin (a / 2) := by
  have hu (s : ℝ) := mem_unitaryGroup_of_hasDerivAt hG hU0 hU s
  have hv (s : ℝ) := mem_unitaryGroup_of_hasDerivAt hH hV0 hV s
  let R := fun s ↦ star (U s) * V s
  let w := fun t ↦ ∫ s in (0 : ℝ)..t, ‖G s - H s‖
  have hw := (hGc.sub hHc).norm
  have hc : Continuous w :=
    intervalIntegral.continuous_primitive (fun x y ↦ hw.intervalIntegrable x y) 0
  have hR (s : ℝ) : R s ∈ unitary (Matrix n n ℂ) := mul_mem (Unitary.star_mem (hu s)) (hv s)
  have hr (x y : ℝ) : ‖R x - R y‖ ≤ |w x - w y| := by
    let f := fun s ↦ star (U s) * (Complex.I • (H s - G s)) * V s
    have hUd : Differentiable ℝ U := fun s ↦ (hU s).differentiableAt
    have hVd : Differentiable ℝ V := fun s ↦ (hV s).differentiableAt
    have hf : Continuous f := (hUd.continuous.star.mul
      ((hHc.sub hGc).const_smul Complex.I)).mul hVd.continuous
    have hn (s : ℝ) : ‖f s‖ = ‖G s - H s‖ := by
      unfold f
      rw [CStarRing.norm_mul_mem_unitary _ (hv s),
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu s)),
        norm_smul, Complex.norm_I, one_mul, norm_sub_rev]
    have he : (∫ s in y..x, f s) = R x - R y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_star_mul hG hU hV s) (hf.intervalIntegrable _ _)
    have hxy : w x - w y = ∫ s in y..x, ‖G s - H s‖ :=
      sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
        (hw.intervalIntegrable 0 y) (hw.intervalIntegrable y x)).symm
    rw [← he, hxy]
    simpa only [hn] using intervalIntegral.norm_integral_le_abs_integral_norm
      (f := f) (a := y) (b := x) (μ := volume)
  have h0 : w 0 = 0 := by simp [w]
  have h := CStarRing.norm_sub_le_chord_of_control hR hc hr t 0
    (by rw [h0, sub_zero]; exact ha) ha'
  rw [norm_sub_rev, ← CStarRing.norm_mem_unitary_mul (V t - U t) (Unitary.star_mem (hu t)),
    mul_sub, Unitary.star_mul_self_of_mem (hu t)]
  simpa only [R, hU0, hV0, star_one, one_mul] using h

end MatrixEvolution

namespace Matrix

/-- The discrepancy is bounded by `2 sin(a/2)` up to angle `π`,
where `a` may be any upper bound on `‖H-K‖ |t|` in this interval. -/
theorem norm_hermitianUnitaryPath_sub_le_chord {H K : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (t : ℝ) {a : ℝ}
    (ha : ‖H - K‖ * |t| ≤ a) (ha' : a ≤ Real.pi) :
    ‖hermitianUnitaryPath H t - hermitianUnitaryPath K t‖ ≤ 2 * Real.sin (a / 2) := by
  have hd (X : Matrix n n ℂ) (s : ℝ) :
      HasDerivAt (hermitianUnitaryPath X) ((Complex.I • X) * hermitianUnitaryPath X s) s :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • X) s
  refine MatrixEvolution.norm_sub_le_chord (G := fun _ ↦ H) (H := fun _ ↦ K)
    continuous_const continuous_const (fun _ ↦ hH) (fun _ ↦ hK)
    (hermitianUnitaryPath_zero H) (hermitianUnitaryPath_zero K) (hd H) (hd K) t ?_ ha'
  simpa [intervalIntegral.integral_const, smul_eq_mul, abs_mul, mul_comm] using ha

end Matrix
