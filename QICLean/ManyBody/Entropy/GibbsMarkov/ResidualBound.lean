/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.RegionalLog
public import QICLean.ManyBody.Entropy.GibbsMarkov.TraceMoments
import QICLean.Channel.Convexity.LogVariance

/-!
# Cubic bound on the logarithmic residual

The linear and variance contributions cancel for every split. This
leaves three cubic remainders with constant one. The bound applies
to the full spectrum and allows an arbitrary energy shift.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.GlobalMarkov

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {A B C : Finset V}
    {L R H ρ : Matrix (Config X) (Config X) ℂ}
local notation "Mat" D => Matrix (RegionConfig X D) (RegionConfig X D) ℂ
local notation "Op" => Matrix (Config X) (Config X) ℂ

variable {D E : Finset V}

/-- The quadratic approximation by the conditional operator variance. -/
theorem norm_regionLog_sub_variance_le (D : Finset V) (hH : H.IsHermitian) :
    ‖regionLog D H - regionExpectation D H -
        (2 : ℝ)⁻¹ • (regionExpectation D (H ^ 2) - regionExpectation D H ^ 2)‖ ≤ ‖H‖ ^ 3 :=
  IsPositiveMap.norm_log_map_exp_sub_variance_le
    (T := regionExpectationLM D) (fun _ ha ↦ posSemidef_regionExpectation ha)
    regionExpectation_one hH

omit [∀ v, Nonempty (X v)] in
/-- The three conditional variances cancel for a split exponent. -/
theorem regionVariance_cancel (h : jointFluctuation D E H = 0) :
    (regionExpectation D (H ^ 2) - regionExpectation D H ^ 2) +
    (regionExpectation E (H ^ 2) - regionExpectation E H ^ 2) -
    (regionExpectation (D ∩ E) (H ^ 2) - regionExpectation (D ∩ E) H ^ 2) = 0 := by
  have hu := (alternating_sq_of_split h).trans (jointFluctuation_sq_of_split h).symm
  unfold jointFluctuation at hu
  rw [← sub_eq_zero] at hu
  convert hu using 1
  abel

/-- **Uniform cubic log residual** for split exponents of arbitrary norm. -/
theorem norm_logResidual_le (hH : H.IsHermitian) (h : jointFluctuation D E H = 0) :
    ‖logResidual D E H‖ ≤ 3 * ‖H‖ ^ 3 := by
  let W := fun S ↦ regionLog S H - regionExpectation S H -
    (2 : ℝ)⁻¹ • (regionExpectation S (H ^ 2) - regionExpectation S H ^ 2)
  have hw (S : Finset V) : ‖W S‖ ≤ ‖H‖ ^ 3 := norm_regionLog_sub_variance_le S hH
  have hv := congrArg (fun M : Op ↦ (2 : ℝ)⁻¹ • M) (regionVariance_cancel h)
  simp only [smul_sub, smul_add, smul_zero] at hv
  have he : logResidual D E H = W (D ∩ E) - (W D + W E) := by
    have hv' : (2 : ℝ)⁻¹ • regionExpectation (D ∩ E) (H ^ 2) -
        (2 : ℝ)⁻¹ • regionExpectation (D ∩ E) H ^ 2 =
        ((2 : ℝ)⁻¹ • regionExpectation D (H ^ 2) - (2 : ℝ)⁻¹ • regionExpectation D H ^ 2) +
        ((2 : ℝ)⁻¹ • regionExpectation E (H ^ 2) - (2 : ℝ)⁻¹ • regionExpectation E H ^ 2) :=
      (sub_eq_zero.mp hv).symm
    simp only [logResidual, W, smul_sub, hv']
    rw [← sub_eq_zero]
    unfold jointFluctuation at h
    convert h using 1
    abel
  rw [he]
  exact ((norm_sub_le ..).trans (add_le_add (hw _)
    ((norm_add_le ..).trans (add_le_add (hw _) (hw _))))).trans_eq (by ring)

/-- Center the spectrum before taking the cubic bound. -/
theorem norm_logResidual_le_shift (hH : H.IsHermitian) (h : jointFluctuation D E H = 0)
    (c : ℝ) :
    ‖logResidual D E H‖ ≤ 3 * ‖H - c • (1 : Op)‖ ^ 3 := by
  rw [sub_eq_add_neg, ← neg_smul, ← logResidual_add_smul_one D E hH (-c)]
  refine norm_logResidual_le (hH.add (isHermitian_one.smul (IsSelfAdjoint.all _))) ?_
  simp only [jointFluctuation, regionExpectation_add, regionExpectation_real_smul,
    regionExpectation_one]
  unfold jointFluctuation at h
  convert h using 1
  abel

end ManyBody.GlobalMarkov
