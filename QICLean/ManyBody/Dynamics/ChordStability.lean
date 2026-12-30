/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import QICLean.Analysis.Exponential.UnitarySpeed
import QICLean.Analysis.Exponential.MatrixFilter

/-!
# Stability of observables on the unitary arc

The discrepancy of the Hamiltonians is measured modulo scalar shifts.
The error of a scalar multiple of the reference evolution is sharp
for each scale. The unscaled comparison retains both endpoints, and
the optimal rescaling improves approximation by a smaller algebra.
-/

@[expose] public section

open Matrix Real SpectralFilter
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {H K : Matrix n n ℂ}
  {a r c s : ℝ}

/-- **Uniform comparison at arbitrary reference scale.** The squared
coefficient is the squared distance from `c` to `exp(2 i a)`. -/
theorem norm_heisenbergEvolution_sub_smul_le (hH : H.IsHermitian) (hK : K.IsHermitian)
    (t : ℝ) (ha : ‖H - K - r • (1 : Matrix n n ℂ)‖ * |t| ≤ a) (ha' : a ≤ π / 2)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (h : (1 - c) ^ 2 + 4 * c * sin a ^ 2 ≤ s ^ 2)
    (A : Matrix n n ℂ) :
    ‖heisenbergEvolution H t A - c • heisenbergEvolution K t A‖ ≤ s * ‖A‖ := by
  let L := K + r • (1 : Matrix n n ℂ)
  have hL : L.IsHermitian := hK.add (isHermitian_one.smul (IsSelfAdjoint.all _))
  have he : heisenbergEvolution L t A = heisenbergEvolution K t A :=
    heisenbergEvolution_add_of_commute ((Commute.one_right K).smul_right r)
      ((Commute.one_left A).smul_left r) _
  have h0 := le_trans (by positivity : 0 ≤ ‖H - K - r • (1 : Matrix n n ℂ)‖ * |t|) ha
  have hd := norm_hermitianUnitaryPath_sub_le_chord hH hL (-t) (a := a)
    (by rw [abs_neg]; simpa only [L, sub_add_eq_sub_sub] using ha) (by linarith)
  have hm := CStarRing.norm_conjugate_sub_smul_le (hermitianUnitaryPath_mem_unitary hH (-t))
    (hermitianUnitaryPath_mem_unitary hL (-t)) hd h0 ha' hc hs h A
  rw [← he]
  simpa only [star_eq_conjTranspose, hermitianUnitaryPath_conjTranspose hH,
    hermitianUnitaryPath_conjTranspose hL, neg_neg, heisenbergEvolution] using hm

/-- **Sharp perturbation estimate.** The angular coefficient replaces
the linearized error `2a`. -/
theorem norm_heisenbergEvolution_sub_le_sin (hH : H.IsHermitian) (hK : K.IsHermitian)
    (t : ℝ) (ha : ‖H - K - r • (1 : Matrix n n ℂ)‖ * |t| ≤ a) (ha' : a ≤ π / 2)
    (A : Matrix n n ℂ) :
    ‖heisenbergEvolution H t A - heisenbergEvolution K t A‖ ≤ 2 * sin a * ‖A‖ := by
  have h0 := le_trans (by positivity : 0 ≤ ‖H - K - r • (1 : Matrix n n ℂ)‖ * |t|) ha
  have hs := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  simpa only [one_smul] using norm_heisenbergEvolution_sub_smul_le hH hK t ha ha'
    zero_le_one (show 0 ≤ 2 * sin a by positivity) (le_of_eq (by ring)) A

/-- **Optimal rescaling.** If the reference evolution stays in a local
algebra, its cosine multiple stays there too. -/
theorem norm_heisenbergEvolution_sub_cos_smul_le (hH : H.IsHermitian) (hK : K.IsHermitian)
    (t : ℝ) (ha : ‖H - K - r • (1 : Matrix n n ℂ)‖ * |t| ≤ a) (ha' : 2 * a ≤ π / 2)
    (A : Matrix n n ℂ) :
    ‖heisenbergEvolution H t A - cos (2 * a) • heisenbergEvolution K t A‖ ≤
      sin (2 * a) * ‖A‖ := by
  have h0 := le_trans (by positivity : 0 ≤ ‖H - K - r • (1 : Matrix n n ℂ)‖ * |t|) ha
  refine norm_heisenbergEvolution_sub_smul_le hH hK t ha (by linarith)
    (cos_nonneg_of_mem_Icc ⟨by linarith, ha'⟩)
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (le_of_eq ?_) A
  rw [sin_sq (2 * a), cos_two_mul, sin_sq]
  ring

end ManyBody
