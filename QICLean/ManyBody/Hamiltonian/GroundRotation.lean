/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.ExcitationGap
import QICLean.Analysis.Projection.ProjectionAngle
import QICLean.Spectral.Projection.KernelProjection
import QICLean.Spectral.Projection.ProjectionBounds
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# The energy shift in the rotation of a ground subspace

The two directed distances see opposite signed shifts of the ground energy.
At equal ranks they coincide, so one may keep the larger denominator.
For general ranks the smaller denominator is necessary.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {H K : Matrix n n ℂ} {E F δ : ℝ}
local notation "P₀" => kernelProjection (H - (E : ℂ) • 1)
local notation "Q₀" => kernelProjection (K - (F : ℂ) • 1)

/-- The separation is measured from the reference ground energy `F` to the
first allowed excitation of `H`. No gap assumption on `K` is needed. -/
theorem mul_norm_ground_cross_le (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hHg : IsGapped H E δ) :
    (δ + (E - F)) * ‖(1 - P₀) * Q₀‖ ≤ ‖(H - K) * Q₀‖ := by
  refine (hHg.norm_excitation_le_residual hH F _).trans_eq ?_
  have h0 := mul_kernelProjection_self (hK.sub_smul_one (Complex.conj_ofReal F))
  rw [sub_mul, sub_eq_zero] at h0
  rw [sub_mul, sub_mul, h0]

/-- Directed rotation controlled by the perturbation on the initial ground subspace. -/
theorem mul_norm_groundProjection_sub_le_of_rank_le
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hHg : IsGapped H E δ)
    (hr : (P₀).rank ≤ (Q₀).rank) :
    (δ + (E - F)) * ‖P₀ - Q₀‖ ≤ ‖(H - K) * Q₀‖ := by
  rw [norm_projection_sub_eq_of_rank_le (isStarProjection_kernelProjection _)
    (isStarProjection_kernelProjection _) hr]
  exact mul_norm_ground_cross_le hH hK hHg

/-- Equal ranks allow the better of the two energy separations even for
different gaps. -/
theorem mul_norm_groundProjection_sub_le_of_rank_eq {δ' : ℝ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hHg : IsGapped H E δ)
    (hKg : IsGapped K F δ') (hr : (P₀).rank = (Q₀).rank) :
    max (δ + (E - F)) (δ' + (F - E)) * ‖P₀ - Q₀‖ ≤ ‖H - K‖ := by
  rw [max_mul_of_nonneg _ _ (norm_nonneg _)]
  refine max_le ((mul_norm_groundProjection_sub_le_of_rank_le hH hK hHg hr.le).trans
    (norm_mul_projection_le _ (isStarProjection_kernelProjection _))) ?_
  rw [norm_sub_rev, norm_sub_rev H]
  exact (mul_norm_groundProjection_sub_le_of_rank_le hK hH hKg hr.ge).trans
    (norm_mul_projection_le _ (isStarProjection_kernelProjection _))

/-- **Ground projection stability at equal ranks.** The ground-energy
displacement improves the denominator. -/
theorem norm_groundProjection_sub_le_of_rank_eq
    (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hHg : IsGapped H E δ) (hKg : IsGapped K F δ) (hδ : 0 < δ)
    (hr : (P₀).rank = (Q₀).rank) :
    ‖P₀ - Q₀‖ ≤ ‖H - K‖ / (δ + |E - F|) := by
  rw [le_div_iff₀ (by positivity), mul_comm, abs_eq_max_neg, neg_sub, add_max]
  exact mul_norm_groundProjection_sub_le_of_rank_eq hH hK hHg hKg hr

/-- The smaller separation controls projection distance at arbitrary ranks. -/
theorem mul_norm_groundProjection_sub_le
    (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hHg : IsGapped H E δ) (hKg : IsGapped K F δ) :
    (δ - |E - F|) * ‖P₀ - Q₀‖ ≤ ‖H - K‖ := by
  rcases le_total (P₀).rank (Q₀).rank with hr | hr
  · refine (mul_le_mul_of_nonneg_right (by linarith [neg_le_abs (E - F)] :
      δ - |E - F| ≤ δ + (E - F)) (norm_nonneg _)).trans ?_
    exact (mul_norm_groundProjection_sub_le_of_rank_le hH hK hHg hr).trans
      (norm_mul_projection_le _ (isStarProjection_kernelProjection _))
  rw [norm_sub_rev, norm_sub_rev H]
  refine (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (E - F)] :
    δ - |E - F| ≤ δ + (F - E)) (norm_nonneg _)).trans ?_
  exact (mul_norm_groundProjection_sub_le_of_rank_le hK hH hKg hr).trans
    (norm_mul_projection_le _ (isStarProjection_kernelProjection _))

/-- A change of rank requires a perturbation large enough to bridge the gap
after accounting for the energy displacement. -/
theorem gap_le_norm_add_of_ground_rank_ne
    (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hHg : IsGapped H E δ) (hKg : IsGapped K F δ) (hr : (P₀).rank ≠ (Q₀).rank) :
    δ ≤ ‖H - K‖ + |E - F| := by
  have he := mul_norm_groundProjection_sub_le hH hK hHg hKg
  rw [norm_projection_sub_eq_one_of_rank_ne (isStarProjection_kernelProjection _)
    (isStarProjection_kernelProjection _) hr, mul_one, sub_le_iff_le_add] at he
  exact he

end ManyBody
