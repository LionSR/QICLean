/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.SpectralFlow.GroundProjection
import QICLean.ManyBody.Hamiltonian.KroneckerSum
import QICLean.ManyBody.Hamiltonian.SquareGap
import QICLean.Spectral.Projection.KernelProjection

/-!
# Attainment of the ground projection constants

For any pair of nonzero projections the two flat Hamiltonians give exact
equality in the unit Lipschitz bound when the ranks agree. Replacing one
Hamiltonian by the midpoint of the two energy levels gives equality in the
unrestricted estimate and changes the ground rank exactly at half the gap.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {P Q : Matrix n n ℂ} {δ : ℝ}
local notation "M" => Matrix n n ℂ

/-- Every nonzero projection occurs as the ground projection of a flat
two-level Hamiltonian at any prescribed positive gap. -/
theorem flat_ground (hδ : 0 < δ) (hP : IsStarProjection P) (hp : P ≠ 0) :
    let H := δ • (1 - P)
    H.IsHermitian ∧ IsGapped H 0 δ ∧ kernelProjection H = P := by
  intro H
  have ha : H.PosSemidef := (nonneg_iff_posSemidef.mp hP.one_sub.nonneg).smul hδ.le
  have hz : H * P = 0 := by
    unfold H
    rw [Matrix.smul_mul, hP.one_sub_mul_self, smul_zero]
  have h0 : groundSpace H 0 ≠ ⊥ := by
    intro hg
    apply hp
    apply Matrix.ext_of_mulVec_single
    intro i
    have hx : WithLp.toLp 2 (P *ᵥ Pi.single i 1) ∈ groundSpace H 0 := by
      rw [mem_groundSpace_iff_mulVec, WithLp.ofLp_toLp, mulVec_mulVec, hz, zero_mulVec,
        Complex.ofReal_zero, zero_smul]
    rw [hg, Submodule.mem_bot, WithLp.toLp_eq_zero] at hx
    rw [hx, zero_mulVec]
  refine ⟨ha.isHermitian, isGapped_zero_of_smul_le_mul_self ha h0 (le_of_eq ?_), ?_⟩
  · unfold H
    conv_rhs => rw [Matrix.smul_mul, Matrix.mul_smul, hP.one_sub.isIdempotentElem.eq]
    rw [Complex.coe_smul]
  have hkp := (kernelProjection_mul_eq_self_iff ha.isHermitian).mpr hz
  have hpk := mul_kernelProjection_self ha.isHermitian
  change δ • (1 - P) * kernelProjection H = 0 at hpk
  rw [Matrix.smul_mul, smul_eq_zero, or_iff_right hδ.ne', sub_mul, one_mul, sub_eq_zero] at hpk
  have h' := congrArg star hkp
  rw [star_mul, hP.isSelfAdjoint.star_eq,
    (isStarProjection_kernelProjection H).isSelfAdjoint.star_eq] at h'
  exact hpk.trans h'

/-- Flat Hamiltonians at the same energy attain the unit coefficient for
every pair of nonzero equal-rank projections. -/
theorem ground_rotation_eq (hδ : 0 < δ) (hP : IsStarProjection P) (hp : P ≠ 0)
    (hQ : IsStarProjection Q) (hq : Q ≠ 0) :
    let H := δ • (1 - P)
    let K := δ • (1 - Q)
    IsGapped H 0 δ ∧ IsGapped K 0 δ ∧
      ‖kernelProjection H - kernelProjection K‖ = ‖H - K‖ / δ := by
  obtain ⟨_, h, he⟩ := flat_ground hδ hP hp
  obtain ⟨_, k, ke⟩ := flat_ground hδ hQ hq
  refine ⟨h, k, ?_⟩
  rw [he, ke, ← smul_sub, sub_sub_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
    mul_div_cancel_left₀ _ hδ.ne', norm_sub_rev]

/-- A ground-rank change at distance exactly half the gap. The midpoint
Hamiltonian has the entire space as its ground space. -/
theorem ground_rank_jump [Nonempty n] (hδ : 0 < δ) (hP : IsStarProjection P)
    (hp : P ≠ 0) (hp' : P ≠ 1) :
    let H := δ • (1 - P)
    let K := (δ / 2) • (1 : M)
    H.IsHermitian ∧ K.IsHermitian ∧ IsGapped H 0 δ ∧ IsGapped K (δ / 2) δ ∧
      kernelProjection H = P ∧ kernelProjection (K - ((δ / 2 : ℝ) : ℂ) • (1 : M)) = 1 ∧
      ‖H - K‖ = δ / 2 ∧ ‖P - (1 : M)‖ = 1 := by
  intro H K
  obtain ⟨hH, hg, he⟩ := flat_ground hδ hP hp
  have hd : K = diagonal (fun _ : n ↦ ((δ / 2 : ℝ) : ℂ)) := by
    change (δ / 2) • (1 : M) = _
    rw [← diagonal_one, ← diagonal_smul]
    congr 1
    funext i
    simp [Complex.real_smul]
  refine ⟨hH, (isHermitian_one).smul (IsSelfAdjoint.all _), hg, ?_, he, ?_, ?_, ?_⟩
  · rw [hd, isGapped_diagonal_iff (fun _ : n ↦ δ / 2)]
    exact ⟨⟨Classical.arbitrary n, rfl⟩, fun _ ↦ .inl rfl⟩
  · rw [Complex.coe_smul, show K = (δ / 2) • (1 : M) from rfl, sub_self,
      ← Matrix.mul_one (kernelProjection _)]
    exact (kernelProjection_mul_eq_self_iff isHermitian_zero).mpr (zero_mul _)
  · have hdiff : H - K = (δ / 2) • (2 * (1 - P) - 1) := by
      rw [smul_sub, two_mul, smul_add, ← add_smul, add_halves]
    rw [hdiff, norm_smul, CStarRing.norm_of_mem_unitary hP.one_sub.two_mul_sub_one_mem_unitary,
      mul_one, Real.norm_of_nonneg (by positivity)]
  rw [norm_sub_rev]
  exact hP.one_sub.norm_eq_one_iff.mpr (sub_ne_zero.mpr hp'.symm)

end ManyBody
