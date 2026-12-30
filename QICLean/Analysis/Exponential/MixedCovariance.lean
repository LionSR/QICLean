/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.TransportFluctuations
import QICLean.Analysis.Norm.MatrixToEuclidean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covariances with an inserted unitary

For the expectation of a mixed twist, the change of a unitary
under conjugation is second order in standard deviations.
A commuting factor of a covariance can be carried through the
state estimate without increasing the fluctuation.
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {Ω : EuclideanSpace ℂ n}
  {U L D W P P' : Matrix n n ℂ} {ν κ ε ζ δ : ℝ}

local notation "T" => toEuclideanCLM (n := n) (𝕜 := ℂ)
local notation "e" => hermitianUnitaryPath

/-- Subadditivity of the standard deviation of a unitary product. -/
theorem sqrt_vectorVariance_unitary_mul_le (hΩ : ‖Ω‖ = 1)
    (hU : U ∈ unitaryGroup n ℂ) (W : Matrix n n ℂ) :
    √(vectorVariance Ω (U * W)) ≤
      √(vectorVariance Ω W) + √(vectorVariance Ω U) * ‖⟪Ω, T W Ω⟫_ℂ‖ := by
  let u := ⟪Ω, T U Ω⟫_ℂ
  let w := ⟪Ω, T W Ω⟫_ℂ
  refine (Real.sqrt_le_sqrt (vectorVariance_le hΩ (U * W) (w * u))).trans ?_
  have he : T (U * W) Ω - (w * u) • Ω =
      T U (T W Ω - w • Ω) + w • (T U Ω - u • Ω) := by
    rw [map_mul, mul_apply_eq_comp, map_sub, map_smul, smul_sub, mul_smul]
    abel
  rw [Real.sqrt_sq (norm_nonneg _), he]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_apply_of_mem_unitaryGroup hU, norm_smul, sqrt_vectorVariance, sqrt_vectorVariance,
    mul_comm ‖w‖]

/-- A unitary commutator in expectation costs the product of the
two standard deviations. Only the second factor must be unitary
if the first is Hermitian. -/
theorem norm_inner_commutator_le_variance (hΩ : ‖Ω‖ = 1)
    (hP : P.IsHermitian) (hL : L ∈ unitaryGroup n ℂ) :
    ‖⟪Ω, T (P * L - L * P) Ω⟫_ℂ‖ ≤
      2 * √(vectorVariance Ω P) * √(vectorVariance Ω L) := by
  have h₁ := norm_inner_mul_sub_le_variance hΩ P L
  have h₂ := norm_inner_mul_sub_le_variance hΩ L P
  rw [hP.eq] at h₁
  rw [vectorVariance_conjTranspose hΩ hL, mul_comm ⟪Ω, T L Ω⟫_ℂ,
    mul_comm (√_), norm_sub_rev] at h₂
  rw [map_sub, _root_.sub_apply, inner_sub_right, mul_assoc, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)

/-- The conjugation error in expectation can be quadratic even
when neither unitary preserves the state exactly. -/
theorem norm_inner_unitary_conj_sub_le (hΩ : ‖Ω‖ = 1)
    (hU : U ∈ unitaryGroup n ℂ) (hW : W ∈ unitaryGroup n ℂ) :
    ‖⟪Ω, T (W * U * Wᴴ) Ω⟫_ℂ - ⟪Ω, T U Ω⟫_ℂ‖ ≤
      2 * √(vectorVariance Ω W) * (√(vectorVariance Ω W) + √(vectorVariance Ω U)) := by
  have hw : Wᴴ ∈ unitaryGroup n ℂ := Unitary.star_mem hW
  have h1 := norm_inner_mul_sub_le_variance hΩ W (U * Wᴴ)
  have h2 := norm_inner_mul_sub_le_variance hΩ (U * Wᴴ) W
  rw [← mul_assoc, vectorVariance_conjTranspose hΩ hW] at h1
  rw [vectorVariance_conjTranspose hΩ (mul_mem hU hw), mul_assoc U Wᴴ,
    show Wᴴ * W = 1 from mem_unitaryGroup_iff'.mp hW, mul_one,
    mul_comm ⟪Ω, T (U * Wᴴ) Ω⟫_ℂ, mul_comm (√_), norm_sub_rev] at h2
  have h3 := sqrt_vectorVariance_unitary_mul_le hΩ hU Wᴴ
  rw [vectorVariance_conjTranspose hΩ hW] at h3
  have h4 := h3.trans (add_le_add le_rfl (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    ((norm_inner_le_of_unit hΩ _).trans (CStarRing.norm_le_one_of_mem_unitary hw))))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- Inserting an approximately invariant unitary in a covariance.
The state error is multiplied only by the standard deviation of
the centered observable. -/
theorem norm_inner_unitary_centered_le (hΩ : ‖Ω‖ = 1)
    (hU : U ∈ unitaryGroup n ℂ) (hL : L ∈ unitaryGroup n ℂ) (hd : Commute D L) :
    ‖⟪Ω, T (U * (D * L)) Ω⟫_ℂ - ⟪Ω, T D Ω⟫_ℂ * ⟪Ω, T (U * L) Ω⟫_ℂ‖ ≤
      √(vectorVariance Ω U) * √(vectorVariance Ω D) +
        ‖⟪Ω, T (D * L) Ω⟫_ℂ - ⟪Ω, T D Ω⟫_ℂ * ⟪Ω, T L Ω⟫_ℂ‖ := by
  let d := ⟪Ω, T D Ω⟫_ℂ
  let R := D * L - d • L
  have hn : √(vectorVariance Ω R) ≤ √(vectorVariance Ω D) := by
    refine (Real.sqrt_le_sqrt (vectorVariance_le hΩ R 0)).trans_eq ?_
    have he : T R Ω = T L (T D Ω - d • Ω) := by
      unfold R
      rw [hd.eq, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, map_mul,
        mul_apply_eq_comp, map_sub, map_smul]
    rw [zero_smul, sub_zero, Real.sqrt_sq (norm_nonneg _), he,
      norm_apply_of_mem_unitaryGroup hL, sqrt_vectorVariance]
  have hu := (norm_inner_le_of_unit hΩ U).trans (CStarRing.norm_le_one_of_mem_unitary hU)
  have h := norm_inner_mul_sub_le_variance hΩ U R
  rw [vectorVariance_conjTranspose hΩ hU] at h
  have he : ‖⟪Ω, T (U * R) Ω⟫_ℂ‖ ≤
      √(vectorVariance Ω U) * √(vectorVariance Ω D) + ‖⟪Ω, T R Ω⟫_ℂ‖ := by
    rw [add_comm]
    rw [norm_sub_rev] at h
    refine (norm_le_norm_add_norm_sub (⟪Ω, T U Ω⟫_ℂ * ⟪Ω, T R Ω⟫_ℂ) _).trans ?_
    exact add_le_add ((norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) hu))
      (h.trans (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)))
  unfold R d at he
  rwa [mul_sub, mul_smul_comm, map_sub, map_sub, map_smul, map_smul,
    _root_.sub_apply, _root_.sub_apply, _root_.smul_apply, _root_.smul_apply,
    inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right] at he

end Matrix
