/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.Strings
import Mathlib.Tactic.Linarith

/-!
# Distance of a string superposition to any local algebra

A transverse detector at the first missing site commutes with all the
retained strings and anticommutes with every other string. It certifies
optimality of the truncation, even if one can use arbitrary operators
on all the sites except this single site.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody.SpinTransfer

open Ising

variable {n : ℕ}
local notation "Site" => Fin (n + 1)
local notation "Spins" => (fun _ : Site ↦ Bool)
local notation "Ω" => Config Spins
local notation "Op" => Matrix Ω Ω ℂ

/-- A single-site Hermitian unitary transverse to both `X` and `Z`. -/
noncomputable def detector (k : Site) : Op := Complex.I • (parity {k} * spinFlip k)

theorem detector_mem (k : Site) : detector k ∈ supportedOperators Spins {k} :=
  Subalgebra.smul_mem _ (mul_mem (parity_mem (Subset.refl _)) (spinFlip_mem k)) _

theorem isHermitian_detector (k : Site) : (detector k).IsHermitian := by
  rw [IsHermitian, detector, conjTranspose_smul, conjTranspose_mul, (spinFlip_isHermitian _).eq,
    (parity_isHermitian _).eq, spinFlip_parity_of_mem (mem_singleton_self _)]
  simp

theorem detector_unitary (k : Site) : detector k ∈ unitary Op := by
  apply mem_unitaryGroup_iff.mpr
  rw [star_eq_conjTranspose, (isHermitian_detector _).eq, detector, smul_mul_assoc,
    mul_smul_comm, smul_smul, Complex.I_mul_I, neg_smul, one_smul, ← mul_assoc, mul_assoc
      (parity {k}) (spinFlip k), spinFlip_parity_of_mem (mem_singleton_self _), mul_neg,
    ← mul_assoc (parity {k}) (parity {k}), parity_mul_self, one_mul, neg_mul, spinFlip_mul_self,
    neg_neg]

@[simp] theorem norm_detector (k : Site) : ‖detector k‖ = 1 :=
  CStarRing.norm_of_mem_unitary (detector_unitary k)

private theorem detector_flip (k : Site) :
    spinFlip k * detector k = -(detector k * spinFlip k) := by
  rw [detector, mul_smul_comm, smul_mul_assoc, ← mul_assoc, spinFlip_parity_of_mem
    (mem_singleton_self _), neg_mul, smul_neg]

private theorem detector_parity {k : Site} {S : Finset Site} (hk : k ∈ S) :
    parity S * detector k = -(detector k * parity S) := by
  rw [detector, mul_smul_comm, smul_mul_assoc, mul_assoc, spinFlip_parity_of_mem hk, mul_neg,
    smul_neg, neg_neg, (parity_commute S _).left_comm]

/-- Every string which reaches or passes the detector anticommutes with it. -/
theorem string_detector {k j : Site} (h : k ≤ j) :
    stringOp j * detector k = -(detector k * stringOp j) := by
  rcases h.eq_or_lt with rfl | h
  · have hc := commute_of_mem_supportedOperators_of_disjoint (detector_mem k)
      (parity_mem (Subset.refl (Iio k))) (by simp)
    rw [stringOp, mul_assoc, detector_flip, mul_neg, hc.left_comm]
  have hc := commute_of_mem_supportedOperators_of_disjoint (detector_mem k)
    (spinFlip_mem j) (by simpa using h.ne)
  rw [stringOp, mul_assoc, hc.symm.eq, ← mul_assoc, detector_parity (mem_Iio.mpr h), neg_mul,
    mul_assoc]

variable (a : Fin (n + 1) → ℝ) (k : Fin (n + 1))

/-- Observable obtained by discarding strings reaching `k`. -/
noncomputable def prefixOp (a : Site → ℝ) (k : Site) : Op :=
  ∑ j ∈ Iio k, a j • stringOp j

/-- Discarded part. -/
noncomputable def tailOp (a : Site → ℝ) (k : Site) : Op :=
  ∑ j ∈ Ici k, a j • stringOp j

theorem prefixOp_mem : prefixOp a k ∈ supportedOperators Spins (Iio k) := by
  apply Subalgebra.sum_mem
  intro j hj
  rw [← Complex.coe_smul]
  exact Subalgebra.smul_mem _ (stringOp_mem (fun _ h ↦
    mem_Iio.mpr ((mem_Iic.mp h).trans_lt (mem_Iio.mp hj)))) _

theorem prefixOp_add_tailOp : prefixOp a k + tailOp a k = ∑ j, a j • stringOp j := by
  have h₁ : Iio k = univ.filter (fun j ↦ j < k) := by ext; simp
  have h₂ : Ici k = univ.filter (fun j ↦ ¬j < k) := by ext; simp
  rw [prefixOp, tailOp, h₁, h₂, sum_filter_add_sum_filter_not]

theorem norm_prefixOp_sq : ‖prefixOp a k‖ ^ 2 = ∑ j ∈ Iio k, a j ^ 2 :=
  (clifford n).norm_sum_sq _ _

theorem norm_tailOp_sq : ‖tailOp a k‖ ^ 2 = ∑ j ∈ Ici k, a j ^ 2 :=
  (clifford n).norm_sum_sq _ _

theorem tailOp_detector : tailOp a k * detector k = -(detector k * tailOp a k) := by
  rw [tailOp, sum_mul, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, string_detector (mem_Ici.mp hj), smul_neg]

/-- The commutator with a single spin measures the entire tail. -/
theorem norm_commutator_detector (B : Op) (h : Commute B (detector k)) :
    ‖(B + tailOp a k) * detector k - detector k * (B + tailOp a k)‖ =
      2 * ‖tailOp a k‖ := by
  rw [add_mul, mul_add, h.eq, add_sub_add_left_eq_sub, tailOp_detector, ← neg_add',
    norm_neg, ← two_smul ℝ, norm_smul, CStarRing.norm_mem_unitary_mul _ (detector_unitary k)]
  norm_num

theorem norm_sum_detector :
    ‖(∑ j, a j • stringOp j) * detector k - detector k * (∑ j, a j • stringOp j)‖ =
      2 * ‖tailOp a k‖ := by
  rw [← prefixOp_add_tailOp a k]
  exact norm_commutator_detector a k _ (commute_of_mem_supportedOperators_of_disjoint
    (prefixOp_mem a k) (detector_mem _) (by simp))

/-- Optimality among all approximants missing the test site. -/
theorem tailOp_le_error {D : Finset Site} (hk : k ∉ D)
    {B : Matrix Ω Ω ℂ} (hB : B ∈ supportedOperators Spins D) :
    ‖tailOp a k‖ ≤ ‖(∑ j, a j • stringOp j) - B‖ := by
  have hc := commute_of_mem_supportedOperators_of_disjoint hB (detector_mem k)
    (disjoint_singleton_right.mpr hk)
  let A := ∑ j, a j • stringOp j
  have he : (A - B) * detector k - detector k * (A - B) = A * detector k - detector k * A := by
    rw [sub_mul, mul_sub, hc.eq]
    abel
  have h := norm_sub_le ((A - B) * detector k) (detector k * (A - B))
  rw [he, CStarRing.norm_mul_mem_unitary _ (detector_unitary k),
    CStarRing.norm_mem_unitary_mul _ (detector_unitary k), ← two_mul, norm_sum_detector] at h
  exact (mul_le_mul_iff_right₀ zero_lt_two).mp h

end ManyBody.SpinTransfer
