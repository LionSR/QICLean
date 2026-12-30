/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ExchangePowers
public import QICLean.ManyBody.Hamiltonian.ReversalEigenvalue

/-!
# Common phase for exchange derivatives

All maximal displacements use the same complex phase. This lets a
single family of exchanges attain the norm of the sum at every order
whenever the active supports are disjoint.
-/

@[expose] public section

open Matrix GaussianFilter Equiv Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody.Wire

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ
variable {S Γ : Finset V} {A : Matrix (Config fun _ : V ↦ Bool) (Config fun _ : V ↦ Bool) ℂ}
  {f : V → ℝ} {m : ℝ} {π : Perm V}

/-- A supported permutation changes the field by a local observable
regardless of the size of the exterior field. -/
theorem field_increment_mem (h : ∀ x ∉ S, π x = x) (f : V → ℝ) :
    field (f ∘ π) - field f ∈ supportedOperators Spins S := by
  rw [field, field, ← sum_sub_distrib]
  refine sum_mem fun x _ ↦ ?_
  by_cases hx : x ∈ S
  · have hx' := supportedOperators_mono (singleton_subset_iff.mpr hx) (onSite.mem x)
    rw [← Complex.coe_smul, ← Complex.coe_smul]
    exact sub_mem (SMulMemClass.smul_mem _ hx') (SMulMemClass.smul_mem _ hx')
  rw [Function.comp_apply, h x hx, sub_self]
  exact zero_mem _

/-- Endpoint eigenvalue of an iterated permutation current. -/
theorem hasLocalEigenvalue_exchange
    (h : IsMedianReversal S f m π) {k : ℕ} (hk : 0 < k) :
    HasLocalEigenvalue S ((commutatorCLM (field f) ^ k) (sitePermOp π))
      (Complex.I ^ k * (S.medianCost f : ℂ) ^ k) := by
  let F := field f
  let U : Op := sitePermOp π
  let D := field (f ∘ π) - F
  have hsq : U * U = 1 := by
    have hp : π * π = 1 := by
      conv_lhs => lhs; rw [← h.inv_eq]
      exact inv_mul_cancel _
    exact (sitePermOp_mul π π).trans (by rw [hp, sitePermOp_one])
  have he : D = U * F * U - F := by
    have hh := conjugate_field π f
    rw [conjTranspose_sitePermOp, h.inv_eq] at hh
    exact congrArg (· - F) hh.symm
  have h₁ : U * D = F * U - U * F := by
    rw [he, mul_sub, ← mul_assoc, ← mul_assoc, hsq, one_mul]
  have h₂ : D * U = -(U * D) := by
    rw [h₁, he, sub_mul, mul_assoc _ U U, hsq, mul_one, neg_sub]
  have heq : F * U = U * (F + D) := by rw [mul_add, h₁, add_sub_cancel]
  have hd : ‖D‖ = S.medianCost f := by
    have ht := norm_permutation_transport π f
    rw [conjugate_field, h.total_displacement, mul_div_cancel_left₀ _ two_ne_zero] at ht
    exact ht
  have hw : Commute D F := (commute_field _ _).sub_left (Commute.refl _)
  rw [← hd, commutatorCLM_pow_of_intertwine heq hw]
  exact hasLocalEigenvalue_reversal (field_increment_mem h.fix f)
    (sitePermOp_mem_supportedOperators h.fix)
    ((isHermitian_field _).sub (isHermitian_field _)) hsq h₂ hk

/-- These norming eigenvalues have the common phase `i^k` even after
rescaling each term by an arbitrary nonnegative coefficient. -/
theorem hasLocalEigenvalue_weighted_exchange
    (h : IsMedianReversal S f m π) {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) :
    let B := (commutatorCLM (field f) ^ k) (r • (sitePermOp π : Op))
    HasLocalEigenvalue S B (Complex.I ^ k * ‖B‖) := by
  dsimp only
  rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr,
    norm_field_commutator_pow_reversal h, Complex.ofReal_mul, Complex.ofReal_pow, mul_left_comm]
  exact (hasLocalEigenvalue_exchange h hk).smul (r : ℂ)

end ManyBody.Wire
